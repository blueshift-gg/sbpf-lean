//! Group E: the program input. The model's `Sbpf.Input.serialize`, the
//! access-violation handler (`Sbpf.storeH`) and `Sbpf.Input.finish`
//! (Sbpf/Input.lean, Sbpf/Memory.lean; `sbpf-run`'s input cases,
//! Sbpf/Run/Input.lean) against the runtime's.
//!
//! A case is a transaction (the upgradeable loader at index 0, the program
//! `vm::PROGRAM_ID` at index 1, then the case's accounts), one instruction
//! (instruction accounts, data), and a list of stores. The reference:
//!
//! 1. builds a `TransactionContext` with the accounts, configures and pushes
//!    the instruction (the deduplication map as the runtime builds it);
//! 2. runs the real `serialize_parameters` with the `all_enabled` features
//!    (rt/serialization.rs:236-292) and reports the buffer, every region
//!    (vaddr, length, host mutability, handler payload, host address mod 16,
//!    FNV-1a of the bytes), the accounts' metadata and the instruction data's
//!    address;
//! 3. maps the regions behind `[rodata, stack, heap]` with the transaction
//!    context's access-violation handler (as `set_memory_context` does,
//!    rt/vm.rs:136-180) and applies the stores through
//!    `MemoryMapping::store`, which is what `st`/`stx` run, until one fails;
//! 4. if none failed, runs the real `deserialize_parameters` and then
//!    `TransactionContext::pop` (the lamport balance) and reports the error,
//!    or every transaction account (lamports, owner, executable, data length,
//!    FNV of the data).
//!
//! The model gets the same accounts, with each account's data host address
//! mod 16 as the reference observed it (`Placement.hostOff`, an allocator
//! fact the model takes as input) and whether the case keeps another
//! reference to the account's data (`Placement.shared`).
//!
//! Coverage: `TARGETS` lists the classes; `classify` judges them on the
//! reference's outcome; `sweep` has one directed case per class; the run
//! fails unless every class was covered by an agreeing case.

use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
    sync::{
        atomic::{AtomicU64, Ordering},
        Arc, Mutex,
    },
};

use serde_json::{json, Value};
use solana_account::{AccountSharedData, ReadableAccount, WritableAccount};
use solana_program_runtime::{
    __private::{Hash, Rent, TransactionContext},
    execution_budget::{SVMTransactionExecutionBudget, SVMTransactionExecutionCost},
    invoke_context::{BpfAllocator, EnvironmentConfig, InvokeContext},
    loaded_programs::{ProgramCacheForTxBatch, ProgramRuntimeEnvironments},
    memory_context::MemoryContext,
    serialization::{deserialize_parameters, serialize_parameters},
    sysvar_cache::SysvarCache,
};
use solana_pubkey::Pubkey;
use solana_sbpf::{
    ebpf::{MM_HEAP_START, MM_INPUT_START, MM_RODATA_START, MM_STACK_START},
    memory_region::{MemoryMapping, MemoryRegion},
    program::{BuiltinFunctionDefinition, SBPFVersion},
};
use solana_sdk_ids::{bpf_loader_upgradeable, native_loader};
use solana_svm_callback::InvokeContextCallback;
use solana_svm_feature_set::SVMFeatureSet;
use solana_syscalls::{SyscallMemcmp, SyscallMemcpy, SyscallMemmove, SyscallMemset};
use solana_transaction_context::instruction_accounts::InstructionAccount;

use crate::{
    difftest::{hexser::encode as hex, Model},
    generate::Rng,
    vm::{self, Loaders, PROGRAM_ID},
};

/// `MAX_PERMITTED_DATA_INCREASE`.
pub const GROWTH: u64 = 10 * 1024;
/// `MAX_ACCOUNT_DATA_LEN` / `MAX_PERMITTED_DATA_LENGTH`.
pub const MAX_LEN: u64 = 10 * 1024 * 1024;

/// One of the case's accounts (transaction index 2, 3, …).
#[derive(Clone, Debug)]
pub struct Acct {
    pub key: [u8; 32],
    pub lamports: u64,
    /// The first bytes of the data; the rest (up to `len`) is zero.
    pub data: Vec<u8>,
    pub len: usize,
    pub owner: [u8; 32],
    pub executable: bool,
    /// Keep a second reference to the data (as Mollusk and the accounts
    /// database do), so that the account is `is_shared()`.
    pub shared: bool,
}

/// A memory syscall run on the account regions (`Sys`): its name and `r1..r4`.
pub const MEM_SYSCALLS: [&str; 4] = ["sol_memcpy_", "sol_memmove_", "sol_memset_", "sol_memcmp_"];

/// One step after serialization: a store of `width` bytes of `value` at
/// `addr` (`Store`, as `st`/`stx` run it), or a memory syscall (`Sys`, an
/// index into `MEM_SYSCALLS` and `r1..r4`), run through its real body with the
/// mapping as the VM's memory context.
#[derive(Clone, Copy, Debug)]
pub enum Edit {
    Store(u64, u8, u64),
    Sys(usize, [u64; 4]),
}

impl Edit {
    /// The bytes a successful step writes: `(addr, len)`.
    pub fn dst(&self) -> (u64, u64) {
        match *self {
            Edit::Store(a, w, _) => (a, w as u64),
            Edit::Sys(3, r) => (r[3], 4),
            Edit::Sys(_, r) => (r[0], r[2]),
        }
    }
}

/// Stores from `(addr, width, value)` triples.
fn stores(v: Vec<(u64, u8, u64)>) -> Vec<Edit> {
    v.into_iter()
        .map(|(a, w, x)| Edit::Store(a, w, x))
        .collect()
}

#[derive(Clone, Debug)]
pub struct InputCase {
    pub name: String,
    pub accounts: Vec<Acct>,
    /// (index in transaction, signer, writable)
    pub ix: Vec<(u16, bool, bool)>,
    pub data: Vec<u8>,
    pub edits: Vec<Edit>,
    /// The instruction's index among the transaction's top-level
    /// instructions (that many run before it).
    pub top: u16,
}

/// The program id.
pub fn program_key() -> [u8; 32] {
    PROGRAM_ID
}

fn loader_key() -> [u8; 32] {
    bpf_loader_upgradeable::id().to_bytes()
}

/// The instructions sysvar's key.
fn ix_sysvar_key() -> [u8; 32] {
    solana_sdk_ids::sysvar::instructions::id().to_bytes()
}

/// The sysvars' owner.
fn sysvar_owner() -> [u8; 32] {
    solana_sdk_ids::sysvar::id().to_bytes()
}

/// The transaction's accounts: loader, program, the case's.
fn tx_accounts(case: &InputCase) -> Vec<Acct> {
    let mut v = vec![
        Acct {
            key: loader_key(),
            lamports: 1,
            data: vec![],
            len: 0,
            owner: native_loader::id().to_bytes(),
            executable: true,
            shared: false,
        },
        Acct {
            key: PROGRAM_ID,
            lamports: 1,
            data: vec![],
            len: 0,
            owner: loader_key(),
            executable: true,
            shared: false,
        },
    ];
    v.extend(case.accounts.iter().cloned());
    v
}

fn full_data(a: &Acct) -> Vec<u8> {
    let mut d = a.data.clone();
    d.resize(a.len.max(a.data.len()), 0);
    d
}

pub fn fnv(b: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for x in b {
        h = (h ^ *x as u64).wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

/// Is instruction account `k` a duplicate (of the first one with the same
/// transaction index)?
pub fn dup_of(ix: &[(u16, bool, bool)], k: usize) -> Option<usize> {
    let j = ix.iter().position(|a| a.0 == ix[k].0).unwrap();
    (j != k).then_some(j)
}

/// The reference outcome: the JSON the model must reproduce, the data host
/// offsets (by transaction index) and the metadata (for the generator).
pub struct Reference {
    pub out: Value,
    pub host_offs: BTreeMap<usize, u64>,
    /// (vm_addr, original_data_len, key, lamports, owner, data) per instruction account.
    pub metas: Vec<[u64; 6]>,
    /// The regions after the stores: (vaddr, len, writable-or-payload).
    pub after: Vec<(u64, u64, bool)>,
}

pub fn reference(case: &InputCase, loaders: &Loaders) -> Reference {
    let accts = tx_accounts(case);
    let mut keep = Vec::new();
    let accounts: Vec<(Pubkey, AccountSharedData)> = accts
        .iter()
        .map(|a| {
            let mut d = AccountSharedData::new(a.lamports, 0, &Pubkey::new_from_array(a.owner));
            d.set_data_from_slice(&full_data(a));
            d.set_executable(a.executable);
            if a.shared {
                keep.push(d.clone());
            }
            (Pubkey::new_from_array(a.key), d)
        })
        .collect();
    let top = case.top as usize;
    let mut tc = TransactionContext::new(accounts, Rent::default(), 5, 64, top + 1);
    // the top-level instructions before this one: the program, no accounts
    for i in 0..top {
        tc.configure_instruction_at_index(
            i,
            1,
            vec![],
            vec![u16::MAX; accts.len()],
            std::borrow::Cow::Owned(vec![]),
            None,
        )
        .expect("configure earlier");
    }
    let mut dedup = vec![u16::MAX; accts.len()];
    for (k, (a, _, _)) in case.ix.iter().enumerate() {
        if dedup[*a as usize] == u16::MAX {
            dedup[*a as usize] = k as u16;
        }
    }
    let ias: Vec<InstructionAccount> = case
        .ix
        .iter()
        .map(|&(i, s, w)| InstructionAccount::new(i, s, w))
        .collect();
    tc.configure_instruction_at_index(
        top,
        1,
        ias,
        dedup,
        std::borrow::Cow::Owned(case.data.clone()),
        None,
    )
    .expect("configure");
    // The invoke context the instruction runs in (its memory context is the
    // mapping below, as rt/vm.rs:144-180 sets it); the memory syscalls need it.
    struct NoStakes;
    impl InvokeContextCallback for NoStakes {}
    let feature_set = SVMFeatureSet::all_enabled();
    let runtime_envs = ProgramRuntimeEnvironments::mock();
    let sysvars = SysvarCache::default();
    let mut cache = ProgramCacheForTxBatch::default();
    let mut ic = InvokeContext::new(
        &mut tc,
        &mut cache,
        EnvironmentConfig::new(
            Hash::default(),
            0,
            false,
            &NoStakes,
            &feature_set,
            &runtime_envs,
            &sysvars,
        ),
        None,
        SVMTransactionExecutionBudget::new_with_defaults(true),
        SVMTransactionExecutionCost::default(),
    );
    // every push stores the top-level index in the instructions sysvar
    // (txc/transaction.rs:447-456), and fails as it does
    let mut pushed = Ok(());
    for _ in 0..top {
        pushed = ic.push().and_then(|()| ic.pop());
        if pushed.is_err() {
            break;
        }
    }
    if let Err(e) = pushed.and_then(|()| ic.push()) {
        return Reference {
            out: json!({ "push_error": format!("{e:?}") }),
            host_offs: BTreeMap::new(),
            metas: vec![],
            after: vec![],
        };
    }
    let ser = {
        let c = ic
            .transaction_context
            .get_current_instruction_context()
            .unwrap();
        serialize_parameters(&c, true, true, true)
    };
    let (buf, regions, metas, ix_off) = match ser {
        Err(e) => {
            return Reference {
                out: json!({ "serialize_error": format!("{e:?}") }),
                host_offs: BTreeMap::new(),
                metas: vec![],
                after: vec![],
            }
        }
        Ok(x) => x,
    };
    let region_json: Vec<Value> = regions
        .iter()
        .map(|r| {
            let range = r.vm_addr_range();
            let host = r.host_buffer();
            let bytes = unsafe { &*host.ptr() };
            json!([
                range.start,
                range.end - range.start,
                host.is_mutable(),
                r.access_violation_handler_payload,
                host.ptr().cast::<u8>() as usize as u64 % 16,
                fnv(bytes)
            ])
        })
        .collect();
    let mut host_offs = BTreeMap::new();
    let metas6: Vec<[u64; 6]> = metas
        .iter()
        .map(|m| {
            [
                m.vm_addr,
                m.original_data_len as u64,
                m.vm_key_addr,
                m.vm_lamports_addr,
                m.vm_owner_addr,
                m.vm_data_addr,
            ]
        })
        .collect();
    for (k, m) in metas6.iter().enumerate() {
        if dup_of(&case.ix, k).is_none() {
            if let Some(r) = regions.iter().find(|r| r.vm_addr_range().start == m[5]) {
                host_offs.insert(
                    case.ix[k].0 as usize,
                    r.host_buffer().ptr().cast::<u8>() as usize as u64 % 16,
                );
            }
        }
    }
    let mut all = vec![
        MemoryRegion::new_empty(MM_RODATA_START),
        MemoryRegion::new_empty(MM_STACK_START),
        MemoryRegion::new_empty(MM_HEAP_START),
    ];
    all.extend(regions);
    let mapping = unsafe {
        MemoryMapping::new_with_access_violation_handler(
            all,
            loaders.exact.get_config(),
            SBPFVersion::V3,
            ic.transaction_context.access_violation_handler(true, true),
        )
    }
    .expect("mapping");
    let buffer_hex = hex(buf.as_slice());
    ic.memory_contexts
        .set_memory_context_abi_v1(MemoryContext::new(
            BpfAllocator::new(0),
            metas.clone(),
            mapping,
        ))
        .expect("memory context");
    ic.compute_meter.mock_set_remaining(1_000_000);
    let mut ok = 0u64;
    let mut fault = false;
    for e in &case.edits {
        let r = match *e {
            Edit::Store(a, w, v) => {
                let m = ic.memory_contexts.memory_mapping_mut().unwrap();
                match w {
                    1 => m.store(v as u8, a),
                    2 => m.store(v as u16, a),
                    4 => m.store(v as u32, a),
                    _ => m.store(v, a),
                }
                .is_err()
            }
            Edit::Sys(k, [a, b, c, d]) => match k {
                0 => SyscallMemcpy::rust(&mut ic, a, b, c, d, 0).is_err(),
                1 => SyscallMemmove::rust(&mut ic, a, b, c, d, 0).is_err(),
                2 => SyscallMemset::rust(&mut ic, a, b, c, d, 0).is_err(),
                _ => SyscallMemcmp::rust(&mut ic, a, b, c, d, 0).is_err(),
            },
        };
        if r {
            fault = true;
            break;
        }
        ok += 1;
    }
    let after: Vec<(u64, u64, bool)> = ic
        .memory_contexts
        .memory_mapping_mut()
        .unwrap()
        .get_regions()[3..]
        .iter()
        .map(|r| {
            let g = r.vm_addr_range();
            (
                g.start,
                g.end - g.start,
                r.host_buffer().is_mutable() || r.access_violation_handler_payload.is_some(),
            )
        })
        .collect();
    let resize_delta = ic.transaction_context.accounts().resize_delta();
    let mut out = json!({
        "buffer": buffer_hex,
        "ix_data": ix_off,
        "regions": region_json,
        "metas": metas6,
        "edits_ok": ok,
        "fault": fault,
        "regions_after": after.iter().map(|&(a, n, w)| json!([a, n, w])).collect::<Vec<_>>(),
        "resize_delta": resize_delta,
    });
    if !fault {
        let de = {
            let c = ic
                .transaction_context
                .get_current_instruction_context()
                .unwrap();
            deserialize_parameters(&c, true, true, buf.as_slice(), &metas)
        };
        let popped = ic.pop();
        let result = match de.and(popped) {
            Err(e) => json!({ "error": format!("{e:?}") }),
            Ok(()) => {
                let accts: Vec<Value> = (0..accts.len())
                    .map(|i| {
                        let a = ic
                            .transaction_context
                            .accounts()
                            .try_borrow(i as u16)
                            .unwrap();
                        json!([
                            a.lamports(),
                            hex(a.owner().as_ref()),
                            a.executable(),
                            a.data().len(),
                            fnv(a.data())
                        ])
                    })
                    .collect();
                json!({ "accounts": accts })
            }
        };
        out["result"] = result;
    }
    drop(ic);
    drop(keep);
    drop(buf);
    Reference {
        out,
        host_offs,
        metas: metas6,
        after,
    }
}

/// The model's request for `case`.
pub fn request(case: &InputCase, host_offs: &BTreeMap<usize, u64>) -> Value {
    let accts = tx_accounts(case);
    json!({ "input": {
        "accounts": accts.iter().enumerate().map(|(i, a)| json!({
            "key": hex(&a.key), "lamports": a.lamports, "data": hex(&a.data),
            "data_len": a.len.max(a.data.len()), "owner": hex(&a.owner),
            "executable": a.executable, "shared": a.shared,
            "host_off": host_offs.get(&i).copied().unwrap_or(0),
        })).collect::<Vec<_>>(),
        "program": 1,
        "ix": case.ix.iter().map(|&(i, s, w)| json!([i, s, w])).collect::<Vec<_>>(),
        "data": hex(&case.data),
        "top": case.top,
        "edits": case.edits.iter().map(|e| match *e {
            Edit::Store(a, w, v) => json!([a, w, v]),
            Edit::Sys(k, r) => json!({"sys": MEM_SYSCALLS[k], "args": r}),
        }).collect::<Vec<_>>(),
    }})
}

/// The differences between the model's output and the reference's.
pub fn compare(r: &Value, m: &Value) -> Vec<String> {
    let mut d = Vec::new();
    let keys = [
        "push_error",
        "serialize_error",
        "buffer",
        "ix_data",
        "regions",
        "metas",
        "edits_ok",
        "fault",
        "regions_after",
        "resize_delta",
        "result",
    ];
    for k in keys {
        // The handler's bookkeeping when the run ended in a fault is
        // unobservable (the instruction fails): see Sbpf.accountGrow. A syscall whose touch grew an account and then failed leaves the
        // grown region behind in the VM, equally unobservable.
        if (k == "resize_delta" || k == "regions_after") && r.get("fault") == Some(&json!(true)) {
            continue;
        }
        let (a, b) = (r.get(k), m.get(k));
        if a != b {
            let show = |v: Option<&Value>| {
                let s = v.map_or("(absent)".to_string(), |v| v.to_string());
                if s.len() > 400 {
                    format!("{}…", &s[..400])
                } else {
                    s
                }
            };
            d.push(format!("{k}: vm {} / model {}", show(a), show(b)));
        }
    }
    d
}

/// The coverage classes of the input phase.
pub const TARGETS: &[&str] = &[
    "serialize:no-accounts",
    "serialize:dup",
    "serialize:signer",
    "serialize:readonly",
    "serialize:executable",
    "serialize:max-accounts",
    "region:changeable",
    "region:changeable-shared",
    "region:owned-readonly",
    "region:foreign-writable",
    "data:empty",
    "data:unaligned",
    "data:aligned",
    "data:large",
    "ixdata:empty",
    "ixdata:unaligned",
    "store:header",
    "store:data",
    "store:grow",
    "store:grow-shared",
    "store:fault-readonly-data",
    "store:fault-beyond-reserve",
    "store:fault-max-len",
    "store:fault-other",
    "result:ok",
    "result:lamports",
    "result:shrink",
    "result:extend",
    "result:owner",
    "error:ExternalAccountLamportSpend",
    "error:ReadonlyLamportChange",
    "error:InvalidRealloc",
    "error:ReadonlyDataModified",
    "error:ExternalAccountDataModified",
    "error:ModifiedProgramId",
    "error:UnbalancedInstruction",
    "syscall:data",
    "syscall:memcpy-grow",
    "syscall:memmove-grow",
    "syscall:memset-grow",
    "syscall:memcmp-grow",
    "syscall:partial",
    "syscall:fault-beyond-reserve",
    "syscall:fault-readonly-data",
    "syscall:fault-max-len",
    "sysvar:instructions",
    "sysvar:instructions-index",
    "error:InvalidAccountOwner",
    "error:AccountDataTooSmall",
];

/// The classes the reference outcome of `case` exercised.
pub fn classify(case: &InputCase, r: &Reference) -> BTreeSet<&'static str> {
    let mut c = BTreeSet::new();
    let out = &r.out;
    if let Some(e) = out.get("push_error").and_then(|e| e.as_str()) {
        for &t in TARGETS {
            if t.strip_prefix("error:") == Some(e) {
                c.insert(t);
            }
        }
        return c;
    }
    if out.get("serialize_error").is_some() {
        c.insert("serialize:max-accounts");
        return c;
    }
    let accts = tx_accounts(case);
    if case.ix.is_empty() {
        c.insert("serialize:no-accounts");
    }
    if case.data.is_empty() {
        c.insert("ixdata:empty");
    } else if !case.data.len().is_multiple_of(8) {
        c.insert("ixdata:unaligned");
    }
    let regions = out["regions"].as_array().unwrap();
    for (k, &(i, s, w)) in case.ix.iter().enumerate() {
        if dup_of(&case.ix, k).is_some() {
            c.insert("serialize:dup");
            continue;
        }
        let a = &accts[i as usize];
        if a.key == ix_sysvar_key() {
            c.insert(if case.top > 0 {
                "sysvar:instructions-index"
            } else {
                "sysvar:instructions"
            });
        }
        if s {
            c.insert("serialize:signer");
        }
        if !w {
            c.insert("serialize:readonly");
        }
        if a.executable {
            c.insert("serialize:executable");
        }
        let len = a.len.max(a.data.len());
        c.insert(if len == 0 {
            "data:empty"
        } else if len % 8 != 0 {
            "data:unaligned"
        } else {
            "data:aligned"
        });
        if len as u64 > GROWTH {
            c.insert("data:large");
        }
        let owned = a.owner == PROGRAM_ID;
        let reg = regions
            .iter()
            .find(|g| g[0].as_u64() == Some(r.metas[k][5]))
            .unwrap();
        match (w, owned) {
            (true, true) if reg[2].as_bool() == Some(true) => c.insert("region:changeable"),
            (true, true) => c.insert("region:changeable-shared"),
            (false, true) => c.insert("region:owned-readonly"),
            (true, false) => c.insert("region:foreign-writable"),
            _ => false,
        };
    }
    // The stores: which region each successful one hit, and the faulting one.
    let ok = out["edits_ok"].as_u64().unwrap() as usize;
    let datas: Vec<(u64, u64, usize)> = (0..case.ix.len())
        .filter(|&k| dup_of(&case.ix, k).is_none())
        .map(|k| (r.metas[k][5], r.metas[k][1], case.ix[k].0 as usize))
        .collect();
    let in_data = |a: u64| datas.iter().find(|d| a >= d.0 && a < d.0 + d.1 + GROWTH);
    for (n, e) in case.edits.iter().enumerate() {
        let (a, w) = e.dst();
        if let Edit::Sys(k, _) = *e {
            // a memory syscall: where its destination went
            let Some(&(start, len, i)) = in_data(a) else {
                continue;
            };
            let end = a + w - start;
            if n < ok && w > 0 {
                if end > len {
                    c.insert(
                        [
                            "syscall:memcpy-grow",
                            "syscall:memmove-grow",
                            "syscall:memset-grow",
                            "syscall:memcmp-grow",
                        ][k],
                    );
                    if a < start + len {
                        c.insert("syscall:partial");
                    }
                } else {
                    c.insert("syscall:data");
                }
            } else if n == ok {
                let ia = case.ix.iter().find(|x| x.0 as usize == i).unwrap();
                let changeable = ia.2 && accts[i].owner == PROGRAM_ID;
                if !changeable {
                    c.insert("syscall:fault-readonly-data");
                } else if end > len + GROWTH {
                    c.insert("syscall:fault-beyond-reserve");
                } else if end > MAX_LEN {
                    c.insert("syscall:fault-max-len");
                }
            }
            continue;
        }
        let w = w as u8;
        if n < ok {
            match in_data(a) {
                Some(&(start, len, i)) => {
                    if a + w as u64 - start > len {
                        c.insert("store:grow");
                        if accts[i].shared {
                            c.insert("store:grow-shared");
                        }
                    } else {
                        c.insert("store:data");
                    }
                }
                None => {
                    c.insert("store:header");
                }
            }
        } else if n == ok {
            match in_data(a) {
                Some(&(start, len, i)) => {
                    let ia = case.ix.iter().find(|x| x.0 as usize == i).unwrap();
                    let changeable = ia.2 && accts[i].owner == PROGRAM_ID;
                    if !changeable {
                        c.insert("store:fault-readonly-data");
                    } else if a + w as u64 - start > len + GROWTH {
                        c.insert("store:fault-beyond-reserve");
                    } else if a + w as u64 - start > MAX_LEN {
                        c.insert("store:fault-max-len");
                    } else {
                        c.insert("store:fault-other");
                    }
                }
                None => {
                    c.insert("store:fault-other");
                }
            }
        }
    }
    if let Some(res) = out.get("result") {
        if let Some(e) = res.get("error").and_then(|e| e.as_str()) {
            for t in TARGETS {
                if t.strip_prefix("error:") == Some(e) {
                    c.insert(t);
                }
            }
        } else if let Some(post) = res.get("accounts").and_then(|a| a.as_array()) {
            c.insert("result:ok");
            for (i, p) in post.iter().enumerate() {
                let a = &accts[i];
                if p[0].as_u64() != Some(a.lamports) {
                    c.insert("result:lamports");
                }
                if p[1].as_str() != Some(&hex(&a.owner)) {
                    c.insert("result:owner");
                }
                let len = p[3].as_u64().unwrap();
                let pre = a.len.max(a.data.len()) as u64;
                // longer than any region the stores grew it to: zero-extended
                let grown = r
                    .after
                    .iter()
                    .zip(regions)
                    .find(|(_, g)| g[3].as_u64() == Some(i as u64))
                    .map_or(pre, |(x, _)| x.1);
                if len < pre {
                    c.insert("result:shrink");
                }
                if len > grown {
                    c.insert("result:extend");
                }
            }
        }
    }
    c
}

/// A random key.
fn key(rng: &mut Rng) -> [u8; 32] {
    let mut k = [0u8; 32];
    k.copy_from_slice(&rng.bytes(32));
    k
}

fn data_len(rng: &mut Rng) -> usize {
    match rng.below(10) {
        0 => 0,
        1..=4 => rng.pick(&[1, 3, 7, 8, 9, 15, 16, 17, 31, 32, 33]),
        5..=7 => rng.below(200) as usize,
        8 => rng.pick(&[10239, 10240, 10241, 20000]),
        _ => rng.below(5000) as usize,
    }
}

fn random_acct(rng: &mut Rng, others: &[[u8; 32]]) -> Acct {
    let len = data_len(rng);
    let owner = match rng.below(10) {
        0..=5 => PROGRAM_ID,
        6..=7 => key(rng),
        8 => loader_key(),
        _ => others.first().copied().unwrap_or(PROGRAM_ID),
    };
    let data = if rng.chance(1, 3) {
        vec![]
    } else {
        let n = len.min(64 + rng.below(len as u64 + 1) as usize);
        rng.bytes(n)
    };
    Acct {
        key: key(rng),
        lamports: if rng.chance(1, 8) {
            u64::MAX - rng.below(1000)
        } else {
            rng.below(1_000_000_000)
        },
        data,
        len,
        owner,
        executable: rng.chance(1, 10),
        shared: rng.chance(1, 2),
    }
}

/// Stores that write `bytes` at `addr` (8 at a time, then smaller).
fn put(edits: &mut Vec<Edit>, addr: u64, bytes: &[u8]) {
    let mut k = 0;
    while k < bytes.len() {
        let w = if bytes.len() - k >= 8 { 8 } else { 1 };
        let mut v = [0u8; 8];
        v[..w].copy_from_slice(&bytes[k..k + w]);
        edits.push(Edit::Store(addr + k as u64, w as u8, u64::from_le_bytes(v)));
        k += w;
    }
}

/// Random stores for `case`, from its serialized layout `metas`.
fn random_edits(rng: &mut Rng, case: &InputCase, metas: &[[u64; 6]]) -> Vec<Edit> {
    let accts = tx_accounts(case);
    let nondup: Vec<usize> = (0..case.ix.len())
        .filter(|&k| dup_of(&case.ix, k).is_none())
        .collect();
    let mut e = Vec::new();
    let n = rng.below(6);
    for _ in 0..n {
        if nondup.is_empty() || rng.chance(1, 12) {
            // anywhere in the input area
            let a = MM_INPUT_START + rng.below(0x8000);
            e.push(Edit::Store(a, rng.pick(&[1, 2, 4, 8]), rng.next()));
            continue;
        }
        let k = nondup[rng.below(nondup.len() as u64) as usize];
        let m = metas[k];
        let a = &accts[case.ix[k].0 as usize];
        let len = m[1];
        match rng.below(12) {
            9..=11 => {
                // a memory syscall whose destination is in the data, the reserve
                // or across their ends; the source is the key, the owner or data
                let kind = rng.below(4) as usize;
                let off = match rng.below(4) {
                    0 => rng.below(len + 1),
                    1 => len.saturating_sub(rng.below(8)),
                    2 => len + rng.below(GROWTH),
                    _ => len + GROWTH - rng.below(16),
                };
                let n = rng.pick(&[0, 1, 4, 8, 13, 32, 64]);
                let dst = m[5] + off;
                let src = rng.pick(&[m[2], m[4], m[5]]);
                let args = match kind {
                    2 => [dst, rng.next() & 0xff, n, 0],
                    3 => [m[2], m[4], n.min(32), m[5] + (off & !3)],
                    _ => [dst, src, n, 0],
                };
                e.push(Edit::Sys(kind, args));
            }
            0 => {
                // transfer to another account
                let k2 = nondup[rng.below(nondup.len() as u64) as usize];
                let b = &accts[case.ix[k2].0 as usize];
                let x = rng.below(a.lamports.min(1000) + 1);
                e.push(Edit::Store(m[3], 8, a.lamports - x));
                e.push(Edit::Store(metas[k2][3], 8, b.lamports.wrapping_add(x)));
            }
            1 => e.push(Edit::Store(m[3], 8, {
                let r = rng.next();
                rng.pick(&[a.lamports.wrapping_add(1), a.lamports.wrapping_sub(1), r])
            })),
            2 => {
                let post = match rng.below(6) {
                    0 => 0,
                    1 => len.saturating_sub(rng.below(len + 1)),
                    2 => len + rng.below(GROWTH + 1),
                    3 => len + GROWTH + 1,
                    4 => len + GROWTH,
                    _ => MAX_LEN + 1,
                };
                e.push(Edit::Store(m[3] + 8, 8, post));
            }
            3 => {
                let o = match rng.below(3) {
                    0 => PROGRAM_ID,
                    1 => [0; 32],
                    _ => key(rng),
                };
                put(&mut e, m[4], &o);
            }
            4 | 5 if len > 0 => {
                let w = rng.pick(&[1u8, 2, 4, 8]);
                e.push(Edit::Store(m[5] + rng.below(len), w, rng.next()));
            }
            6 => {
                // beyond the data: grows a changeable account, may pass the reserve
                let off = len + rng.below(GROWTH + 9);
                e.push(Edit::Store(m[5] + off, rng.pick(&[1, 2, 4, 8]), rng.next()));
            }
            7 => {
                // zero the data and shrink it to 0
                e.push(Edit::Store(m[3] + 8, 8, 0));
            }
            _ => {
                // flags, key (ignored by deserialization)
                e.push(Edit::Store(m[0] + rng.below(48), 1, rng.next()));
            }
        }
    }
    e
}

/// Random case `index` of `seed`.
pub fn random(seed: u64, index: u64, loaders: &Loaders) -> InputCase {
    let mut rng = Rng::new(seed ^ 0x1e9b_5e1a_0000_0000 ^ index.wrapping_mul(0x9e37_79b9));
    let mut n = rng.below(6) as usize;
    let mut accounts: Vec<Acct> = Vec::new();
    for _ in 0..n {
        let keys: Vec<[u8; 32]> = accounts.iter().map(|a| a.key).collect();
        accounts.push(random_acct(&mut rng, &keys));
    }
    if rng.chance(1, 6) {
        // the instructions sysvar, usually well-formed
        let len = rng.pick(&[0usize, 1, 2, 3, 14, 34, 100]);
        let a = Acct {
            key: ix_sysvar_key(),
            lamports: rng.below(1_000_000),
            data: rng.bytes(len),
            len,
            owner: if rng.chance(7, 8) {
                sysvar_owner()
            } else {
                key(&mut rng)
            },
            executable: false,
            shared: rng.chance(1, 2),
        };
        let at = rng.below(n as u64 + 1) as usize;
        accounts.insert(at, a);
        n += 1;
    }
    let top = rng.pick(&[0u16, 0, 0, 1, 2, 7]);
    let nix = rng.below(8) as usize;
    let ntx = 2 + n as u64;
    let ix = (0..nix)
        .map(|_| {
            let i = if n > 0 && rng.chance(5, 6) {
                2 + rng.below(n as u64)
            } else {
                rng.below(ntx)
            };
            (i as u16, rng.chance(1, 3), rng.chance(2, 3))
        })
        .collect();
    let dlen = rng.pick(&[0usize, 1, 5, 8, 13, 24, 40]);
    let mut case = InputCase {
        name: format!("input-s{seed}-i{index}"),
        accounts,
        ix,
        data: rng.bytes(dlen),
        edits: vec![],
        top,
    };
    let r = reference(&case, loaders);
    if r.out.get("serialize_error").is_none() && r.out.get("push_error").is_none() {
        case.edits = random_edits(&mut rng, &case, &r.metas);
    }
    case
}

/// An account of `len` bytes owned by `owner`.
fn acct(k: u8, len: usize, owner: [u8; 32], shared: bool) -> Acct {
    Acct {
        key: [k; 32],
        lamports: 1000,
        data: (0..len.min(64)).map(|x| x as u8 ^ k).collect(),
        len,
        owner,
        executable: false,
        shared,
    }
}

/// The layout of `case` without stores.
fn metas_of(case: &InputCase, loaders: &Loaders) -> Vec<[u64; 6]> {
    reference(case, loaders).metas
}

/// The directed case for class `t`.
pub fn sweep_case(t: &str, loaders: &Loaders) -> InputCase {
    let mut c = InputCase {
        name: format!("input-sweep-{t}"),
        accounts: vec![
            acct(0x31, 13, PROGRAM_ID, false),
            acct(0x32, 16, PROGRAM_ID, true),
            acct(0x33, 5, [9; 32], false),
        ],
        ix: vec![(2, true, true), (3, false, true), (4, false, false)],
        data: vec![1, 2, 3],
        edits: vec![],
        top: 0,
    };
    let m = metas_of(&c, loaders);
    let lam = |k: usize| m[k][3];
    let data = |k: usize| m[k][5];
    match t {
        "serialize:no-accounts" | "ixdata:empty" => {
            c.ix.clear();
            c.data.clear();
        }
        "serialize:dup" => c.ix.push((2, false, false)),
        "serialize:executable" => c.accounts[0].executable = true,
        "serialize:max-accounts" => c.ix = vec![(2, false, false); 256],
        "region:owned-readonly" => c.ix[0].2 = false,
        "data:empty" => {
            c.accounts[2].len = 0;
            c.accounts[2].data.clear();
        }
        "data:large" => c.accounts[1].len = 30000,
        "store:header" | "result:lamports" => {
            c.edits = stores(vec![(lam(0), 8, 990), (lam(1), 8, 1010)]);
        }
        "store:data" => c.edits = stores(vec![(data(0) + 3, 4, 0xdead_beef)]),
        "store:grow" => c.edits = stores(vec![(data(0) + 20, 8, 7), (lam(0) + 8, 8, 48)]),
        "result:extend" => c.edits = stores(vec![(lam(0) + 8, 8, 13 + 20)]),
        "region:foreign-writable" => c.ix[2].2 = true,
        "store:grow-shared" => c.edits = stores(vec![(data(1) + 16, 1, 7), (lam(1) + 8, 8, 17)]),
        "store:fault-readonly-data" => c.edits = stores(vec![(data(2), 1, 1)]),
        "store:fault-beyond-reserve" => c.edits = stores(vec![(data(0) + 13 + GROWTH - 4, 8, 1)]),
        "store:fault-max-len" => {
            c.accounts[0].len = MAX_LEN as usize - 16;
            let m = metas_of(&c, loaders);
            c.edits = stores(vec![(m[0][5] + MAX_LEN - 16 + 100, 8, 1)]);
        }
        "store:fault-other" => c.edits = stores(vec![(MM_INPUT_START - 8, 8, 1)]),
        "result:shrink" => c.edits = stores(vec![(lam(0) + 8, 8, 2)]),
        "result:owner" => {
            c.accounts[0].data.clear();
            put(&mut c.edits, m[0][4], &[7; 32]);
        }
        "error:ExternalAccountLamportSpend" => c.edits = stores(vec![(lam(2), 8, 1)]),
        "error:ReadonlyLamportChange" => {
            c.ix[2] = (4, false, false);
            c.accounts[2].owner = PROGRAM_ID;
            c.edits = stores(vec![(lam(2), 8, 1001)]);
        }
        "error:InvalidRealloc" => c.edits = stores(vec![(lam(0) + 8, 8, 13 + GROWTH + 1)]),
        "error:ReadonlyDataModified" => {
            c.ix[2] = (4, false, false);
            c.edits = stores(vec![(lam(2) + 8, 8, 4)]);
        }
        "error:ExternalAccountDataModified" => {
            c.ix[2] = (4, false, true);
            c.edits = stores(vec![(lam(2) + 8, 8, 4)]);
        }
        "error:ModifiedProgramId" => put(&mut c.edits, m[0][4], &[7; 32]),
        // account 0: 13 bytes, changeable; account 2: read-only
        "syscall:data" => c.edits = vec![Edit::Sys(2, [data(0) + 1, 0x5a, 8, 0])],
        "syscall:memcpy-grow" | "syscall:partial" => {
            c.edits = vec![Edit::Sys(0, [data(0) + 9, m[0][2], 32, 0])]
        }
        "syscall:memmove-grow" => c.edits = vec![Edit::Sys(1, [data(0) + 100, data(0), 13, 0])],
        "syscall:memset-grow" => {
            c.edits = vec![
                Edit::Sys(2, [data(0) + 13, 0x77, 100, 0]),
                Edit::Store(lam(0) + 8, 8, 113),
            ]
        }
        "syscall:memcmp-grow" => c.edits = vec![Edit::Sys(3, [m[0][2], m[0][4], 32, data(0) + 16])],
        "syscall:fault-beyond-reserve" => {
            c.edits = vec![Edit::Sys(2, [data(0) + 13 + GROWTH - 8, 1, 16, 0])]
        }
        "syscall:fault-readonly-data" => c.edits = vec![Edit::Sys(2, [data(2), 1, 2, 0])],
        "syscall:fault-max-len" => {
            c.accounts[0].len = MAX_LEN as usize - 16;
            let m = metas_of(&c, loaders);
            c.edits = vec![Edit::Sys(2, [m[0][5] + MAX_LEN - 32, 1, 64, 0])];
        }
        "error:UnbalancedInstruction" => c.edits = stores(vec![(lam(0), 8, 999)]),
        "sysvar:instructions"
        | "sysvar:instructions-index"
        | "error:InvalidAccountOwner"
        | "error:AccountDataTooSmall" => {
            let mut a = acct(0x34, 20, sysvar_owner(), true);
            a.key = ix_sysvar_key();
            match t {
                "sysvar:instructions-index" => c.top = 3,
                "error:InvalidAccountOwner" => a.owner = [9; 32],
                "error:AccountDataTooSmall" => {
                    a.len = 1;
                    a.data.truncate(1);
                }
                _ => {}
            }
            c.accounts.push(a);
            c.ix.push((5, false, false));
        }
        _ => {}
    }
    c
}

pub struct Stats {
    pub cases: u64,
    pub coverage: BTreeMap<&'static str, u64>,
    pub mismatches: Vec<(String, String)>,
    pub errors: Vec<String>,
    pub outcomes: BTreeMap<String, u64>,
}

fn outcome(out: &Value) -> String {
    if let Some(e) = out.get("push_error") {
        return format!("push {}", e.as_str().unwrap_or("?"));
    }
    if let Some(e) = out.get("serialize_error") {
        return format!("serialize {}", e.as_str().unwrap_or("?"));
    }
    if out["fault"] == json!(true) {
        return "store fault".into();
    }
    match out["result"].get("error") {
        Some(e) => format!("error {}", e.as_str().unwrap_or("?")),
        None => "ok".into(),
    }
}

/// The input phase: the directed cases (one per class, each must exercise
/// it), then `cases` random ones, on `jobs` threads.
pub fn run(sbpf_run: &Path, cases: u64, seed: u64, jobs: usize) -> Stats {
    let sweep = TARGETS.len() as u64;
    let next = Arc::new(AtomicU64::new(0));
    let total = Arc::new(Mutex::new(Stats {
        cases: 0,
        coverage: BTreeMap::new(),
        mismatches: vec![],
        errors: vec![],
        outcomes: BTreeMap::new(),
    }));
    std::thread::scope(|sc| {
        for _ in 0..jobs {
            let next = next.clone();
            let total = total.clone();
            sc.spawn(move || {
                let loaders = vm::loaders();
                let mut model = Model::spawn(sbpf_run).expect("sbpf-run");
                loop {
                    let k = next.fetch_add(1, Ordering::Relaxed);
                    if k >= sweep + cases {
                        break;
                    }
                    let case = if k < sweep {
                        sweep_case(TARGETS[k as usize], &loaders)
                    } else {
                        random(seed, k - sweep, &loaders)
                    };
                    let r = reference(&case, &loaders);
                    let m = model.raw(&request(&case, &r.host_offs));
                    let mut t = total.lock().unwrap();
                    t.cases += 1;
                    *t.outcomes.entry(outcome(&r.out)).or_default() += 1;
                    match m {
                        Err(e) => {
                            t.errors.push(format!("{}: {e}", case.name));
                            drop(t);
                            model = Model::spawn(sbpf_run).expect("sbpf-run");
                        }
                        Ok(m) => {
                            let d = compare(&r.out, &m);
                            if d.is_empty() {
                                let cl = classify(&case, &r);
                                if k < sweep && !cl.contains(TARGETS[k as usize]) {
                                    t.errors.push(format!(
                                        "{}: the directed case does not exercise its class",
                                        case.name
                                    ));
                                }
                                for c in cl {
                                    *t.coverage.entry(c).or_default() += 1;
                                }
                            } else {
                                t.mismatches.push((
                                    case.name.clone(),
                                    format!("{}\n    case: {case:?}", d.join("\n    ")),
                                ));
                            }
                        }
                    }
                }
            });
        }
    });
    Arc::try_unwrap(total).ok().unwrap().into_inner().unwrap()
}

impl Stats {
    /// Print the report; whether the phase passed (no mismatch or error, every
    /// class covered).
    pub fn report(&self, title: &str) -> bool {
        println!("{title}: {} cases", self.cases);
        for (o, n) in &self.outcomes {
            println!("    {o:<44} {n}");
        }
        let missing: Vec<&&str> = TARGETS
            .iter()
            .filter(|t| !self.coverage.contains_key(**t))
            .collect();
        println!(
            "  input coverage: {}/{} classes{}",
            TARGETS.len() - missing.len(),
            TARGETS.len(),
            if missing.is_empty() {
                String::new()
            } else {
                format!("; MISSING {missing:?}")
            }
        );
        for (n, m) in self.mismatches.iter().take(10) {
            println!("  MISMATCH {n}\n    {m}");
        }
        for e in self.errors.iter().take(10) {
            println!("  ERROR {e}");
        }
        println!(
            "  input mismatches: {}, errors: {}",
            self.mismatches.len(),
            self.errors.len()
        );
        self.mismatches.is_empty() && self.errors.is_empty() && missing.is_empty()
    }
}
