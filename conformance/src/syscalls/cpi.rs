//! The cross-program invocation (group D) syscalls (`Sbpf/Syscalls/Cpi.lean`):
//! `sol_invoke_signed_c` and `sol_invoke_signed_rust`.
//!
//! The reference runs the real `cpi_common` (solana-program-runtime 4.3.0)
//! against a real callee: a builtin program registered in the mock
//! `InvokeContext`'s program cache (`Callee`), which executes a script of
//! `BorrowedInstructionAccount` operations (lamports, resize, writes, owner,
//! return data, logs, compute units, failure) on the instruction the caller
//! built. The callee records what it observed on entry (its instruction
//! accounts and data, its stack height, every transaction account) and what
//! it did (outcome, compute units, log messages, return data, every account
//! after it); `model_env` hands those records to the model as the oracle
//! `CpiEnv.callees` (`Sbpf/Env/Cpi.lean`). The model checks the entry
//! records against its own caller-side computation, so what the caller side
//! does before the call is compared too.
//!
//! A case's `CpiEnv` gives the transaction accounts' states (by position in
//! `Env::tx.accounts`), the serialized account metadata of the caller's
//! memory context, and the account data regions: regions that map an
//! account's own data buffer (`create_memory_region_of_account`, as the
//! serializer builds them with `account_data_direct_mapping`). `vm::run_env`
//! adds those regions to the mapping (`data_regions`), passes the metadata
//! (`metadata`), and after the run reads the final data regions back
//! (`observe`); the difftest compares them with the model's (`compare`,
//! `vm_byte`). The serialized key / owner / lamports / length fields live in
//! ordinary case regions ("headers"), laid out like the serializer's
//! (key, owner, lamports, length, then the data region; the next account a
//! `MAX_PERMITTED_DATA_INCREASE` gap further).

use std::{cell::RefCell, sync::Arc};

use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use solana_program_runtime::{
    __private::{InstructionError, ReadableAccount},
    invoke_context::InvokeContext,
    memory_context::SerializedAccountMetadata,
    program_cache_entry::ProgramCacheEntry,
    serialization::create_memory_region_of_account,
    stable_log,
};
use solana_pubkey::Pubkey;
use solana_sbpf::{
    ebpf::{MM_HEAP_START, MM_INPUT_START, MM_STACK_START},
    error::EbpfError,
    memory_region::MemoryRegion,
    program::BuiltinFunctionDefinition,
    vm::ContextObject,
};

use super::{hash, Call, Charges, ErrKind, Group, Mem, RunState, SweepCtx};
use crate::{
    difftest::hexser,
    env::{Env, Ix, Level},
    generate::{ptr, Asm, Layout, Rng},
    vm::{Ctx2, RegionSpec},
};

pub const INVOKE_C: u32 = hash("sol_invoke_signed_c");
pub const INVOKE_RUST: u32 = hash("sol_invoke_signed_rust");

/* ------------------------------------------------------------------------ */
/* The environment.                                                         */
/* ------------------------------------------------------------------------ */

/// A transaction account's state (`Env::tx.accounts[i]`'s key is the key).
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct Acct {
    pub lamports: u64,
    pub owner: [u8; 32],
    #[serde(with = "hexser", default)]
    pub data: Vec<u8>,
    #[serde(default)]
    pub executable: bool,
    /// Registered as the `Callee` builtin (the owner should be the native
    /// loader).
    #[serde(default)]
    pub builtin: bool,
}

/// `SerializedAccountMetadata` of one caller instruction account.
#[derive(Clone, Copy, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct Meta {
    pub key: u64,
    pub owner: u64,
    pub lamports: u64,
    pub data: u64,
    pub len: u64,
}

/// One operation of the callee's script, on its instruction account `i`.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum Op {
    Consume(u64),
    Log(String),
    SetLamports(u16, u64),
    Transfer(u16, u16, u64),
    Resize(u16, u64),
    Write(u16, u64, #[serde(with = "hexser")] Vec<u8>),
    Assign(u16, [u8; 32]),
    Return(#[serde(with = "hexser")] Vec<u8>),
    Fail(u32),
}

/// The group's part of a case's environment.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct CpiEnv {
    /// The states of `Env::tx.accounts`, by position (missing: default).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub accounts: Vec<Acct>,
    /// The caller memory context's account metadata, by index in the
    /// current instruction.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub meta: Vec<Meta>,
    /// Account data regions: (start, transaction index of the account).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub data: Vec<(u64, u16)>,
    /// What every `Callee` invocation does.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub script: Vec<Op>,
}

impl CpiEnv {
    pub fn is_default(&self) -> bool {
        *self == Self::default()
    }
}

fn native_loader() -> [u8; 32] {
    solana_sdk_ids::native_loader::id().to_bytes()
}

/// The `AccountSharedData` of `Env::tx.accounts[i]` (`vm::with_env!`).
pub fn account(env: &CpiEnv, i: usize) -> solana_account::AccountSharedData {
    let a = env.accounts.get(i).cloned().unwrap_or_default();
    solana_account::Account {
        lamports: a.lamports,
        data: a.data,
        owner: Pubkey::new_from_array(a.owner),
        executable: a.executable,
        rent_epoch: 0,
    }
    .into()
}

/* ------------------------------------------------------------------------ */
/* The callee.                                                              */
/* ------------------------------------------------------------------------ */

thread_local! {
    static SCRIPT: RefCell<Vec<Op>> = const { RefCell::new(Vec::new()) };
    /// The callee records of the current run (the oracle).
    static RECORDS: RefCell<Vec<Value>> = const { RefCell::new(Vec::new()) };
    /// What the last reference run ended with (for `classify`).
    static LAST: RefCell<Last> = RefCell::new(Last::default());
}

/// The end of the last reference run.
#[derive(Clone, Debug, Default)]
struct Last {
    /// The syscall error, `{:?}`.
    err: Option<String>,
    /// The faulting `(address, length)` of an access violation inside it.
    access: Option<(u64, u64)>,
    /// The callee records.
    records: Vec<Value>,
}

/// Every transaction account, as the model's `CpiAccount`.
fn accounts_json(ic: &InvokeContext) -> Vec<Value> {
    let tc = &ic.transaction_context;
    (0..tc.get_number_of_accounts())
        .map(|i| {
            let key = tc.get_key_of_account_at_index(i).unwrap();
            let a = tc.accounts().try_borrow(i).unwrap();
            json!({
                "key": hexser::encode(key.as_ref()),
                "lamports": a.lamports(),
                "owner": hexser::encode(a.owner().as_ref()),
                "data": hexser::encode(a.data()),
                "executable": a.executable(),
            })
        })
        .collect()
}

/// The current instruction's accounts as `[index, signer, writable]`.
fn ix_accounts_json(ic: &InvokeContext) -> Vec<Value> {
    let c = ic
        .transaction_context
        .get_current_instruction_context()
        .unwrap();
    (0..c.get_number_of_instruction_accounts())
        .map(|j| {
            json!([
                c.get_index_of_instruction_account_in_transaction(j)
                    .unwrap(),
                c.is_instruction_account_signer(j).unwrap(),
                c.is_instruction_account_writable(j).unwrap()
            ])
        })
        .collect()
}

/// One script operation.
fn op(ic: &mut InvokeContext, o: &Op, logs: &mut Vec<String>) -> Result<(), InstructionError> {
    macro_rules! acc {
        ($i:expr, |$a:ident| $body:expr) => {{
            let c = ic.transaction_context.get_current_instruction_context()?;
            let mut $a = c.try_borrow_instruction_account($i)?;
            $body
        }};
    }
    match o {
        Op::Consume(n) => ic
            .compute_meter
            .consume_checked(*n)
            .map_err(|_| InstructionError::ComputationalBudgetExceeded),
        Op::Log(m) => {
            stable_log::program_log(&ic.get_log_collector(), m);
            logs.push(format!("Program log: {m}"));
            Ok(())
        }
        Op::SetLamports(i, v) => acc!(*i, |a| a.set_lamports(*v)),
        Op::Transfer(x, y, n) => {
            acc!(*x, |a| a.checked_sub_lamports(*n))?;
            acc!(*y, |a| a.checked_add_lamports(*n))
        }
        Op::Resize(i, n) => acc!(*i, |a| a.set_data_length(*n as usize)),
        Op::Write(i, off, bytes) => acc!(*i, |a| {
            let d = a.get_data_mut()?;
            let off = *off as usize;
            d.get_mut(off..off + bytes.len())
                .ok_or(InstructionError::AccountDataTooSmall)?
                .copy_from_slice(bytes);
            Ok(())
        }),
        Op::Assign(i, o) => acc!(*i, |a| a.set_owner(o)),
        Op::Return(d) => {
            let c = ic.transaction_context.get_current_instruction_context()?;
            let p = *c.get_program_key()?;
            ic.transaction_context.set_return_data(p, d.clone())
        }
        Op::Fail(c) => Err(InstructionError::Custom(*c)),
    }
}

fn callee(ic: &mut InvokeContext) -> Result<(), InstructionError> {
    let c = ic.transaction_context.get_current_instruction_context()?;
    let program = *c.get_program_key()?;
    let data = c.get_instruction_data().to_vec();
    let height = ic.get_stack_height();
    let accounts = ix_accounts_json(ic);
    let pre = accounts_json(ic);
    let start = ic.get_remaining();
    let mut logs = vec![format!("Program {program} invoke [{height}]")];
    let script = SCRIPT.with(|s| s.borrow().clone());
    let mut result = Ok(());
    for o in &script {
        result = op(ic, o, &mut logs);
        if result.is_err() {
            break;
        }
    }
    let consumed = start - ic.get_remaining();
    match &result {
        Ok(()) => logs.push(format!("Program {program} success")),
        Err(e) => logs.push(format!("Program {program} failed: {e}")),
    }
    let (rp, rd) = ic.transaction_context.get_return_data();
    let record = json!({
        "program": hexser::encode(program.as_ref()),
        "height": height,
        "accounts": accounts,
        "data": hexser::encode(&data),
        "pre": pre,
        "ok": result.is_ok() && consumed > 0,
        "consumed": consumed,
        "logs": logs.iter().map(|l| hexser::encode(l.as_bytes())).collect::<Vec<_>>(),
        "return_program": hexser::encode(rp.as_ref()),
        "return_data": hexser::encode(rd),
        "post": accounts_json(ic),
    });
    RECORDS.with(|r| r.borrow_mut().push(record));
    result
}

solana_program_runtime::declare_process_instruction!(Callee, 0, |invoke_context| {
    callee(invoke_context)
});

/// Configure the `InvokeContext` for `env`: register the `Callee` builtins
/// and install the script.
pub fn configure(ic: &mut Ctx2, env: &CpiEnv) -> Result<(), String> {
    SCRIPT.with(|s| *s.borrow_mut() = env.script.clone());
    for (i, a) in env.accounts.iter().enumerate() {
        if a.builtin {
            let key = *ic
                .transaction_context
                .get_key_of_account_at_index(2 + i as u16)
                .map_err(|e| format!("builtin {i}: {e:?}"))?;
            ic.program_cache_for_tx_batch.replenish(
                key,
                Arc::new(ProgramCacheEntry::new_builtin(0, Callee::register)),
            );
        }
    }
    Ok(())
}

/* ------------------------------------------------------------------------ */
/* Memory: data regions, metadata, observation.                             */
/* ------------------------------------------------------------------------ */

/// Start of a reference run.
pub fn begin_run() {
    RECORDS.with(|r| r.borrow_mut().clear());
}

/// The account data regions of `env`, mapping the accounts' buffers
/// (`create_memory_region_of_account` on the current instruction's account).
pub fn data_regions(ic: &mut Ctx2, env: &CpiEnv, mrs: &mut Vec<MemoryRegion>) {
    for &(vaddr, t) in &env.data {
        let c = ic
            .transaction_context
            .get_current_instruction_context()
            .unwrap();
        let i = c
            .get_index_of_account_in_instruction(t)
            .expect("a data region's account is a caller instruction account");
        let mut a = c.try_borrow_instruction_account(i).unwrap();
        assert!(!a.is_shared());
        mrs.push(create_memory_region_of_account(&mut a, vaddr).unwrap());
    }
}

/// The caller memory context's `accounts_metadata`.
pub fn metadata(env: &CpiEnv) -> Vec<SerializedAccountMetadata> {
    env.meta
        .iter()
        .map(|m| SerializedAccountMetadata {
            vm_addr: m.key,
            original_data_len: m.len as usize,
            vm_data_addr: m.data,
            vm_key_addr: m.key,
            vm_lamports_addr: m.lamports,
            vm_owner_addr: m.owner,
        })
        .collect()
}

/// A final account data region: start, length, writable, contents (`None`:
/// no region starts there any more).
pub type DataRegion = Option<(u64, u64, bool, Vec<u8>)>;

/// The final account data regions of a run, one per `CpiEnv::data`.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Observed {
    pub regions: Vec<DataRegion>,
}

/// After a reference run: read the data regions back, and remember the end
/// of the run for `classify`.
pub fn observe(ic: &InvokeContext, env: &CpiEnv, result: &Result<u64, EbpfError>) -> Observed {
    let mut last = Last {
        records: RECORDS.with(|r| r.borrow().clone()),
        ..Last::default()
    };
    if let Err(EbpfError::SyscallError(e)) = result {
        last.err = Some(format!("{e:?}"));
        if let Some(
            EbpfError::AccessViolation(_, a, n, _) | EbpfError::StackAccessViolation(_, a, n, _),
        ) = e.downcast_ref::<EbpfError>()
        {
            last.access = Some((*a, *n));
        }
    }
    LAST.with(|l| *l.borrow_mut() = last);
    // After a failure the runtime discards the memory, and a data region may
    // still point to a buffer the callee reallocated.
    if result.is_err() {
        return Observed::default();
    }
    let Ok(mapping) = ic.memory_contexts.memory_mapping() else {
        return Observed::default();
    };
    let regions = env
        .data
        .iter()
        .map(|&(vaddr, _)| {
            mapping
                .get_regions()
                .iter()
                .find(|r| r.vm_addr_range().start == vaddr)
                .map(|r| {
                    let host = r.host_buffer();
                    let w = host.is_mutable();
                    let bytes = unsafe { &*host.ptr() }.to_vec();
                    (vaddr, bytes.len() as u64, w, bytes)
                })
        })
        .collect();
    Observed { regions }
}

/// The byte at `addr` in the final account data regions.
pub fn vm_byte(o: &Observed, addr: u64) -> Option<u8> {
    o.regions
        .iter()
        .flatten()
        .find_map(|(s, n, _, b)| (addr >= *s && addr - *s < *n).then(|| b[(addr - *s) as usize]))
}

/// Differences between the model's final data regions (`cpi_regions`) and
/// the VM's.
pub fn compare(o: &Observed, m: &Value) -> Vec<String> {
    if o.regions.is_empty() {
        return Vec::new();
    }
    let ours: Vec<DataRegion> = m["cpi_regions"]
        .as_array()
        .map(|a| {
            a.iter()
                .map(|e| {
                    let e = e.as_array()?;
                    Some((
                        e[0].as_u64()?,
                        e[1].as_u64()?,
                        e[2].as_bool()?,
                        hexser::decode(e[3].as_str()?).ok()?,
                    ))
                })
                .collect()
        })
        .unwrap_or_default();
    if ours != o.regions {
        let show = |v: &[DataRegion]| {
            v.iter()
                .map(|r| match r {
                    Some((s, n, w, b)) => format!("{s:#x}+{n} w={w} {}", hexser::encode(b)),
                    None => "none".into(),
                })
                .collect::<Vec<_>>()
        };
        vec![format!(
            "cpi data regions: model {:?}, vm {:?}",
            show(&ours),
            show(&o.regions)
        )]
    } else {
        Vec::new()
    }
}

/// The caller instruction account (first occurrence) of transaction account
/// `t`: (signer, writable).
fn caller_flags(env: &Env, t: u16) -> Option<(bool, bool)> {
    env.tx
        .current
        .accounts
        .iter()
        .find(|a| a.0 == t)
        .map(|a| (a.1, a.2))
}

/// The account data regions for the model: the account's data, writable iff
/// the caller may change it (`create_memory_region_of_account`: writable in
/// the caller and owned by the caller program; the buffers are never shared).
pub fn model_regions(env: &Env) -> Vec<Value> {
    env.cpi
        .data
        .iter()
        .map(|&(vaddr, t)| {
            let a = env
                .cpi
                .accounts
                .get(t as usize - 2)
                .cloned()
                .unwrap_or_default();
            let w = caller_flags(env, t).is_some_and(|f| f.1) && a.owner == env.program_id;
            json!({"vaddr": vaddr, "len": a.data.len(), "writable": w,
                   "data": hexser::encode(&a.data)})
        })
        .collect()
}

/// The model's `env.cpi` object (`Sbpf/Run/Cpi.lean`): what the runtime made
/// of the environment, and the callee records of the last reference run.
pub fn model_env(ic: &Ctx2, env: &CpiEnv) -> Value {
    let tc = &ic.transaction_context;
    let stack: Vec<Value> = (0..tc.get_instruction_stack_height())
        .map(|l| {
            let c = tc.get_instruction_context_at_nesting_level(l).unwrap();
            json!(hexser::encode(c.get_program_key().unwrap().as_ref()))
        })
        .collect();
    json!({
        "accounts": accounts_json(ic),
        "caller": ix_accounts_json(ic),
        "meta": env.meta.iter().map(|m| json!([m.key, m.owner, m.lamports, m.data, m.len])).collect::<Vec<_>>(),
        "bindings": env.data.iter().map(|(a, t)| json!([a, t])).collect::<Vec<_>>(),
        "stack": stack,
        "trace_called": tc.number_of_called_instructions_in_trace(),
        "trace_capacity": tc.get_instruction_trace_capacity(),
        "stack_capacity": tc.get_instruction_stack_capacity(),
        "precompiles": Vec::<Value>::new(),
        "callees": RECORDS.with(|r| r.borrow().clone()),
    })
}

/* ------------------------------------------------------------------------ */
/* Reading a call's structures back from memory.                            */
/* ------------------------------------------------------------------------ */

/// The ABI of a call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Abi {
    C,
    Rust,
}

impl Abi {
    fn of(h: u32) -> Abi {
        if h == INVOKE_C {
            Abi::C
        } else {
            Abi::Rust
        }
    }
    fn info_size(self) -> u64 {
        match self {
            Abi::C => 56,
            Abi::Rust => 48,
        }
    }
}

/// A meta: its key's address (C) and its key.
type MetaRef = (Option<u64>, Option<[u8; 32]>);
/// A signer: its seed slice (address, length) and its seeds (address, length).
type SignerRef = (u64, u64, Vec<(u64, u64)>);

/// A CPI's structures as the initial memory holds them (`None` fields:
/// unreadable).
#[derive(Default, Debug)]
struct Parsed {
    pid_addr: Option<u64>,
    metas_addr: u64,
    metas_len: u64,
    data_addr: u64,
    data_len: u64,
    /// The metas: key address (C) and key.
    metas: Option<Vec<MetaRef>>,
    signers: Vec<SignerRef>,
    /// Per info: key ptr, key, lamports rc/ptr, data rc/ptr, owner ptr, len addr.
    infos: Vec<Info>,
}

#[derive(Default, Debug, Clone)]
struct Info {
    key_ptr: u64,
    key: Option<[u8; 32]>,
    lamports_rc: u64,
    lamports: Option<u64>,
    data_rc: u64,
    data: Option<u64>,
    owner: u64,
    len_addr: u64,
    len: Option<u64>,
}

fn key_at(m: &Mem, a: u64) -> Option<[u8; 32]> {
    m.bytes(a, 32).map(|b| b.try_into().unwrap())
}

fn parse(c: &Call) -> Option<Parsed> {
    let m = c.mem?;
    let abi = Abi::of(c.h);
    let [ix, infos, infos_len, seeds, seeds_len] = c.args;
    let mut p = Parsed::default();
    match abi {
        Abi::Rust => {
            p.metas_addr = m.u64(ix)?;
            p.metas_len = m.u64(ix + 16)?;
            p.data_addr = m.u64(ix + 24)?;
            p.data_len = m.u64(ix + 40)?;
            p.metas = (p.metas_len <= 300).then(|| {
                (0..p.metas_len)
                    .map(|i| (None, key_at(&m, p.metas_addr + 34 * i)))
                    .collect()
            });
        }
        Abi::C => {
            p.pid_addr = m.u64(ix);
            p.metas_addr = m.u64(ix + 8)?;
            p.metas_len = m.u64(ix + 16)?;
            p.data_addr = m.u64(ix + 24)?;
            p.data_len = m.u64(ix + 32)?;
            p.metas = (p.metas_len <= 300).then(|| {
                (0..p.metas_len)
                    .map(|i| {
                        let a = m.u64(p.metas_addr + 16 * i);
                        (a, a.and_then(|a| key_at(&m, a)))
                    })
                    .collect()
            });
        }
    }
    if seeds_len <= 20 {
        for j in 0..seeds_len {
            let (Some(sp), Some(sl)) = (m.u64(seeds + 16 * j), m.u64(seeds + 16 * j + 8)) else {
                break;
            };
            let inner = (0..sl.min(20))
                .map_while(|k| Some((m.u64(sp + 16 * k)?, m.u64(sp + 16 * k + 8)?)))
                .collect();
            p.signers.push((sp, sl, inner));
        }
    }
    if infos_len <= 300 {
        let size = abi.info_size();
        for k in 0..infos_len {
            let a = infos.wrapping_add(size * k);
            let mut i = Info {
                key_ptr: m.u64(a).unwrap_or(0),
                ..Info::default()
            };
            i.key = key_at(&m, i.key_ptr);
            match abi {
                Abi::Rust => {
                    i.lamports_rc = m.u64(a + 8).unwrap_or(0);
                    i.data_rc = m.u64(a + 16).unwrap_or(0);
                    i.owner = m.u64(a + 24).unwrap_or(0);
                    i.lamports = m.u64(i.lamports_rc.wrapping_add(24));
                    i.data = m.u64(i.data_rc.wrapping_add(24));
                    i.len_addr = i.data_rc.wrapping_add(32);
                }
                Abi::C => {
                    i.lamports = m.u64(a + 8);
                    i.data = m.u64(a + 24);
                    i.owner = m.u64(a + 32).unwrap_or(0);
                    i.len_addr = a + 16;
                }
            }
            i.len = m.u64(i.len_addr);
            p.infos.push(i);
        }
    }
    Some(p)
}

/// The transaction keys of a case (loader, program, `tx.accounts`).
fn tx_keys(env: &Env) -> Vec<[u8; 32]> {
    let mut v = vec![
        solana_sdk_ids::bpf_loader_upgradeable::id().to_bytes(),
        env.program_id,
    ];
    v.extend(env.tx.accounts.iter().copied());
    v
}

fn tx_acct(env: &Env, t: usize) -> Acct {
    if t < 2 {
        return Acct::default();
    }
    env.cpi.accounts.get(t - 2).cloned().unwrap_or_default()
}

/// The callee's accounts the call translates, in order (first occurrences):
/// transaction index, or `None` when a key is not in the transaction.
fn callee_accounts(env: &Env, p: &Parsed) -> Option<Vec<usize>> {
    let keys = tx_keys(env);
    let mut out: Vec<usize> = Vec::new();
    for (_, k) in p.metas.as_ref()? {
        let t = keys.iter().position(|x| Some(x) == k.as_ref())?;
        if !out.contains(&t) {
            out.push(t);
        }
    }
    Some(out)
}

/* ------------------------------------------------------------------------ */
/* The group.                                                               */
/* ------------------------------------------------------------------------ */

pub const GROUP: Group = Group {
    syscalls: &[INVOKE_C, INVOKE_RUST],
    classes,
    charges,
    classify,
    sweep,
    random: Some(random),
};

const COMMON: &[&str] = &[
    // successful calls
    "ok",
    "ok-signers",
    "ok-lamports",
    "ok-callee-grow",
    "ok-callee-shrink",
    "ok-caller-grow",
    "ok-caller-shrink",
    "ok-callee-owner",
    "ok-caller-owner",
    "ok-readonly",
    "ok-executable",
    "ok-dup-metas",
    "ok-return-data",
    "ok-nested",
    "ok-two-calls",
    // limits
    "too-many-metas",
    "data-too-long",
    "too-many-infos",
    "too-many-signers",
    "too-many-seeds",
    "seed-too-long",
    "bad-seeds",
    "slice-too-long",
    // translation
    "ix-oob",
    "ix-unaligned",
    "metas-oob",
    "data-oob",
    "bad-bool",
    "signers-oob",
    "seeds-oob",
    "seed-oob",
    "infos-oob",
    "infos-in-input",
    "info-key-oob",
    "key-ptr",
    "owner-ptr",
    "lamports-ptr",
    "data-ptr",
    "lamports-unmapped",
    "lamports-unaligned",
    "owner-read-only",
    "len-read-only",
    "realloc-entry",
    // accounts and privileges
    "unknown-account",
    "account-not-in-caller",
    "missing-info",
    "missing-metadata",
    "writable-escalation",
    "signer-escalation",
    "unknown-program",
    "program-not-in-caller",
    "unsupported-program",
    "loader-instruction-allowed",
    // the callee's view
    "readonly-lamport-change",
    "external-lamport-spend",
    "resize-readonly",
    "resize-external",
    "owner-not-owned",
    "owner-nonzero-data",
    // push, callee, pop
    "reentrancy",
    "unbalanced",
    "call-depth",
    "trace-full",
    "callee-fails",
    "callee-no-cu",
    "callee-unbalanced",
    // write-back
    "realloc-limit",
    "serialized-len-read-only",
    "region-collision",
    // budget
    "exact-budget",
    "over-budget-invoke",
    "over-budget-ix",
    "over-budget-infos",
    "over-budget-account",
    "over-budget-executable",
    "over-budget-callee",
];

fn classes(h: u32) -> Vec<&'static str> {
    let mut v = COMMON.to_vec();
    match Abi::of(h) {
        Abi::C => v.extend(["pid-oob", "meta-key-oob"]),
        Abi::Rust => v.extend([
            "lamports-rc-oob",
            "data-rc-oob",
            "lamports-rc-in-input",
            "data-rc-in-input",
        ]),
    }
    v
}

/// The charges: `invoke_units`, the instruction, the account infos, then per
/// translated callee account its data length (executable) or the length in
/// its account info, then the callee's consumption.
fn charges(c: &Call, _st: &RunState) -> Option<Charges> {
    let p = parse(c)?;
    let mut v: Charges = vec![("over-budget-invoke", 946)];
    v.push((
        "over-budget-ix",
        p.data_len / 250 + p.metas_len.saturating_mul(34) / 250,
    ));
    v.push(("over-budget-infos", c.args[2].saturating_mul(80) / 250));
    let env = c.env;
    let keys = tx_keys(env);
    for t in callee_accounts(env, &p)? {
        let a = tx_acct(env, t);
        if a.executable {
            v.push(("over-budget-executable", a.data.len() as u64 / 250));
        } else {
            let i = p.infos.iter().find(|i| i.key == Some(keys[t]))?;
            v.push(("over-budget-account", i.len? / 250));
        }
    }
    for o in &env.cpi.script {
        match o {
            Op::Consume(n) => v.push(("over-budget-callee", *n)),
            Op::Fail(_) => break,
            _ => {}
        }
    }
    Some(v)
}

/// The class of a failed call, from the VM's error and logs.
fn failure_class(c: &Call, last: &Last, logs: &[String]) -> Option<&'static str> {
    let err = last.err.as_deref()?;
    let has = |s: &str| logs.iter().any(|l| l.contains(s));
    let p = parse(c);
    let abi = Abi::of(c.h);
    let keys = tx_keys(c.env);
    Some(if err.contains("TooManySigners") {
        "too-many-signers"
    } else if err.contains("MaxInstructionAccountsExceeded") {
        "too-many-metas"
    } else if err.contains("MaxInstructionDataLenExceeded") {
        "data-too-long"
    } else if err.contains("MaxInstructionAccountInfosExceeded") {
        "too-many-infos"
    } else if err.contains("BadSeeds(MaxSeedLengthExceeded)") {
        "seed-too-long"
    } else if err.contains("BadSeeds") {
        "bad-seeds"
    } else if err == "MaxSeedLengthExceeded" {
        "too-many-seeds"
    } else if err == "InvalidArgument" {
        "bad-bool"
    } else if err.contains("ProgramNotSupported") {
        "unsupported-program"
    } else if err == "InvalidLength" {
        "slice-too-long"
    } else if err == "InvalidPointer" {
        for f in ["key", "owner", "lamports", "data"] {
            if has(&format!("Invalid account info pointer `{f}'")) {
                return Some(match f {
                    "key" => "key-ptr",
                    "owner" => "owner-ptr",
                    "lamports" => "lamports-ptr",
                    _ => "data-ptr",
                });
            }
        }
        let p = p?;
        let end = c.args[1].saturating_add(c.args[2].saturating_mul(abi.info_size()));
        if end >= MM_INPUT_START {
            "infos-in-input"
        } else if p
            .infos
            .iter()
            .any(|i| i.lamports_rc.wrapping_add(24) >= MM_INPUT_START)
        {
            "lamports-rc-in-input"
        } else {
            "data-rc-in-input"
        }
    } else if err == "PrivilegeEscalation" {
        if has("writable privilege escalated") {
            "writable-escalation"
        } else {
            "signer-escalation"
        }
    } else if err == "MissingAccount" {
        if has("Unknown program") {
            let pid = logs
                .iter()
                .rev()
                .find(|l| l.starts_with("Unknown program"))?;
            let k = pid.trim_start_matches("Unknown program ");
            if k == solana_sdk_ids::bpf_loader_upgradeable::id().to_string() {
                "loader-instruction-allowed"
            } else if keys
                .iter()
                .any(|x| Pubkey::new_from_array(*x).to_string() == k)
            {
                "program-not-in-caller"
            } else {
                "unknown-program"
            }
        } else if has("Internal error: index mismatch") {
            "missing-metadata"
        } else if has("Instruction references an unknown account") {
            let l = logs
                .iter()
                .rev()
                .find(|l| l.starts_with("Instruction references an unknown account"))?;
            let k = l.trim_start_matches("Instruction references an unknown account ");
            if keys
                .iter()
                .any(|x| Pubkey::new_from_array(*x).to_string() == k)
            {
                "missing-info"
            } else {
                "unknown-account"
            }
        } else {
            "account-not-in-caller"
        }
    } else if err == "InvalidRealloc" {
        if has("Account data size realloc limited") {
            "realloc-limit"
        } else {
            "realloc-entry"
        }
    } else if err == "ReadonlyLamportChange" {
        "readonly-lamport-change"
    } else if err == "ExternalAccountLamportSpend" {
        "external-lamport-spend"
    } else if err == "ReadonlyDataModified" {
        "resize-readonly"
    } else if err == "ExternalAccountDataModified" {
        "resize-external"
    } else if err == "ModifiedProgramId" {
        // whose owner changed: one the caller owns (its data is not zero)
        // or not
        let p = p?;
        let m = c.mem?;
        let mut owned = false;
        for i in &p.infos {
            let Some(k) = i.key else { continue };
            let Some(t) = keys.iter().position(|x| *x == k) else {
                continue;
            };
            let a = tx_acct(c.env, t);
            if key_at(&m, i.owner).is_some_and(|o| o != a.owner) {
                owned |= a.owner == c.env.program_id;
            }
        }
        if owned {
            "owner-nonzero-data"
        } else {
            "owner-not-owned"
        }
    } else if err == "ReentrancyNotAllowed" {
        "reentrancy"
    } else if err == "UnbalancedInstruction" {
        if last.records.is_empty() {
            "unbalanced"
        } else {
            "callee-unbalanced"
        }
    } else if err == "CallDepth" {
        "call-depth"
    } else if err == "MaxInstructionTraceLengthExceeded" {
        "trace-full"
    } else if err.starts_with("Custom") {
        "callee-fails"
    } else if err == "BuiltinProgramsMustConsumeComputeUnits" {
        "callee-no-cu"
    } else if err.starts_with("InvalidMemoryRegion") {
        "region-collision"
    } else if err == "UnalignedPointer" {
        if c.args[0] % 8 != 0 {
            "ix-unaligned"
        } else {
            "lamports-unaligned"
        }
    } else if err.starts_with("AccessViolation") || err.starts_with("StackAccessViolation") {
        let (a, _) = last.access?;
        if a == c.args[0] {
            return Some("ix-oob");
        }
        let p = p?;
        let in_seeds = p.signers.iter().any(|s| s.0 == a);
        let in_seed = p.signers.iter().any(|s| s.2.iter().any(|x| x.0 == a));
        if a == c.args[0] {
            "ix-oob"
        } else if Some(a) == p.pid_addr {
            "pid-oob"
        } else if a == p.metas_addr {
            "metas-oob"
        } else if a == p.data_addr {
            "data-oob"
        } else if a == c.args[3] {
            "signers-oob"
        } else if in_seeds {
            "seeds-oob"
        } else if in_seed {
            "seed-oob"
        } else if a == c.args[1] {
            "infos-oob"
        } else if p
            .metas
            .as_ref()
            .is_some_and(|ms| ms.iter().any(|m| m.0 == Some(a)))
        {
            "meta-key-oob"
        } else if p.infos.iter().any(|i| i.key_ptr == a) {
            "info-key-oob"
        } else if p.infos.iter().any(|i| i.lamports_rc.wrapping_add(24) == a) {
            "lamports-rc-oob"
        } else if p.infos.iter().any(|i| i.data_rc.wrapping_add(24) == a) {
            "data-rc-oob"
        } else if p.infos.iter().any(|i| i.lamports == Some(a)) {
            "lamports-unmapped"
        } else if p.infos.iter().any(|i| i.owner == a) {
            "owner-read-only"
        } else if p.infos.iter().any(|i| i.len_addr == a) {
            "len-read-only"
        } else if p
            .infos
            .iter()
            .any(|i| i.data.is_some_and(|d| d.wrapping_sub(8) == a))
        {
            "serialized-len-read-only"
        } else {
            return None;
        }
    } else {
        return None;
    })
}

/// The classes of a successful call, from the callee records of the run.
fn ok_classes(c: &Call, last: &Last) -> Vec<&'static str> {
    let mut out = vec!["ok"];
    let env = c.env;
    if c.args[4] > 0 {
        out.push("ok-signers");
    }
    if env.tx.stack.len() + 1 > 1 {
        out.push("ok-nested");
    }
    if last.records.len() >= 2 {
        out.push("ok-two-calls");
    }
    let init: Vec<Acct> = (0..tx_keys(env).len()).map(|t| tx_acct(env, t)).collect();
    for r in &last.records {
        let accs = |k: &str| -> Vec<(u64, Vec<u8>, Vec<u8>, bool)> {
            r[k].as_array()
                .into_iter()
                .flatten()
                .map(|a| {
                    (
                        a["lamports"].as_u64().unwrap_or(0),
                        hexser::decode(a["owner"].as_str().unwrap_or("")).unwrap_or_default(),
                        hexser::decode(a["data"].as_str().unwrap_or("")).unwrap_or_default(),
                        a["executable"].as_bool().unwrap_or(false),
                    )
                })
                .collect()
        };
        let (pre, post) = (accs("pre"), accs("post"));
        for (t, (a, b)) in pre.iter().zip(&post).enumerate() {
            let i = init.get(t).cloned().unwrap_or_default();
            if t >= 2 {
                if a.0 != i.lamports || a.0 != b.0 {
                    out.push("ok-lamports");
                }
                if a.2.len() > i.data.len() {
                    out.push("ok-caller-grow");
                }
                if a.2.len() < i.data.len() {
                    out.push("ok-caller-shrink");
                }
                if a.1 != i.owner {
                    out.push("ok-caller-owner");
                }
            }
            if b.2.len() > a.2.len() {
                out.push("ok-callee-grow");
            }
            if b.2.len() < a.2.len() {
                out.push("ok-callee-shrink");
            }
            if b.1 != a.1 {
                out.push("ok-callee-owner");
            }
        }
        let ias: Vec<(u64, bool, bool)> = r["accounts"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(|a| Some((a[0].as_u64()?, a[1].as_bool()?, a[2].as_bool()?)))
            .collect();
        for (j, ia) in ias.iter().enumerate() {
            if ias[..j].iter().any(|x| x.0 == ia.0) {
                out.push("ok-dup-metas");
            }
            let exec = pre.get(ia.0 as usize).is_some_and(|a| a.3);
            if exec {
                out.push("ok-executable");
            } else if !ia.2 {
                out.push("ok-readonly");
            }
        }
        if r["return_data"].as_str().is_some_and(|d| !d.is_empty()) {
            out.push("ok-return-data");
        }
    }
    out.sort();
    out.dedup();
    out
}

fn classify(c: &Call, _st: &mut RunState) -> Vec<&'static str> {
    let last = LAST.with(|l| l.borrow().clone());
    if c.ok() {
        return ok_classes(c, &last);
    }
    if c.failed(ErrKind::Budget) {
        // the budget classes (`charges`)
        return Vec::new();
    }
    // the logs of the run are not in the call; the run's error message and
    // the logs the failure path writes are in the reference's log collector,
    // which `LAST` does not hold: re-derive them from the records and the
    // error (the class-defining messages are the CPI's own)
    let logs = LOGS.with(|l| l.borrow().clone());
    failure_class(c, &last, &logs).into_iter().collect()
}

thread_local! {
    /// The log messages of the last reference run.
    static LOGS: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };
}

/// Remember the log of the last reference run (`vm::run_env`).
pub fn note_logs(logs: &[Vec<u8>]) {
    LOGS.with(|l| {
        *l.borrow_mut() = logs
            .iter()
            .map(|m| String::from_utf8_lossy(m).into_owned())
            .collect()
    });
}

/* ------------------------------------------------------------------------ */
/* Building a CPI in memory.                                                */
/* ------------------------------------------------------------------------ */

/// The stack region of a CPI case (structures are bump-allocated in it).
const STACK_LEN: u64 = 0x10000;
/// Headers: account `j` of the caller at `HDR + j * SLOT`.
pub const HDR: u64 = MM_INPUT_START + 0x10_0000;
pub const SLOT: u64 = 0x1_0000;
/// The header: key, owner, lamports, padding, length; the data region follows.
const HDR_LEN: u64 = 96;
/// A read-only region for structures that must not be writable.
const RO: u64 = MM_INPUT_START + 0x8_0000;

/// A CPI scenario: transaction, caller instruction, the call, the callee.
#[derive(Clone)]
struct Scn {
    abi: Abi,
    /// Accounts after the loader and the caller program: key, state.
    tx: Vec<([u8; 32], Acct)>,
    /// The caller instruction's accounts: (transaction index, signer, writable).
    caller: Vec<(u16, bool, bool)>,
    /// The instruction: metas (key, signer, writable), program, data.
    metas: Vec<([u8; 32], bool, bool)>,
    program: [u8; 32],
    data: Vec<u8>,
    /// The account infos: caller position whose header each describes.
    infos: Vec<usize>,
    signers: Vec<Vec<Vec<u8>>>,
    script: Vec<Op>,
    /// The caller's changes before the call, per caller position:
    /// lamports, owner, data length (in the account info).
    lamports: Vec<Option<u64>>,
    owner: Vec<Option<[u8; 32]>>,
    len: Vec<Option<u64>>,
    /// The instruction stack above the current instruction (programs).
    stack: Vec<u16>,
    /// Top-level instructions before the current one.
    before: usize,
    /// Split each header so that the serialized length is read-only.
    ro_len: bool,
    /// A region right after this caller account's data region.
    collide: Option<usize>,
}

/// Where the built structures are.
#[derive(Default)]
struct Built {
    ix: u64,
    pid: u64,
    metas: u64,
    data: u64,
    infos: u64,
    /// Per info: lamports rc, data rc (Rust).
    rcs: Vec<(u64, u64)>,
    signers: u64,
    seeds: Vec<u64>,
    seed_bytes: Vec<Vec<u64>>,
    /// Per caller position: header address.
    hdr: Vec<u64>,
    args: [u64; 5],
}

/// A bump allocator in the stack region.
struct Bump {
    next: u64,
}

impl Bump {
    fn alloc(&mut self, n: u64) -> u64 {
        let a = self.next;
        self.next = (a + n.max(1) + 15) & !15;
        a
    }
}

fn kbytes(k: &[u8; 32]) -> [u8; 32] {
    *k
}

/// A base scenario: the callee `P` (a builtin), accounts `A` (owned by the
/// caller program, signer and writable), `B` (owned by `P`, writable) and
/// `C` (owned by someone else, read-only); the call passes `A`, `B`, `C`;
/// `P` moves lamports from `B` to `A`.
fn base(rng: &mut Rng, abi: Abi, program_id: [u8; 32]) -> Scn {
    let key = |rng: &mut Rng| super::key(rng);
    let p = key(rng);
    let (a, b, c) = (key(rng), key(rng), key(rng));
    let other = key(rng);
    let tx = vec![
        (
            p,
            Acct {
                lamports: 1,
                owner: native_loader(),
                data: b"callee".to_vec(),
                executable: true,
                builtin: true,
            },
        ),
        (
            a,
            Acct {
                lamports: 1000 + rng.below(1000),
                owner: program_id,
                data: {
                    let n = 8 + rng.below(24) as usize;
                    rng.bytes(n)
                },
                ..Acct::default()
            },
        ),
        (
            b,
            Acct {
                lamports: 500 + rng.below(500),
                owner: p,
                data: vec![0; 8 + rng.below(8) as usize],
                ..Acct::default()
            },
        ),
        (
            c,
            Acct {
                lamports: 7,
                owner: other,
                data: rng.bytes(4),
                ..Acct::default()
            },
        ),
    ];
    Scn {
        abi,
        tx,
        caller: vec![
            (2, false, false),
            (3, true, true),
            (4, false, true),
            (5, false, false),
        ],
        metas: vec![(a, true, true), (b, false, true), (c, false, false)],
        program: p,
        data: {
            let n = 1 + rng.below(16) as usize;
            rng.bytes(n)
        },
        infos: vec![1, 2, 3],
        signers: Vec::new(),
        script: vec![
            Op::Consume(1 + rng.below(50)),
            Op::Log("callee".into()),
            Op::Transfer(1, 0, 1 + rng.below(10)),
        ],
        lamports: vec![None; 4],
        owner: vec![None; 4],
        len: vec![None; 4],
        stack: Vec::new(),
        before: 0,
        ro_len: false,
        collide: None,
    }
}

/// Lay `scn` out in `s` (regions, memory, environment) and return where.
fn build(s: &mut SweepCtx, scn: &Scn) -> Built {
    let mut b = Built::default();
    // regions: a stack for the structures, a small heap, the headers
    s.regions = vec![
        RegionSpec {
            vaddr: MM_STACK_START,
            len: STACK_LEN,
            writable: true,
            data: Vec::new(),
        },
        RegionSpec {
            vaddr: MM_HEAP_START,
            len: 256,
            writable: true,
            data: Vec::new(),
        },
        RegionSpec {
            vaddr: RO,
            len: 0x1000,
            writable: false,
            data: Vec::new(),
        },
    ];
    let mut bump = Bump {
        next: MM_STACK_START + 0x40,
    };
    // the environment: the transaction and the current instruction
    let env = &mut s.env;
    env.tx.accounts = scn.tx.iter().map(|t| t.0).collect();
    env.cpi.accounts = scn.tx.iter().map(|t| t.1.clone()).collect();
    env.cpi.script = scn.script.clone();
    env.tx.current = Ix {
        program: 1,
        accounts: scn.caller.clone(),
        data: Vec::new(),
        cpis: Vec::new(),
    };
    env.tx.stack = scn
        .stack
        .iter()
        .map(|&p| Level {
            ix: Ix {
                program: p,
                ..Ix::default()
            },
            done: Vec::new(),
        })
        .collect();
    env.tx.before = (0..scn.before).map(|_| Ix::default()).collect();
    // headers and data regions, per caller position (repeats share)
    let program_id = s.env.program_id;
    let mut metas = Vec::new();
    let mut data = Vec::new();
    for (j, &(t, _, _)) in scn.caller.iter().enumerate() {
        if let Some(first) = scn.caller[..j].iter().position(|c| c.0 == t) {
            b.hdr.push(b.hdr[first]);
            metas.push(metas[first]);
            continue;
        }
        let h = HDR + j as u64 * SLOT;
        b.hdr.push(h);
        let (key, acct) = if t >= 2 {
            scn.tx[t as usize - 2].clone()
        } else {
            (if t == 1 { program_id } else { [0; 32] }, Acct::default())
        };
        let mut hb = Vec::new();
        hb.extend(key);
        hb.extend(scn.owner[j].unwrap_or(acct.owner));
        hb.extend(scn.lamports[j].unwrap_or(acct.lamports).to_le_bytes());
        hb.extend([0u8; 16]);
        hb.extend((acct.data.len() as u64).to_le_bytes());
        if scn.ro_len {
            s.regions.push(RegionSpec {
                vaddr: h,
                len: 72,
                writable: true,
                data: hb[..72].to_vec(),
            });
            s.regions.push(RegionSpec {
                vaddr: h + 72,
                len: HDR_LEN - 72,
                writable: false,
                data: hb[72..].to_vec(),
            });
        } else {
            s.regions.push(RegionSpec {
                vaddr: h,
                len: HDR_LEN,
                writable: true,
                data: hb,
            });
        }
        if scn.collide == Some(j) {
            s.regions.push(RegionSpec {
                vaddr: h + HDR_LEN + acct.data.len() as u64 + 64,
                len: 16,
                writable: true,
                data: vec![0x5a; 16],
            });
        }
        if t >= 2 {
            data.push((h + HDR_LEN, t));
        }
        metas.push(Meta {
            key: h,
            owner: h + 32,
            lamports: h + 64,
            data: h + HDR_LEN,
            len: acct.data.len() as u64,
        });
    }
    s.env.cpi.meta = metas;
    s.env.cpi.data = data;
    // the instruction
    b.data = bump.alloc(scn.data.len() as u64);
    s.put(b.data, &scn.data);
    match scn.abi {
        Abi::Rust => {
            b.metas = bump.alloc(34 * scn.metas.len() as u64);
            for (i, (k, sg, w)) in scn.metas.iter().enumerate() {
                let mut m = kbytes(k).to_vec();
                m.extend([*sg as u8, *w as u8]);
                s.put(b.metas + 34 * i as u64, &m);
            }
            b.ix = bump.alloc(80);
            let mut ix = Vec::new();
            for v in [
                b.metas,
                scn.metas.len() as u64,
                scn.metas.len() as u64,
                b.data,
                scn.data.len() as u64,
                scn.data.len() as u64,
            ] {
                ix.extend(v.to_le_bytes());
            }
            ix.extend(scn.program);
            s.put(b.ix, &ix);
        }
        Abi::C => {
            b.pid = bump.alloc(32);
            s.put(b.pid, &scn.program);
            let keys = bump.alloc(32 * scn.metas.len() as u64);
            b.metas = bump.alloc(16 * scn.metas.len() as u64);
            for (i, (k, sg, w)) in scn.metas.iter().enumerate() {
                let ka = keys + 32 * i as u64;
                s.put(ka, k);
                let mut m = ka.to_le_bytes().to_vec();
                m.extend([*w as u8, *sg as u8, 0, 0, 0, 0, 0, 0]);
                s.put(b.metas + 16 * i as u64, &m);
            }
            b.ix = bump.alloc(40);
            let mut ix = Vec::new();
            for v in [
                b.pid,
                b.metas,
                scn.metas.len() as u64,
                b.data,
                scn.data.len() as u64,
            ] {
                ix.extend(v.to_le_bytes());
            }
            s.put(b.ix, &ix);
        }
    }
    // the signer seeds
    b.signers = bump.alloc(16 * scn.signers.len() as u64);
    for (j, seeds) in scn.signers.iter().enumerate() {
        let arr = bump.alloc(16 * seeds.len() as u64);
        b.seeds.push(arr);
        let mut sb = Vec::new();
        for (k, seed) in seeds.iter().enumerate() {
            let a = bump.alloc(seed.len() as u64);
            s.put(a, seed);
            sb.push(a);
            let mut e = a.to_le_bytes().to_vec();
            e.extend((seed.len() as u64).to_le_bytes());
            s.put(arr + 16 * k as u64, &e);
        }
        b.seed_bytes.push(sb);
        let mut e = arr.to_le_bytes().to_vec();
        e.extend((seeds.len() as u64).to_le_bytes());
        s.put(b.signers + 16 * j as u64, &e);
    }
    // the account infos
    let size = scn.abi.info_size();
    b.infos = bump.alloc(size * scn.infos.len() as u64);
    for (k, &j) in scn.infos.iter().enumerate() {
        let h = b.hdr[j];
        let (t, sg, w) = scn.caller[j];
        let dlen = if t >= 2 {
            scn.tx[t as usize - 2].1.data.len() as u64
        } else {
            0
        };
        let len = scn.len[j].unwrap_or(dlen);
        let a = b.infos + size * k as u64;
        let mut info = Vec::new();
        match scn.abi {
            Abi::Rust => {
                let lrc = bump.alloc(32);
                let drc = bump.alloc(40);
                let mut l = Vec::new();
                for v in [1u64, 1, 0, h + 64] {
                    l.extend(v.to_le_bytes());
                }
                s.put(lrc, &l);
                let mut d = Vec::new();
                for v in [1u64, 1, 0, h + HDR_LEN, len] {
                    d.extend(v.to_le_bytes());
                }
                s.put(drc, &d);
                b.rcs.push((lrc, drc));
                for v in [h, lrc, drc, h + 32, 0] {
                    info.extend(v.to_le_bytes());
                }
                info.extend([sg as u8, w as u8, 0, 0, 0, 0, 0, 0]);
            }
            Abi::C => {
                for v in [h, h + 64, len, h + HDR_LEN, h + 32, 0] {
                    info.extend(v.to_le_bytes());
                }
                info.extend([sg as u8, w as u8, 0, 0, 0, 0, 0, 0]);
            }
        }
        s.put(a, &info);
    }
    b.args = [
        b.ix,
        b.infos,
        scn.infos.len() as u64,
        b.signers,
        scn.signers.len() as u64,
    ];
    b
}

/// `lo + below(span)` random bytes.
fn rb(rng: &mut Rng, lo: usize, span: u64) -> Vec<u8> {
    let n = lo + rng.below(span) as usize;
    rng.bytes(n)
}

/// The heap / stack scratch address no structure uses.
const UNMAPPED: u64 = MM_HEAP_START + 0x10_0000;

/// Seeds whose address is a valid program address for `program`, or (with
/// `on_curve`) one that is a curve point.
fn find_seeds(rng: &mut Rng, program: &[u8; 32], on_curve: bool) -> (Vec<Vec<u8>>, [u8; 32]) {
    loop {
        let seeds = vec![rb(rng, 1, 32), rb(rng, 0, 8)];
        let refs: Vec<&[u8]> = seeds.iter().map(|s| s.as_slice()).collect();
        match Pubkey::create_program_address(&refs, &Pubkey::new_from_array(*program)) {
            Ok(k) if !on_curve => return (seeds, k.to_bytes()),
            Err(_) if on_curve => return (seeds, [0; 32]),
            _ => {}
        }
    }
}

fn sweep(s: &mut SweepCtx, h: u32, class: &str) -> Result<(), String> {
    scenario(s, h, class, false)
}

/// Random extra work on top of a scenario: callee operations (which may
/// fail) and caller changes before the call.
fn perturb(rng: &mut Rng, scn: &mut Scn) {
    let n = scn.metas.len().max(1) as u64;
    for _ in 0..rng.below(5) {
        let valid = rng.chance(3, 4);
        // B (index 1) is the callee's own writable account
        let i = if valid { 1 } else { rng.below(n + 1) as u16 };
        let j = if valid {
            rng.below(2) as u16
        } else {
            rng.below(n) as u16
        };
        let o = match rng.below(9) {
            0 => Op::Consume(1 + rng.below(300)),
            1 => Op::Log(format!("op {}", rng.below(1000))),
            2 => Op::Transfer(i, j, rng.below(20)),
            3 => {
                let len = if rng.chance(1, 4) {
                    10_200 + rng.below(100)
                } else {
                    rng.below(64)
                };
                Op::Resize(i, len)
            }
            4 => Op::Write(i, rng.below(8), rb(rng, 1, 8)),
            5 if valid => Op::Resize(1, 0),
            5 => Op::Assign(i, super::key(rng)),
            6 => Op::Return(rb(rng, 0, 40)),
            7 if valid => Op::Transfer(1, 0, rng.below(5)),
            7 => Op::SetLamports(i, rng.below(2000)),
            _ => Op::Consume(1),
        };
        let at = rng.below(scn.script.len() as u64 + 1) as usize;
        scn.script.insert(at, o);
    }
    if rng.chance(1, 3) {
        // a balanced move between A and B in the caller's memory
        let m = 1 + rng.below(100);
        scn.lamports[1] = Some(scn.tx[1].1.lamports - m);
        scn.lamports[2] = Some(scn.tx[2].1.lamports + m);
    }
    if rng.chance(1, 3) {
        let l = scn.tx[1].1.data.len() as u64;
        scn.len[1] = Some(if rng.chance(1, 2) {
            rng.below(l + 1)
        } else {
            l + rng.below(3000)
        });
    }
    if rng.chance(1, 6) {
        let k = rng.below(scn.metas.len() as u64) as usize;
        let m = scn.metas[k];
        scn.metas.push((m.0, rng.chance(1, 2), rng.chance(1, 2)));
    }
}

/// The scenario of `class` laid out in `s` and the call emitted; `extra`:
/// randomly perturbed (`perturb`), with sometimes a first call.
fn scenario(s: &mut SweepCtx, h: u32, class: &str, extra: bool) -> Result<(), String> {
    let abi = Abi::of(h);
    let pid = s.env.program_id;
    let mut scn = base(s.rng, abi, pid);
    let rng = &mut *s.rng;
    // the scenario
    match class {
        "ok" | "ok-readonly" | "missing-metadata" => {}
        "ok-signers" | "bad-seeds" => {
            let (seeds, k) = find_seeds(rng, &pid, class == "bad-seeds");
            // the derived account signs in the callee without signing in
            // the caller
            scn.tx[3].0 = k;
            scn.metas[2] = (k, true, false);
            scn.signers = vec![seeds];
        }
        "ok-lamports" => {
            let a = scn.tx[1].1.lamports;
            let b = scn.tx[2].1.lamports;
            let n = 1 + rng.below(100);
            scn.lamports[1] = Some(a - n);
            scn.lamports[2] = Some(b + n);
        }
        "ok-callee-grow" => scn.script.push(Op::Resize(1, 16 + rng.below(10_000))),
        "ok-callee-shrink" => scn.script.push(Op::Resize(1, rng.below(8))),
        "ok-caller-grow" => {
            scn.len[1] = Some(scn.tx[1].1.data.len() as u64 + 1 + rng.below(10_000))
        }
        "ok-caller-shrink" => scn.len[1] = Some(rng.below(8)),
        "ok-callee-owner" => scn.script.push(Op::Assign(1, super::key(rng))),
        "ok-caller-owner" => {
            scn.tx[1].1.data = vec![0; 4];
            scn.owner[1] = Some(super::key(rng));
        }
        "ok-executable" => scn.metas.push((scn.program, false, false)),
        "ok-dup-metas" => {
            let m = scn.metas[0];
            scn.metas.push((m.0, false, false));
            scn.metas.insert(1, (scn.metas[1].0, false, false));
        }
        "ok-return-data" => scn.script.push(Op::Return(rb(rng, 1, 64))),
        "ok-nested" => {
            scn.tx.push((super::key(rng), Acct::default()));
            scn.stack = vec![2 + scn.tx.len() as u16 - 1];
        }
        "too-many-metas" => {
            let m = scn.metas[2];
            scn.metas = vec![m; 256];
        }
        "data-too-long" => scn.data = rng.bytes(10_241),
        "too-many-infos" => scn.infos = vec![3; 256],
        "too-many-signers" => scn.signers = vec![vec![b"x".to_vec()]; 17],
        "too-many-seeds" => scn.signers = vec![vec![b"s".to_vec(); 17]],
        "seed-too-long" => scn.signers = vec![vec![rng.bytes(33)]],
        "unknown-account" => scn.metas[2].0 = super::key(rng),
        "account-not-in-caller" => {
            let k = super::key(rng);
            scn.tx.push((k, Acct::default()));
            scn.metas[2].0 = k;
        }
        "missing-info" => scn.infos = vec![1, 3],
        "writable-escalation" => scn.metas[2].2 = true,
        "signer-escalation" => scn.metas[1].1 = true,
        "unknown-program" => scn.program = super::key(rng),
        "program-not-in-caller" => {
            let k = super::key(rng);
            scn.tx.push((k, Acct::default()));
            scn.program = k;
        }
        "unsupported-program" => {
            scn.program = rng.pick(&[
                native_loader(),
                solana_sdk_ids::bpf_loader::id().to_bytes(),
                solana_sdk_ids::bpf_loader_deprecated::id().to_bytes(),
                solana_sdk_ids::bpf_loader_upgradeable::id().to_bytes(),
            ]);
            if scn.program == solana_sdk_ids::bpf_loader_upgradeable::id().to_bytes() {
                scn.data = vec![rng.pick(&[0u8, 1, 2, 6, 8])];
            }
        }
        "loader-instruction-allowed" => {
            scn.program = solana_sdk_ids::bpf_loader_upgradeable::id().to_bytes();
            scn.data = vec![rng.pick(&[3u8, 4, 5, 7])];
        }
        "readonly-lamport-change" => scn.lamports[3] = Some(8 + rng.below(100)),
        "external-lamport-spend" => scn.lamports[2] = Some(scn.tx[2].1.lamports - 1),
        "resize-readonly" => scn.len[3] = Some(1 + rng.below(3)),
        "resize-external" => scn.len[2] = Some(1 + rng.below(4)),
        "owner-not-owned" => scn.owner[2] = Some(super::key(rng)),
        "owner-nonzero-data" => {
            scn.tx[1].1.data[0] = 1;
            scn.owner[1] = Some(super::key(rng));
        }
        "reentrancy" => scn.stack = vec![2],
        "unbalanced" => scn.lamports[1] = Some(scn.tx[1].1.lamports + 1 + rng.below(9)),
        "call-depth" => {
            let n = scn.tx.len() as u16;
            for _ in 0..8 {
                scn.tx.push((super::key(rng), Acct::default()));
            }
            scn.stack = (0..8).map(|k| 2 + n + k).collect();
        }
        "trace-full" => scn.before = 63,
        "callee-fails" => scn.script.push(Op::Fail(rng.below(100) as u32)),
        "callee-no-cu" => scn.script = vec![Op::Log("no cu".into())],
        "callee-unbalanced" => scn
            .script
            .push(Op::SetLamports(0, scn.tx[1].1.lamports + 1000)),
        "realloc-limit" => scn.script.push(Op::Resize(
            1,
            scn.tx[2].1.data.len() as u64 + 10_241 + rng.below(100),
        )),
        "serialized-len-read-only" => {
            scn.ro_len = true;
            scn.script.push(Op::Resize(1, 4));
        }
        "region-collision" => {
            scn.collide = Some(2);
            scn.script.push(Op::Resize(
                1,
                scn.tx[2].1.data.len() as u64 + 65 + rng.below(100),
            ));
        }
        "ok-two-calls" => {}
        "over-budget-ix" => scn.data = rb(rng, 250, 2000),
        "over-budget-account" | "exact-budget" => {
            scn.len[1] = Some(scn.tx[1].1.data.len() as u64 + 250 + rng.below(5000))
        }
        "over-budget-executable" => {
            scn.tx[0].1.data = rb(rng, 250, 1000);
            scn.metas.push((scn.program, false, false));
        }
        "over-budget-callee" => scn.script.insert(0, Op::Consume(1 + rng.below(500))),
        "over-budget-infos" => scn.infos = vec![1, 2, 3, 3, 3],
        _ => {}
    }
    if extra {
        perturb(s.rng, &mut scn);
    }
    let two = class == "ok-two-calls" || (extra && s.rng.chance(1, 4));
    let mut b = build(s, &scn);
    let rng = &mut *s.rng;
    // memory corruptions after the layout
    let size = abi.info_size();
    let info1 = b.infos + size; // B's account info
    match class {
        "slice-too-long" => {
            // the metas' length (both layouts keep it at +16)
            s.put(b.ix + 16, &(u64::MAX / 2).to_le_bytes());
        }
        "ix-oob" => b.args[0] = rng.pick(&[UNMAPPED, 0, MM_STACK_START + STACK_LEN - 8]),
        "ix-unaligned" => {
            let n = if abi == Abi::Rust { 80 } else { 40 };
            let bytes = s.mem().bytes(b.ix, n).unwrap();
            let a = MM_HEAP_START + 4;
            s.put(a, &bytes);
            b.args[0] = a;
        }
        "metas-oob" => s.put(
            b.ix + if abi == Abi::Rust { 0 } else { 8 },
            &UNMAPPED.to_le_bytes(),
        ),
        "data-oob" => s.put(b.ix + 24, &UNMAPPED.to_le_bytes()),
        "pid-oob" => s.put(b.ix, &UNMAPPED.to_le_bytes()),
        "meta-key-oob" => s.put(b.metas + 16, &UNMAPPED.to_le_bytes()),
        "bad-bool" => {
            let off = if abi == Abi::Rust {
                34 + 32 + rng.below(2)
            } else {
                16 + 8 + rng.below(2)
            };
            let v = 2 + rng.below(250) as u8;
            s.put(b.metas + off, &[v]);
        }
        "signers-oob" => {
            b.args[3] = UNMAPPED;
            b.args[4] = 1;
        }
        "seeds-oob" | "seed-oob" => {
            let seeds = vec![b"a".to_vec()];
            let mut scn2 = scn.clone();
            scn2.signers = vec![seeds];
            b = build(s, &scn2);
            if class == "seeds-oob" {
                s.put(b.signers, &UNMAPPED.to_le_bytes());
            } else {
                s.put(b.seeds[0], &UNMAPPED.to_le_bytes());
            }
        }
        "infos-oob" => b.args[1] = UNMAPPED,
        "infos-in-input" => {
            let bytes = s.mem().bytes(b.infos, size * 3).unwrap();
            let a = HDR + 4 * SLOT;
            s.regions.push(RegionSpec {
                vaddr: a,
                len: size * 3,
                writable: true,
                data: bytes,
            });
            b.args[1] = a;
        }
        "info-key-oob" => s.put(info1, &UNMAPPED.to_le_bytes()),
        "key-ptr" => {
            // B's key, at another address
            let k = scn.tx[2].0;
            let a = MM_HEAP_START + 128;
            s.put(a, &k);
            s.put(info1, &a.to_le_bytes());
        }
        "owner-ptr" => s.put(
            info1 + if abi == Abi::Rust { 24 } else { 32 },
            &(b.hdr[2] + 33).to_le_bytes(),
        ),
        "lamports-ptr" => {
            let a = match abi {
                Abi::Rust => b.rcs[1].0 + 24,
                Abi::C => info1 + 8,
            };
            s.put(a, &(b.hdr[2] + 56).to_le_bytes())
        }
        "data-ptr" => {
            let a = match abi {
                Abi::Rust => b.rcs[1].1 + 24,
                Abi::C => info1 + 24,
            };
            s.put(a, &(b.hdr[2] + HDR_LEN + 8).to_le_bytes())
        }
        "lamports-unmapped" | "lamports-unaligned" | "owner-read-only" => {
            let v = match class {
                "lamports-unmapped" => UNMAPPED,
                "lamports-unaligned" => b.hdr[2] + 65,
                _ => RO,
            };
            let m = &mut s.env.cpi.meta[2];
            if class == "owner-read-only" {
                m.owner = v;
                let a = info1 + if abi == Abi::Rust { 24 } else { 32 };
                s.put(a, &v.to_le_bytes());
            } else {
                m.lamports = v;
                let a = match abi {
                    Abi::Rust => b.rcs[1].0 + 24,
                    Abi::C => info1 + 8,
                };
                s.put(a, &v.to_le_bytes());
            }
        }
        "len-read-only" => {
            // in the rodata (read-only, below the input region)
            let at = s.rodata.len().next_multiple_of(16) as u64;
            match abi {
                Abi::Rust => {
                    let bytes = s.mem().bytes(b.rcs[1].1, 40).unwrap();
                    s.rodata.resize(at as usize, 0);
                    s.rodata.extend(bytes);
                    s.put(info1 + 16, &at.to_le_bytes());
                }
                Abi::C => {
                    let bytes = s.mem().bytes(b.infos, size * 3).unwrap();
                    s.rodata.resize(at as usize, 0);
                    s.rodata.extend(bytes);
                    b.args[1] = at;
                }
            }
        }
        "realloc-entry" => {
            let v = scn.tx[2].1.data.len() as u64 + 10_241 + rng.below(1000);
            let a = match abi {
                Abi::Rust => b.rcs[1].1 + 32,
                Abi::C => info1 + 16,
            };
            s.put(a, &v.to_le_bytes());
        }
        "missing-metadata" => s.env.cpi.meta.truncate(2),
        "lamports-rc-oob" => s.put(info1 + 8, &UNMAPPED.to_le_bytes()),
        "data-rc-oob" => s.put(info1 + 16, &UNMAPPED.to_le_bytes()),
        "lamports-rc-in-input" => s.put(info1 + 8, &(b.hdr[2] + 8).to_le_bytes()),
        "data-rc-in-input" => s.put(info1 + 16, &(b.hdr[2] + 8).to_le_bytes()),
        _ => {}
    }
    // the program
    if two {
        for (k, v) in b.args.iter().enumerate() {
            s.asm.lddw(1 + k as u8, *v);
        }
        s.asm.syscall(h);
        if !extra {
            s.spent += charges_of(s, h, b.args)?;
        }
    }
    let ch = s.charges(h, b.args);
    s.call(h, b.args, class, ch)
}

/// The total charges of a call on the initial memory (for a call before the
/// measured one).
fn charges_of(s: &SweepCtx, h: u32, args: [u64; 5]) -> Result<u64, String> {
    Ok(s.charges(h, args)
        .ok_or("no charges")?
        .iter()
        .map(|c| c.1)
        .sum())
}

/// Deep randomized CPI case `k` (the regression corpus
/// `tests/regressions/cpi`, `write_deep_regressions`): the scenario of a
/// random class, perturbed, sometimes with a short budget.
pub fn deep_case(
    seed: u64,
    k: u64,
    loaders: &crate::vm::Loaders,
) -> Result<crate::difftest::Case, String> {
    let mut rng = Rng::new(seed ^ k.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0xc91);
    let h = rng.pick(&[INVOKE_C, INVOKE_RUST]);
    let cs: Vec<&str> = classes(h)
        .into_iter()
        .filter(|c| *c != "exact-budget" && !c.starts_with("over-budget"))
        .collect();
    let oks: Vec<&str> = cs.iter().copied().filter(|c| c.starts_with("ok")).collect();
    let class = if rng.chance(1, 2) {
        oks[rng.below(oks.len() as u64) as usize]
    } else {
        cs[rng.below(cs.len() as u64) as usize]
    };
    let rodata = rng.bytes(16);
    let mut ctx = SweepCtx {
        rng: &mut rng,
        asm: Asm::default(),
        rodata,
        regions: Vec::new(),
        env: Env::default(),
        cu: None,
        spent: 0,
        loaders,
    };
    scenario(&mut ctx, h, class, true)?;
    let SweepCtx {
        asm,
        rodata,
        regions,
        env,
        ..
    } = ctx;
    let text = asm.assemble(&mut rng);
    let cu = if rng.chance(1, 4) {
        rng.below(3000)
    } else {
        200_000
    };
    let mut regs = [0u64; 11];
    regs[10] = crate::generate::STACK_TOP_FRAME;
    Ok(crate::difftest::Case {
        name: format!("cpi-s{seed}-{k}"),
        note: format!("deep {} {class}", super::name(h).unwrap_or("?")),
        text,
        rodata,
        entry: 0,
        cu,
        regs,
        regions,
        full_mem: true,
        env,
    })
}

/// A random call: a plausible instruction (C or Rust layout) in the case's
/// memory, or arbitrary pointers.
fn random(rng: &mut Rng, a: &mut Asm, lay: &Layout) {
    let h = rng.pick(&[INVOKE_C, INVOKE_RUST]);
    let args = [
        ptr(rng, lay, 8),
        ptr(rng, lay, 8),
        {
            let n = rng.below(300);
            rng.pick(&[0, 1, 2, n])
        },
        ptr(rng, lay, 8),
        {
            let n = rng.below(20);
            rng.pick(&[0, 0, 1, n])
        },
    ];
    for (k, v) in args.iter().enumerate() {
        a.lddw(1 + k as u8, *v);
    }
    a.syscall(h);
}

#[cfg(test)]
mod tests {
    use std::{cell::RefCell, rc::Rc};

    use crate::{coverage, difftest, vm};

    /// `CPI_DEBUG=<sweep index> cargo test --release -- --ignored debug_sweep_case
    /// --nocapture`: run one sweep case and print both outcomes.
    #[test]
    #[ignore]
    fn debug_sweep_case() {
        let k: u64 = std::env::var("CPI_DEBUG").unwrap().parse().unwrap();
        let loaders = vm::loaders();
        let case = coverage::sweep(1, k, &loaders).unwrap();
        println!("{}", case.note);
        let prog = difftest::case_prog(&case, &loaders).unwrap();
        let mut model = difftest::Model::spawn(&crate::default_sbpf_run()).unwrap();
        let r = difftest::reference(&prog, &case);
        println!("vm: {} {:?} cu={}", r.status, r.run.result, r.run.remaining);
        for l in &r.run.logs {
            println!("  log {}", String::from_utf8_lossy(l));
        }
        println!("last: {:?}", super::LAST.with(|l| l.borrow().clone()));
        let m = model.run(&prog, &case, &[], false).unwrap();
        let mut m2 = m.clone();
        m2["mem"] = serde_json::Value::Null;
        println!("model: {m2}");
        println!("diffs: {:?}", difftest::compare(&prog, &case, &r, &m));
    }

    /// `CPI_REGRESSIONS=<n> cargo test --release -- --ignored
    /// write_deep_regressions`: (re)write the deep CPI regression corpus.
    #[test]
    #[ignore]
    fn write_deep_regressions() {
        let n: u64 = std::env::var("CPI_REGRESSIONS").unwrap().parse().unwrap();
        let loaders = vm::loaders();
        let dir = crate::regressions_dir().join("cpi");
        std::fs::create_dir_all(&dir).unwrap();
        for k in 0..n {
            let c = super::deep_case(1, k, &loaders).unwrap();
            std::fs::write(
                dir.join(format!("{}.json", c.name)),
                serde_json::to_string(&c).unwrap() + "\n",
            )
            .unwrap();
        }
    }

    #[test]
    fn every_deep_case_builds() {
        let loaders = vm::loaders();
        for k in 0..50 {
            super::deep_case(7, k, &loaders).unwrap();
        }
    }

    #[test]
    fn host_layouts_match_the_model() {
        // `Sbpf.Cpi.rcValueOff`: the value of an `Rc<RefCell<T>>`
        let mut x = 5u64;
        let rc: Rc<RefCell<&mut u64>> = Rc::new(RefCell::new(&mut x));
        let base: usize = unsafe { std::mem::transmute_copy(&rc) };
        assert_eq!(rc.as_ptr() as usize - base, 24);
        let mut d = [0u8; 4];
        let rd: Rc<RefCell<&mut [u8]>> = Rc::new(RefCell::new(&mut d[..]));
        let base: usize = unsafe { std::mem::transmute_copy(&rd) };
        assert_eq!(rd.as_ptr() as usize - base, 24);
    }
}
