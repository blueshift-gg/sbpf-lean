//! The reference: `solana-sbpf` 0.23.0 with the real `solana-syscalls` 4.3.0
//! syscalls and `solana-program-runtime` 4.3.0 invoke context, configured as
//! Mollusk 0.16.0 configures them (semantics note §1.3).
//!
//! What is real and what is reproduced here:
//!
//! - The loader (`BuiltinProgram`, its `Config` and its syscall registry) is
//!   `solana_syscalls::create_program_runtime_environment` with
//!   `SVMFeatureSet::all_enabled()`, `reject_deployment_of_broken_elfs =
//!   false` and `debugging_features = false`, exactly Mollusk's call
//!   (mollusk-svm-0.16.0/src/lib.rs:860-865). The ELF goes through
//!   `Executable::load` and `RequisiteVerifier`, and on x86_64 through
//!   `jit_compile`, like `ProgramCacheEntry::load`
//!   (solana-program-runtime-4.3.0/src/program_cache_entry.rs:207-232).
//! - The syscalls run their real bodies against a real `InvokeContext`,
//!   built as the runtime's `dev-context-only-utils` mock builds it, with a
//!   `bpf_loader_upgradeable` program account so that `get_check_aligned()`
//!   is true as under Mollusk, and with the case's environment
//!   (`crate::env`: sysvar cache, epoch stakes, log collector limit,
//!   allocator, instruction trace). Their CU costs come from the real
//!   `SVMTransactionExecutionCost`. `model_env` tells the model what the
//!   runtime made of the environment.
//! - The memory mapping is built here the way `set_memory_context` and
//!   `configure_program_regions` build it (rt/vm.rs:71-180): the ELF's rodata
//!   region first, then the case's regions, with the transaction context's
//!   access-violation handler, and a `BpfAllocator` of the heap size. Host
//!   buffers are `AlignedMemory<16>` like the runtime's stack, heap and
//!   input buffers.
//! - After the run, `deplete_cu_meter_on_vm_failure` is applied as rt/vm.rs:364-384
//!   does: any error other than `SyscallError` consumes the remaining CUs.
//!
//! For the register trace, the same program is loaded a second time under a
//! loader whose `Config` differs only in `enable_register_tracing = true`
//! (same syscall registry), and run in the interpreter. Tracing only records
//! `reg` before each step (sbpf/interpreter.rs:197-199); `difftest` checks
//! that the traced run's outcome equals the untraced one.

use std::sync::Arc;

use serde_json::{json, Value};
use solana_account::AccountSharedData;
use solana_program_runtime::{
    __private::{Hash, Rent, TransactionContext},
    execution_budget::{SVMTransactionExecutionBudget, SVMTransactionExecutionCost},
    invoke_context::{BpfAllocator, EnvironmentConfig, InvokeContext},
    loaded_programs::{ProgramCacheForTxBatch, ProgramRuntimeEnvironments},
    memory_context::MemoryContext,
    serialization::serialize_parameters,
    sysvar_cache::SysvarCache,
};
use solana_svm_callback::InvokeContextCallback;
use solana_svm_log_collector::LogCollector;
use solana_transaction_context::instruction_accounts::InstructionAccount;

use crate::env::{Env, Ix, Tx};
use solana_pubkey::Pubkey;
use solana_sbpf::{
    aligned_memory::AlignedMemory,
    ebpf,
    elf::Executable,
    error::{EbpfError, ProgramResult},
    memory_region::{MemoryMapping, MemoryRegion},
    program::{BuiltinProgram, SBPFVersion},
    verifier::RequisiteVerifier,
    vm::{CallFrame, ContextObject, EbpfVm, ExecutionMode},
};
use solana_sdk_ids::{bpf_loader_upgradeable, native_loader};
use solana_svm_feature_set::SVMFeatureSet;

pub type Ctx = InvokeContext<'static, 'static>;
pub type Exe = Executable<Ctx>;

/// The program id used for every run (as in the solana-compiler-builtins harness).
pub const PROGRAM_ID: [u8; 32] = [2; 32];

pub struct Loaders {
    pub exact: Arc<BuiltinProgram<Ctx>>,
    pub traced: Arc<BuiltinProgram<Ctx>>,
}

/// The Mollusk loader, and a copy with register tracing on.
pub fn loaders() -> Loaders {
    let feature_set = SVMFeatureSet::all_enabled();
    // Mollusk: `ComputeBudget::new_with_defaults(true).to_budget()`.
    let budget = SVMTransactionExecutionBudget::new_with_defaults(true);
    let exact =
        solana_syscalls::create_program_runtime_environment(&feature_set, &budget, false, false)
            .expect("runtime environment");
    let exact: Arc<BuiltinProgram<Ctx>> = (*exact).clone();
    let mut config = exact.get_config().clone();
    config.enable_register_tracing = true;
    let mut traced = BuiltinProgram::new_loader(config);
    for (_key, (name, entry)) in exact.get_function_registry().iter() {
        traced
            .register_function(std::str::from_utf8(name).unwrap(), entry)
            .expect("register syscall");
    }
    Loaders {
        exact,
        traced: Arc::new(traced),
    }
}

/// Is `hash` a syscall the real loader knows?
pub fn is_registered(loaders: &Loaders, hash: u32) -> bool {
    loaders
        .exact
        .get_function_registry()
        .lookup_by_key(hash)
        .is_some()
}

/// Load and verify an ELF as the program cache does; JIT-compile on x86_64
/// when `jit` is set.
pub fn load(elf: &[u8], loader: &Arc<BuiltinProgram<Ctx>>, jit: bool) -> Result<Exe, String> {
    let exe = Executable::load(elf, loader.clone()).map_err(|e| format!("load: {e:?}"))?;
    exe.verify::<RequisiteVerifier>()
        .map_err(|e| format!("verify: {e:?}"))?;
    #[cfg(target_arch = "x86_64")]
    if jit {
        exe.jit_compile().map_err(|e| format!("jit: {e:?}"))?;
    }
    let _ = jit;
    Ok(exe)
}

/// One memory region of a case (the ELF's rodata region is added by the VM).
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct RegionSpec {
    pub vaddr: u64,
    pub len: u64,
    pub writable: bool,
    /// Initial contents of the first `data.len()` bytes; the rest is zero.
    #[serde(with = "crate::difftest::hexser")]
    pub data: Vec<u8>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    Interpreted,
    #[cfg_attr(not(target_arch = "x86_64"), allow(dead_code))]
    Jit,
}

pub struct VmRun {
    pub result: Result<u64, EbpfError>,
    /// The log collector's messages.
    pub logs: Vec<Vec<u8>>,
    /// The program-id half of the return data.
    pub return_program: [u8; 32],
    /// The meter as the runtime reports it (after depletion on failure).
    pub remaining: u64,
    /// The meter before depletion.
    pub remaining_raw: u64,
    pub return_data: Vec<u8>,
    /// Final contents of the case's regions, in order.
    pub mem: Vec<Vec<u8>>,
    pub trace: Vec<[u64; 12]>,
    /// The final account data regions of a CPI case (`crate::syscalls::cpi`).
    pub cpi: crate::syscalls::cpi::Observed,
}

/// Stakes for `sol_get_epoch_stake` (`InvokeContextCallback`).
struct Stakes {
    total: u64,
    votes: Vec<([u8; 32], u64)>,
}

impl InvokeContextCallback for Stakes {
    fn get_epoch_stake(&self) -> u64 {
        self.total
    }
    fn get_epoch_stake_for_vote_account(&self, a: &Pubkey) -> u64 {
        self.votes
            .iter()
            .find(|(k, _)| k == &a.to_bytes())
            .map_or(0, |(_, v)| *v)
    }
}

fn sysvar_id(name: &str) -> Pubkey {
    use solana_sdk_ids::sysvar;
    match name {
        "clock" => sysvar::clock::ID,
        "epoch_schedule" => sysvar::epoch_schedule::ID,
        "epoch_rewards" => sysvar::epoch_rewards::ID,
        "rent" => sysvar::rent::ID,
        "slot_hashes" => sysvar::slot_hashes::ID,
        "stake_history" => sysvar::stake_history::ID,
        _ => sysvar::last_restart_slot::ID,
    }
}

/// The sysvar cache of `env`, filled as the bank fills it
/// (`fill_missing_entries`, which keeps only data that deserializes).
fn sysvar_cache(env: &Env) -> SysvarCache {
    let mut cache = SysvarCache::default();
    cache.fill_missing_entries(|key, set| {
        for (name, data) in &env.sysvars {
            if sysvar_id(name) == *key {
                set(&data.0);
            }
        }
    });
    cache
}

fn instruction_accounts(ix: &Ix) -> Vec<InstructionAccount> {
    ix.accounts
        .iter()
        .map(|&(i, s, w)| InstructionAccount::new(i, s, w))
        .collect()
}

/// Execute a CPI (configure, push, its own CPIs, pop).
fn run_cpi(ic: &mut Ctx2, ix: &Ix) -> Result<(), String> {
    ic.transaction_context
        .configure_next_cpi_for_tests(ix.program, instruction_accounts(ix), ix.data.clone())
        .map_err(|e| format!("configure cpi: {e:?}"))?;
    ic.push().map_err(|e| format!("push cpi: {e:?}"))?;
    for c in &ix.cpis {
        run_cpi(ic, c)?;
    }
    ic.pop().map_err(|e| format!("pop cpi: {e:?}"))
}

/// The `InvokeContext` of a run (any lifetimes).
pub type Ctx2<'a, 'b> = InvokeContext<'a, 'b>;

/// Configure top-level instruction `i` (`configure_instruction_at_index`,
/// with the deduplication map `configure_top_level_instruction_for_tests`
/// builds).
fn configure_top(ic: &mut Ctx2, i: usize, ix: &Ix) -> Result<(), String> {
    let n = ic.transaction_context.get_number_of_accounts() as usize;
    let mut dedup = vec![u16::MAX; n];
    for (k, (a, _, _)) in ix.accounts.iter().enumerate() {
        if dedup[*a as usize] == u16::MAX {
            dedup[*a as usize] = k as u16;
        }
    }
    ic.transaction_context
        .configure_instruction_at_index(
            i,
            ix.program,
            instruction_accounts(ix),
            dedup,
            std::borrow::Cow::Owned(ix.data.clone()),
            None,
        )
        .map_err(|e| format!("configure {i}: {e:?}"))
}

/// Build the instruction trace of `tx` and push the current instruction.
/// As the transaction processor does, every top-level instruction is
/// configured first (solana-svm-4.3.0/src/transaction_processor.rs:1596-1607
/// mirrors it), then they run in order; CPIs are configured as they happen.
fn setup_tx(ic: &mut Ctx2, tx: &Tx) -> Result<(), String> {
    let current = Ix {
        program: 1,
        ..tx.current.clone()
    };
    let mut tops: Vec<&Ix> = tx.before.iter().collect();
    tops.push(tx.stack.first().map_or(&current, |l| &l.ix));
    let later = Ix {
        program: 0,
        ..Ix::default()
    };
    for _ in 0..tx.after {
        tops.push(&later);
    }
    for (i, ix) in tops.iter().enumerate() {
        configure_top(ic, i, ix)?;
    }
    for ix in &tx.before {
        ic.push().map_err(|e| format!("push: {e:?}"))?;
        for c in &ix.cpis {
            run_cpi(ic, c)?;
        }
        ic.pop().map_err(|e| format!("pop: {e:?}"))?;
    }
    ic.push().map_err(|e| format!("push: {e:?}"))?;
    if tx.stack.is_empty() {
        return Ok(());
    }
    for (k, level) in tx.stack.iter().enumerate() {
        if k > 0 {
            ic.transaction_context
                .configure_next_cpi_for_tests(
                    level.ix.program,
                    instruction_accounts(&level.ix),
                    level.ix.data.clone(),
                )
                .map_err(|e| format!("configure level: {e:?}"))?;
            ic.push().map_err(|e| format!("push level: {e:?}"))?;
        }
        for d in &level.done {
            run_cpi(ic, d)?;
        }
    }
    ic.transaction_context
        .configure_next_cpi_for_tests(1, instruction_accounts(&current), current.data.clone())
        .map_err(|e| format!("configure current: {e:?}"))?;
    ic.push().map_err(|e| format!("push current: {e:?}"))
}

/// The `InvokeContext` of a case: `with_mock_invoke_context_with_feature_set!`
/// (rt/invoke_context.rs:853-913) with the environment `$env` (see
/// `crate::env`): a transaction with the loader, the program and the extra
/// accounts, the trace of `$env.tx` built and the current instruction pushed
/// (with instruction data `$data` when the transaction has no current data).
macro_rules! with_env {
    ($invoke_context:ident, $log_collector:ident, $sysvar_cache:ident, $env:expr, $data:expr) => {
        let env: &Env = $env;
        let feature_set = SVMFeatureSet::all_enabled();
        let compute_budget = SVMTransactionExecutionBudget::new_with_defaults(
            feature_set.raise_cpi_nesting_limit_to_8,
        );
        let $sysvar_cache = sysvar_cache(env);
        let stakes = Stakes {
            total: env.epoch_stake,
            votes: env.vote_stakes.clone(),
        };
        let loader_key = bpf_loader_upgradeable::id();
        let mut accounts: Vec<(Pubkey, AccountSharedData)> = vec![
            (
                loader_key,
                AccountSharedData::new(0, 0, &native_loader::id()),
            ),
            (
                Pubkey::new_from_array(env.program_id),
                AccountSharedData::new(0, 0, &loader_key),
            ),
        ];
        for (i, k) in env.tx.accounts.iter().enumerate() {
            accounts.push((
                Pubkey::new_from_array(*k),
                crate::syscalls::cpi::account(&env.cpi, i),
            ));
        }
        let n_top = env.tx.before.len() + 1 + env.tx.after;
        let mut transaction_context = TransactionContext::new(
            accounts,
            Rent::default(),
            compute_budget.max_instruction_stack_depth,
            compute_budget.max_instruction_trace_length,
            n_top,
        );
        let program_runtime_environments = ProgramRuntimeEnvironments::mock();
        let environment_config = EnvironmentConfig::new(
            Hash::default(),
            0,
            false,
            &stakes,
            &feature_set,
            &program_runtime_environments,
            &$sysvar_cache,
        );
        let mut program_cache_for_tx_batch = ProgramCacheForTxBatch::default();
        let $log_collector = LogCollector::new_ref_with_limit(env.log_limit.map(|l| l as usize));
        let mut $invoke_context = InvokeContext::new(
            &mut transaction_context,
            &mut program_cache_for_tx_batch,
            environment_config,
            Some($log_collector.clone()),
            compute_budget,
            SVMTransactionExecutionCost::default(),
        );
        let mut tx = env.tx.clone();
        if tx.current.data.is_empty() {
            tx.current.data = $data;
        }
        setup_tx(&mut $invoke_context, &tx).expect("transaction setup");
        crate::syscalls::hash::configure(&mut $invoke_context, &env.hash).expect("hash env");
        crate::syscalls::curve::configure(&mut $invoke_context, &env.curve).expect("curve env");
        crate::syscalls::cpi::configure(&mut $invoke_context, &env.cpi).expect("cpi env");
    };
}

/// The input region the runtime serializes for a 0-account instruction with
/// `data` (`serialize_parameters`, rt/serialization.rs, with Mollusk's
/// features), and the instruction-data address it passes in `r2`.
pub fn serialize_input(data: &[u8]) -> (Vec<RegionSpec>, u64) {
    with_env!(
        invoke_context,
        log_collector,
        _cache,
        &Env::default(),
        data.to_vec()
    );
    let fs = SVMFeatureSet::all_enabled();
    let ic = invoke_context
        .transaction_context
        .get_current_instruction_context()
        .unwrap();
    let (mem, regions, _meta, offset) = serialize_parameters(
        &ic,
        fs.virtual_address_space_adjustments,
        fs.account_data_direct_mapping,
        fs.direct_account_pointers_in_program_input,
    )
    .unwrap();
    let specs = regions
        .iter()
        .map(|r| {
            let range = r.vm_addr_range();
            let host = r.host_buffer();
            let bytes = unsafe { &*host.ptr() }.to_vec();
            RegionSpec {
                vaddr: range.start,
                len: range.end - range.start,
                writable: host.is_mutable(),
                data: bytes,
            }
        })
        .collect();
    drop(mem);
    drop(log_collector);
    (specs, offset as u64)
}

/// Run `f` on the `InvokeContext` of `env` (`with_env!`).
pub fn with_ctx<R>(env: &Env, f: impl FnOnce(&mut Ctx2) -> R) -> R {
    with_env!(invoke_context, log_collector, _cache, env, vec![]);
    let r = f(&mut invoke_context);
    drop(invoke_context);
    drop(log_collector);
    r
}

/// What the model is told about `env` (`env` of `sbpf-run`'s input,
/// Sbpf/Main.lean, Sbpf/Run/Runtime.lean): what the runtime made of it.
pub fn model_env(env: &Env) -> Value {
    with_env!(invoke_context, log_collector, sysvar_cache, env, vec![]);
    let tc = &invoke_context.transaction_context;
    let hex = |b: &[u8]| crate::difftest::hexser::encode(b);
    let mut sysvars = serde_json::Map::new();
    for name in crate::env::SYSVARS {
        if let Some(b) = sysvar_cache.sysvar_id_to_buffer(&sysvar_id(name)) {
            sysvars.insert(name.to_string(), json!(hex(b)));
        }
    }
    let mut trace = Vec::new();
    for i in 0..tc.get_instruction_trace_length() {
        let c = tc.get_instruction_context_at_index_in_trace(i).unwrap();
        let accounts: Vec<Value> = (0..c.get_number_of_instruction_accounts())
            .map(|j| {
                json!([
                    hex(&c.get_key_of_instruction_account(j).unwrap().to_bytes()),
                    c.is_instruction_account_signer(j).unwrap(),
                    c.is_instruction_account_writable(j).unwrap()
                ])
            })
            .collect();
        trace.push(json!({
            "height": c.get_stack_height(),
            "caller": c.get_index_of_caller(),
            "program": hex(&c.get_program_key().unwrap().to_bytes()),
            "data": hex(c.get_instruction_data()),
            "accounts": accounts,
        }));
    }
    let current = tc.get_current_instruction_context().unwrap();
    let out = json!({
        "program_id": hex(&env.program_id),
        "stack_height": invoke_context.get_stack_height(),
        "log_limit": env.log_limit,
        "runtime": {
            "sysvars": sysvars,
            "epoch_stake": env.epoch_stake,
            "vote_stakes": env.vote_stakes.iter().map(|(k, v)| json!([hex(k), v])).collect::<Vec<_>>(),
            "trace": trace,
            "current_caller": current.get_index_of_caller(),
            "next_top_level": tc.next_top_level_instruction_index(),
            "cpis": tc.number_of_cpis_in_trace(),
        },
        "hash": crate::syscalls::hash::model_env(&env.hash),
        "curve": crate::syscalls::curve::model_env(&env.curve),
        "cpi": crate::syscalls::cpi::model_env(&invoke_context, &env.cpi),
        "input": crate::syscalls::cpi::input_env(&invoke_context, &env.cpi),
    });
    drop(log_collector);
    out
}

/// Run `exe` from its entry with `regs` and a meter of `cu`, in the default
/// environment.
pub fn run(exe: &Exe, regions: &[RegionSpec], regs: &[u64; 11], cu: u64, mode: Mode) -> VmRun {
    run_env(exe, regions, regs, cu, mode, &Env::default())
}

/// Run `exe` from its entry with `regs` and a meter of `cu` in `env`.
pub fn run_env(
    exe: &Exe,
    regions: &[RegionSpec],
    regs: &[u64; 11],
    cu: u64,
    mode: Mode,
    env: &Env,
) -> VmRun {
    // Host buffers outlive the context and the mapping that point into them.
    let mut bufs: Vec<AlignedMemory<{ ebpf::HOST_ALIGN }>> = regions
        .iter()
        .map(|r| {
            let mut m = AlignedMemory::<{ ebpf::HOST_ALIGN }>::zero_filled(r.len as usize);
            m.as_slice_mut()[..r.data.len()].copy_from_slice(&r.data);
            m
        })
        .collect();
    let result;
    let return_data;
    let return_program;
    let logs: Vec<Vec<u8>>;
    let remaining;
    let remaining_raw;
    let trace;
    let cpi;
    {
        with_env!(invoke_context, log_collector, _cache, env, vec![]);
        crate::syscalls::cpi::begin_run();
        let mut mrs = vec![exe.get_ro_region()];
        for (r, b) in regions.iter().zip(bufs.iter_mut()) {
            let s: &mut [u8] = b.as_slice_mut();
            mrs.push(if r.writable {
                MemoryRegion::new(s as *mut [u8], r.vaddr)
            } else {
                MemoryRegion::new(s as *const [u8], r.vaddr)
            });
        }
        // A CPI case's serialized input (`serialize_parameters`).
        crate::syscalls::cpi::input_regions(&mut invoke_context, &env.cpi, &mut mrs);
        let handler = invoke_context
            .transaction_context
            .access_violation_handler(true, true);
        let mapping = unsafe {
            MemoryMapping::new_with_access_violation_handler(
                mrs,
                exe.get_config(),
                SBPFVersion::V3,
                handler,
            )
        }
        .expect("memory mapping");
        // As rt/vm.rs:174-180: the allocator manages `heap_size` bytes.
        let heap_size = env.heap_size.unwrap_or_else(|| {
            regions
                .iter()
                .find(|r| r.vaddr == ebpf::MM_HEAP_START)
                .map_or(0, |r| r.len)
        });
        invoke_context
            .memory_contexts
            .set_memory_context_abi_v1(MemoryContext::new(
                BpfAllocator::new(heap_size),
                crate::syscalls::cpi::metadata(&env.cpi),
                mapping,
            ))
            .expect("memory context");
        invoke_context.compute_meter.mock_set_remaining(cu);
        // As rt/vm.rs:191-199: the executable's context lifetime is erased.
        let exe: &Executable<InvokeContext<'_, '_>> = unsafe { std::mem::transmute(exe) };
        let stack_len = regions
            .iter()
            .find(|r| r.vaddr == ebpf::MM_STACK_START)
            .map_or(0, |r| r.len as usize);
        let mut vm = EbpfVm::new(
            exe.get_loader().clone(),
            SBPFVersion::V3,
            &mut invoke_context,
            stack_len,
        );
        vm.registers[..11].copy_from_slice(regs);
        let mut call_frames = vec![CallFrame::default(); exe.get_config().max_call_depth];
        let mut m = match mode {
            Mode::Interpreted => ExecutionMode::Interpreted,
            Mode::Jit => ExecutionMode::Jit,
        };
        let (_count, r) = vm.execute_program(exe, &mut m, &mut call_frames);
        trace = std::mem::take(&mut vm.register_trace);
        drop(vm);
        result = match r {
            ProgramResult::Ok(v) => Ok(v),
            ProgramResult::Err(e) => Err(e),
        };
        remaining_raw = invoke_context.get_remaining();
        cpi = crate::syscalls::cpi::observe(&invoke_context, &env.cpi, &result);
        // deplete_cu_meter_on_vm_failure (rt/vm.rs:364-384)
        if matches!(&result, Err(e) if !matches!(e, EbpfError::SyscallError(_))) {
            let left = invoke_context.get_remaining();
            invoke_context.consume(left);
        }
        remaining = invoke_context.get_remaining();
        let (rp, rd) = invoke_context.transaction_context.get_return_data();
        return_data = rd.to_vec();
        return_program = rp.to_bytes();
        drop(invoke_context);
        logs = log_collector
            .borrow()
            .get_recorded_content()
            .iter()
            .map(|m| m.as_bytes().to_vec())
            .collect();
        crate::syscalls::cpi::note_logs(&logs);
    }
    VmRun {
        result,
        logs,
        return_program,
        remaining,
        remaining_raw,
        return_data,
        mem: bufs.iter().map(|b| b.as_slice().to_vec()).collect(),
        trace,
        cpi,
    }
}

/// The model's name for a VM error (see `Sbpf.Fault`, Sbpf/State.lean).
pub fn fault_name(e: &EbpfError) -> String {
    match e {
        EbpfError::ExceededMaxInstructions => "cuExceeded".into(),
        EbpfError::AccessViolation(..) | EbpfError::StackAccessViolation(..) => {
            "accessViolation".into()
        }
        EbpfError::CallDepthExceeded => "callDepth".into(),
        EbpfError::DivideByZero => "divideByZero".into(),
        EbpfError::UnsupportedInstruction => "invalidInsn".into(),
        EbpfError::CallOutsideTextSegment => "invalidCall".into(),
        EbpfError::SyscallError(_) => "syscall".into(),
        EbpfError::ExecutionOverrun => "executionOverrun".into(),
        other => format!("other:{other:?}"),
    }
}
