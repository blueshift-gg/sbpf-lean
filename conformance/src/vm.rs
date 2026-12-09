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
//! - The syscalls run their real bodies against a real `InvokeContext` (the
//!   runtime's `dev-context-only-utils` mock, with a `bpf_loader_upgradeable`
//!   program account so that `get_check_aligned()` is true as under Mollusk).
//!   Their CU costs come from the real `SVMTransactionExecutionCost`.
//! - The memory mapping is built here the way `set_memory_context` and
//!   `configure_program_regions` build it (rt/vm.rs:71-180): the ELF's rodata
//!   region first, then the case's regions, with the transaction context's
//!   access-violation handler. Host buffers are `AlignedMemory<16>` like the
//!   runtime's stack, heap and input buffers.
//! - After the run, `deplete_cu_meter_on_vm_failure` is applied as rt/vm.rs:364-384
//!   does: any error other than `SyscallError` consumes the remaining CUs.
//!
//! For the register trace, the same program is loaded a second time under a
//! loader whose `Config` differs only in `enable_register_tracing = true`
//! (same syscall registry), and run in the interpreter. Tracing only records
//! `reg` before each step (sbpf/interpreter.rs:197-199); `difftest` checks
//! that the traced run's outcome equals the untraced one.

use std::sync::Arc;

use solana_account::AccountSharedData;
use solana_program_runtime::{
    execution_budget::SVMTransactionExecutionBudget, invoke_context::InvokeContext,
    serialization::serialize_parameters, with_mock_invoke_context_with_feature_set,
};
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
    /// The meter as the runtime reports it (after depletion on failure).
    pub remaining: u64,
    /// The meter before depletion.
    pub remaining_raw: u64,
    pub return_data: Vec<u8>,
    /// Final contents of the case's regions, in order.
    pub mem: Vec<Vec<u8>>,
    pub trace: Vec<[u64; 12]>,
}

/// The `InvokeContext` setup shared by `run` and `serialize_input`: a
/// transaction with the loader and the program account, and one top-level
/// instruction (program index 1, no accounts, `data`) pushed.
macro_rules! with_context {
    ($invoke_context:ident, $data:expr) => {
        let feature_set = SVMFeatureSet::all_enabled();
        let feature_set = &feature_set;
        let loader_key = bpf_loader_upgradeable::id();
        let program_key = Pubkey::new_from_array(PROGRAM_ID);
        let accounts: Vec<(Pubkey, AccountSharedData)> = vec![
            (
                loader_key,
                AccountSharedData::new(0, 0, &native_loader::id()),
            ),
            (program_key, AccountSharedData::new(0, 0, &loader_key)),
        ];
        with_mock_invoke_context_with_feature_set!(
            $invoke_context,
            transaction_context,
            feature_set,
            accounts
        );
        $invoke_context
            .transaction_context
            .configure_top_level_instruction_for_tests(1, vec![], $data)
            .unwrap();
        $invoke_context.push().unwrap();
    };
}

/// The input region the runtime serializes for a 0-account instruction with
/// `data` (`serialize_parameters`, rt/serialization.rs, with Mollusk's
/// features), and the instruction-data address it passes in `r2`.
pub fn serialize_input(data: &[u8]) -> (Vec<RegionSpec>, u64) {
    with_context!(invoke_context, data.to_vec());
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
    (specs, offset as u64)
}

/// Run `exe` from its entry with `regs` and a meter of `cu`.
pub fn run(exe: &Exe, regions: &[RegionSpec], regs: &[u64; 11], cu: u64, mode: Mode) -> VmRun {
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
    let remaining;
    let remaining_raw;
    let trace;
    {
        with_context!(invoke_context, vec![]);
        let mut mrs = vec![exe.get_ro_region()];
        for (r, b) in regions.iter().zip(bufs.iter_mut()) {
            let s: &mut [u8] = b.as_slice_mut();
            mrs.push(if r.writable {
                MemoryRegion::new(s as *mut [u8], r.vaddr)
            } else {
                MemoryRegion::new(s as *const [u8], r.vaddr)
            });
        }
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
        invoke_context
            .memory_contexts
            .mock_set_mapping_abi_v1(mapping);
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
        // deplete_cu_meter_on_vm_failure (rt/vm.rs:364-384)
        if matches!(&result, Err(e) if !matches!(e, EbpfError::SyscallError(_))) {
            let left = invoke_context.get_remaining();
            invoke_context.consume(left);
        }
        remaining = invoke_context.get_remaining();
        return_data = invoke_context
            .transaction_context
            .get_return_data()
            .1
            .to_vec();
    }
    VmRun {
        result,
        remaining,
        remaining_raw,
        return_data,
        mem: bufs.iter().map(|b| b.as_slice().to_vec()).collect(),
        trace,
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
