import Sbpf.Syscalls.Basic

/-!
# The logging syscalls (group A)

TODO: not modelled yet. Each syscall below is `SyscallImpl.unmodelled`, which fails with
`SysErr.unmodelled` (`Fault.unmodelled`); replace it with the model (see
`Sbpf/Syscalls/Basic.lean` for the monad and the helpers, `Sbpf/Syscalls/Mem.lean` for
examples).
-/

namespace Sbpf.Log

/-- `sol_log_`: not modelled yet. -/
def log : SyscallImpl := .unmodelled

/-- `sol_log_64_`: not modelled yet. -/
def log64 : SyscallImpl := .unmodelled

/-- `sol_log_pubkey`: not modelled yet. -/
def logPubkey : SyscallImpl := .unmodelled

/-- `sol_log_compute_units_`: not modelled yet. -/
def logComputeUnits : SyscallImpl := .unmodelled

/-- `sol_log_data`: not modelled yet. -/
def logData : SyscallImpl := .unmodelled

end Sbpf.Log
