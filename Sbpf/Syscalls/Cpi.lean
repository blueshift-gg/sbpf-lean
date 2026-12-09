import Sbpf.Syscalls.Basic

/-!
# Cross-program invocation (group D)

TODO: not modelled yet. Each syscall below is `SyscallImpl.unmodelled`, which fails with
`SysErr.unmodelled` (`Fault.unmodelled`); replace it with the model (see
`Sbpf/Syscalls/Basic.lean` for the monad and the helpers, `Sbpf/Syscalls/Mem.lean` for
examples).
-/

namespace Sbpf.Cpi

/-- `sol_invoke_signed_c`: not modelled yet. -/
def invokeSignedC : SyscallImpl := .unmodelled

/-- `sol_invoke_signed_rust`: not modelled yet. -/
def invokeSignedRust : SyscallImpl := .unmodelled

end Sbpf.Cpi
