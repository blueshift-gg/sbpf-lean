import Sbpf.Syscalls.Basic

/-!
# The program-derived-address syscalls (group B)

TODO: not modelled yet. Each syscall below is `SyscallImpl.unmodelled`, which fails with
`SysErr.unmodelled` (`Fault.unmodelled`); replace it with the model (see
`Sbpf/Syscalls/Basic.lean` for the monad and the helpers, `Sbpf/Syscalls/Mem.lean` for
examples).
-/

namespace Sbpf.Pda

/-- `sol_create_program_address`: not modelled yet. -/
def createProgramAddress : SyscallImpl := .unmodelled

/-- `sol_try_find_program_address`: not modelled yet. -/
def tryFindProgramAddress : SyscallImpl := .unmodelled

end Sbpf.Pda
