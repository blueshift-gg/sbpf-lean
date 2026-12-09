import Sbpf.Syscalls.Basic

/-!
# The runtime syscalls: abort, panic, return data, stack height, allocator, sibling instructions (group A)

TODO: not modelled yet. Each syscall below is `SyscallImpl.unmodelled`, which fails with
`SysErr.unmodelled` (`Fault.unmodelled`); replace it with the model (see
`Sbpf/Syscalls/Basic.lean` for the monad and the helpers, `Sbpf/Syscalls/Mem.lean` for
examples).
-/

namespace Sbpf.Runtime

/-- `abort`: not modelled yet. -/
def abort : SyscallImpl := .unmodelled

/-- `sol_panic_`: not modelled yet. -/
def panic : SyscallImpl := .unmodelled

/-- `sol_get_return_data`: not modelled yet. -/
def getReturnData : SyscallImpl := .unmodelled

/-- `sol_get_stack_height`: not modelled yet. -/
def getStackHeight : SyscallImpl := .unmodelled

/-- `sol_alloc_free_`: not modelled yet. -/
def allocFree : SyscallImpl := .unmodelled

/-- `sol_get_processed_sibling_instruction`: not modelled yet. -/
def getProcessedSiblingInstruction : SyscallImpl := .unmodelled

end Sbpf.Runtime
