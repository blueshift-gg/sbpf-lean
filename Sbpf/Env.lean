import Sbpf.Constants
import Sbpf.Env.Runtime
import Sbpf.Env.Hash
import Sbpf.Env.Curve
import Sbpf.Env.Cpi
import Sbpf.Env.Input

/-!
# The syscall environment and the syscalls' mutable state

`Env` is what the runtime provides to a run and never changes during it; `SysState` is
the mutable state the syscalls keep besides registers, memory, CU, return data and the
log. Both are split per syscall group: each group owns its sub-structure in
`Sbpf/Env/<Group>.lean`, so that groups add fields without touching this file. Every
field has a default; `Sbpf.State` defaults both, so a state written as `{ regs, pc, mem,
frames, cu, … }` keeps working.
-/

namespace Sbpf

structure Env where
  /-- The current program's id (`get_program_key()` of the current instruction). -/
  programId : Bytes := zeroKey
  /-- `get_stack_height()`: 1 for a top-level instruction. -/
  stackHeight : Nat := 1
  /-- The log collector's byte limit (`LogCollector::bytes_limit`, `None`: unlimited);
  the runtime's default is `logMessagesBytesLimit`. -/
  logLimit : Option Nat := some logMessagesBytesLimit
  /-- The heap size the allocator of `sol_alloc_free_` manages (`BpfAllocator::new(heap_size)`,
  rt/vm.rs:152, 176-180). -/
  heapSize : Nat := defaultHeapSize
  runtime : RuntimeEnv := {}
  hash : HashEnv := {}
  curve : CurveEnv := {}
  cpi : CpiEnv := {}
  input : InputEnv := {}
  deriving Inhabited

/-- `LogCollector` (svm-log-collector/src/lib.rs:7-44): the messages in order, the bytes
counted against the limit, and whether "Log truncated" was emitted. -/
structure Log where
  msgs : List Bytes := []
  bytes : Nat := 0
  truncated : Bool := false
  deriving Inhabited

structure SysState where
  /-- The program-id half of the transaction's return data
  (`TransactionContext::get_return_data`); `State.returnData` is the data. -/
  returnProgram : Bytes := zeroKey
  /-- `BpfAllocator::pos` (rt/invoke_context.rs:133-160). -/
  heapPos : Nat := 0
  runtime : RuntimeState := {}
  hash : HashState := {}
  curve : CurveState := {}
  cpi : CpiState := {}
  input : InputState := {}
  deriving Inhabited

end Sbpf
