import Sbpf.Constants
import Sbpf.Env.Runtime

/-!
# Environment of cross-program invocation (group D)

What `sol_invoke_signed_c` / `sol_invoke_signed_rust` read besides registers, memory and
group E's input environment (`InputEnv.metas`, the serialized account metadata): the
transaction's accounts, the current (caller) instruction's accounts, the instruction
stack and trace counters, and the **callee oracle**.

The callee is not modelled: `process_executable_chain` (rt/invoke_context.rs:634-762) of
the `k`-th instruction the program invokes is `callees[k]`, what the real callee observed
and did in the differential test: the instruction it was given and the accounts it saw on
entry (which the model checks against its own caller-side computation, see
`Sbpf/Syscalls/Cpi.lean`), and its outcome, logs, compute units, return data and the
accounts it left. Every field has a default.
-/

namespace Sbpf

/-- A transaction account (`TransactionAccounts`, txc/transaction_accounts.rs): key,
lamports, owner, data, executable. -/
structure CpiAccount where
  key : Bytes := zeroKey
  lamports : Nat := 0
  owner : Bytes := zeroKey
  data : Bytes := []
  executable : Bool := false
  deriving Inhabited, DecidableEq, Repr

/-- An instruction account (`InstructionAccount`, txc/instruction_accounts.rs:11-56): the
index of the account in the transaction and the instruction-wide signer / writable flags. -/
structure CpiIxAccount where
  index : Nat
  signer : Bool
  writable : Bool
  deriving Inhabited, DecidableEq, Repr

/-- What the real callee of one invocation observed and did (the oracle). -/
structure CalleeRun where
  /-- At its entry: its program id, `get_stack_height()`, its instruction accounts and
  data, and every transaction account. -/
  program : Bytes := zeroKey
  height : Nat := 0
  accounts : List CpiIxAccount := []
  data : Bytes := []
  pre : List CpiAccount := []
  /-- Its outcome: success (and it consumed compute units:
  `BuiltinProgramsMustConsumeComputeUnits` counts as a failure). -/
  ok : Bool := true
  /-- The compute units `process_executable_chain` consumed. -/
  consumed : Nat := 0
  /-- The messages it sent to the log collector, in order (`Program … invoke [h]`, its
  own, `Program … success` / `failed: …`), before the collector's limit. -/
  logs : List Bytes := []
  /-- The transaction's return data after it. -/
  returnProgram : Bytes := zeroKey
  returnData : Bytes := []
  /-- Every transaction account after it. -/
  post : List CpiAccount := []
  deriving Inhabited

/-- Constant inputs of cross-program invocation (group D). -/
structure CpiEnv where
  /-- Every transaction account, by index (0: the loader, 1: the caller program). -/
  accounts : List CpiAccount := []
  /-- The caller (current) instruction's accounts. -/
  caller : List CpiIxAccount := []
  /-- The program ids of the instruction stack, outermost first (the caller last). -/
  stack : List Bytes := []
  /-- `number_of_called_instructions_in_trace()` before the program runs. -/
  traceCalled : Nat := 1
  /-- `instruction_trace_capacity` (`maxInstructionTraceLength`) and
  `instruction_stack_capacity` (`maxInstructionStackDepth`, with
  `raise_cpi_nesting_limit_to_8`). -/
  traceCapacity : Nat := maxInstructionTraceLength
  stackCapacity : Nat := maxInstructionStackDepth
  /-- The program ids `InvokeContextCallback::is_precompile` accepts. -/
  precompiles : List Bytes := []
  /-- The oracle: one entry per callee invocation, in order. -/
  callees : List CalleeRun := []
  deriving Inhabited

/-- Mutable state of cross-program invocation (group D). -/
structure CpiState where
  /-- The transaction accounts once a CPI changed them (`none`: `CpiEnv.accounts`). -/
  accounts : Option (List CpiAccount) := none
  /-- Callee invocations so far (the next oracle entry). -/
  calls : Nat := 0
  /-- Instructions pushed by CPIs so far (they count against the trace capacity). -/
  pushed : Nat := 0
  deriving Inhabited

end Sbpf
