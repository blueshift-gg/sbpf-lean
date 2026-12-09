/-!
# Environment of the runtime syscalls (group A)

What `sol_get_*_sysvar`, `sol_get_sysvar`, `sol_get_epoch_stake` and
`sol_get_processed_sibling_instruction` read: the sysvar cache, the epoch stakes and the
transaction's instruction trace. Constant during a run (see `Sbpf.Env`).
-/

namespace Sbpf

/-- A byte string (memory contents, log messages, keys). -/
abbrev Bytes := List (BitVec 8)

/-- The 32 zero bytes (`Pubkey::default()`). -/
def zeroKey : Bytes := List.replicate 32 0

/-- `SysvarCache` (rt/sysvar_cache.rs:29-51): the raw account data of each cached sysvar
(`None`: not in the cache). The typed getters deserialize it with bincode; `sol_get_sysvar`
copies the raw bytes. `fees`/`recent_blockhashes` are only reachable through syscalls that
are not registered (`sol_get_fees_sysvar`) and are not modelled. -/
structure SysvarCache where
  clock : Option Bytes := none
  epochSchedule : Option Bytes := none
  epochRewards : Option Bytes := none
  rent : Option Bytes := none
  slotHashes : Option Bytes := none
  stakeHistory : Option Bytes := none
  lastRestartSlot : Option Bytes := none
  deriving Inhabited

/-- An instruction account as `sol_get_processed_sibling_instruction` reports it
(`AccountMeta`): key, signer, writable. -/
structure InstrAccount where
  key : Bytes
  signer : Bool
  writable : Bool
  deriving Inhabited

/-- One entry of the instruction trace, as `get_instruction_context_at_index_in_trace`
(tc/transaction.rs:191-228) presents it. -/
structure TraceEntry where
  /-- `get_stack_height()` = nesting level + 1. -/
  stackHeight : Nat
  /-- `get_index_of_caller()`. -/
  caller : Nat
  programId : Bytes
  data : Bytes
  accounts : List InstrAccount
  deriving Inhabited

/-- The group-A part of the environment. -/
structure RuntimeEnv where
  /-- The sysvar cache. -/
  sysvars : SysvarCache := {}
  /-- `InvokeContextCallback::get_epoch_stake` (total active stake). -/
  epochStake : Nat := 0
  /-- `get_epoch_stake_for_vote_account`: the stake per vote account; absent keys have 0. -/
  voteStakes : List (Bytes × Nat) := []
  /-- The instruction trace (`get_instruction_trace_length()` entries, index = index in
  trace). -/
  trace : List TraceEntry := []
  /-- `get_index_of_caller()` of the current instruction. -/
  currentCaller : Nat := 0
  /-- `next_top_level_instruction_index()`. -/
  nextTopLevel : Nat := 1
  /-- `number_of_cpis_in_trace()`. -/
  cpis : Nat := 0
  deriving Inhabited

/-- Group-A mutable state: none besides what `State` holds directly. -/
structure RuntimeState where
  deriving Inhabited

end Sbpf
