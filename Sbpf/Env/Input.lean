import Sbpf.Env.Runtime

/-!
# Environment of the serialized input (group E)

What the runtime's serializer (`serialize_parameters`, rt/serialization.rs:239-303,
490-610; `Sbpf/Input.lean`, note §4.5) leaves behind for the rest of the run:

* `InputEnv.metas`, the `SerializedAccountMetadata` of every instruction account
  (rt/memory_context.rs), which the CPI syscalls consult (`accounts_metadata`), constant
  during a run;
* `InputState.resizeDelta`, the transaction's `TransactionAccounts::resize_delta`
  (txc/transaction_accounts.rs:295-325), which the access-violation handler
  (`Sbpf.accountGrow`, `Sbpf/Memory.lean`) and deserialization update.

The current data length of an account whose data region is directly mapped is the
length of its region (`Region.len` of the region whose `account` is its index in the
transaction): the handler keeps the two equal whenever the run continues (note §4.5.4).
-/

namespace Sbpf

/-- `SerializedAccountMetadata` (rt/memory_context.rs): where the serializer put one
instruction account. A duplicate has its first occurrence's (rt/serialization.rs:588). -/
structure AccountMeta where
  /-- The address of the account's first byte (its duplicate marker). -/
  vmAddr : Nat
  /-- The data length at serialization (`original_data_len`). -/
  originalDataLen : Nat
  vmKeyAddr : Nat
  vmLamportsAddr : Nat
  vmOwnerAddr : Nat
  vmDataAddr : Nat
  deriving Inhabited, DecidableEq, Repr

/-- Constant inputs of the serialized input (group E). -/
structure InputEnv where
  /-- `accounts_metadata`, one entry per instruction account. -/
  metas : List AccountMeta := []
  deriving Inhabited

/-- Mutable state of the serialized input (group E). -/
structure InputState where
  /-- `TransactionAccounts::resize_delta`: the sum of the data length changes of the
  transaction so far (0 at the start of a Mollusk instruction). -/
  resizeDelta : Int := 0
  deriving Inhabited

end Sbpf
