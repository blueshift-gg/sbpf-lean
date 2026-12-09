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

/-! ## The instructions sysvar (txc/transaction.rs:447-456)

`TransactionContext::push` — every push, top-level or CPI — looks for the instructions
sysvar among the transaction's accounts (`find_index_of_account`: the first account with
its key). If it is there, it must be owned by the sysvar program (else
`InvalidAccountOwner`), and `store_current_index_checked` (solana-instructions-sysvar
4.0.0) writes the index of the current top-level instruction as a `u16` (LE) into the
last two bytes of its data (fewer than two bytes: `AccountDataTooSmall`). A program sees
those bytes wherever it reads the account's data (the serialized input maps the data
directly, note §4.5.8). -/

/-- Bytes of a 64-digit hex string (a key). -/
def keyBytes (hex : String) : Bytes :=
  (List.range 32).map fun i =>
    let d := fun (c : Char) => if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
    BitVec.ofNat 8 (16 * d (hex.toList.getD (2 * i) '0') + d (hex.toList.getD (2 * i + 1) '0'))

/-- `Sysvar1nstructions1111111111111111111111111`. -/
def instructionsSysvarId : Bytes :=
  keyBytes "06a7d517187bd16635dad40455fdc2c0c124c68f215675a5dbbacb5f08000000"

/-- `Sysvar1111111111111111111111111111111111111`, the sysvars' owner. -/
def sysvarProgramId : Bytes :=
  keyBytes "06a7d5171875f729c73d93408f216120067ed88c76e08c287fc1946000000000"

/-- Why `push` failed on the instructions sysvar. -/
inductive SysvarPushErr
  | invalidAccountOwner
  | accountDataTooSmall
  deriving DecidableEq, Repr, Inhabited

/-- The instructions sysvar's data after a push in top-level instruction `index`, given
its owner and data. -/
def storeCurrentIndex (owner data : Bytes) (index : Nat) : Except SysvarPushErr Bytes :=
  if owner != sysvarProgramId then .error .invalidAccountOwner
  else if data.length < 2 then .error .accountDataTooSmall
  else .ok (data.take (data.length - 2) ++
    [BitVec.ofNat 8 (index % 65536), BitVec.ofNat 8 (index % 65536 / 256)])

end Sbpf
