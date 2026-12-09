import Sbpf.Memory

/-!
# The program input: serialization, the entry state, deserialization (group E)

The runtime's `serialize_parameters` / `deserialize_parameters` of
`solana-program-runtime` 4.3.0 (rt/serialization.rs) for a program owned by the
upgradeable loader (ABI v1, `serialize_parameters_for_abiv1`, rt/serialization.rs:490-610;
`deserialize_parameters_for_abiv1`, :612-698) under `SVMFeatureSet::all_enabled()`:
`virtual_address_space_adjustments`, `account_data_direct_mapping` and
`direct_account_pointers_in_program_input` (SIMD-0449) are all on. The note is
`docs/sbpf-v3-semantics.md` §4.5.

* `push` is what `TransactionContext::push` does to the accounts before serialization:
  it stores the top-level index in the instructions sysvar (note §4.5.8).
* `serialize` gives the serializer's buffer, the memory regions it produces (the buffer
  sliced around every account's data, and each account's data mapped directly), the
  accounts' metadata and the instruction data's address (`r2`).
* `initState` is the VM's state at the program's entry: the regions of
  `set_memory_context` / `configure_program_regions` (rt/vm.rs:71-180), the memory, `r1`,
  `r2`, `r10`, the environment.
* `deserialize` and `finish` are what the runtime does after the program exits with 0
  (rt/vm.rs:466-475; `TransactionContext::pop`, txc/transaction.rs:461-492): the new
  transaction accounts, or the instruction's error.

Host facts that are not part of the semantics but are observable through the syscalls'
alignment checks or the regions' host writability are inputs (`Placement`).
-/

namespace Sbpf.Input

/-! ## Constants -/

/-- `MAX_PERMITTED_DATA_INCREASE` (solana-account-info): 10 KiB of growth per account
and instruction. -/
def maxDataIncrease : Nat := 10 * 1024

/-- `BPF_ALIGN_OF_U128` (solana-program-entrypoint): 8. -/
def alignU128 : Nat := 8

/-- `MAX_ACCOUNTS_PER_INSTRUCTION` (txc/lib.rs:17). -/
def maxAccountsPerInstruction : Nat := 255

/-- `MAX_PERMITTED_DATA_LENGTH` (solana-system-interface): 10 MiB. -/
def maxPermittedDataLength : Nat := 10 * 1024 * 1024

/-- `(n as *const u8).align_offset(BPF_ALIGN_OF_U128)`: the padding that brings `n` to
a multiple of 8. -/
def alignOffset (n : Nat) : Nat := (alignU128 - n % alignU128) % alignU128

/-! ## Inputs -/

/-- A transaction account (`AccountSharedData` as the transaction context holds it;
the rent epoch is never serialized: the serializer writes `u64::MAX`). -/
structure Account where
  key : Bytes
  lamports : Nat
  data : Bytes
  owner : Bytes
  executable : Bool := false
  deriving Inhabited, DecidableEq, Repr

/-- Where the host keeps an account's data. Not semantics, but observable:
`shared` (the `Arc` of the data has another owner, as for accounts loaded from the
accounts database or handed in by Mollusk) makes a changeable account's data region
start read-only on the host (the handler makes it writable on the first store, so a
program cannot tell, note §4.5.3); `hostOff` is the data's host address modulo 16
(`Region.hostOff`), 0 for every non-empty data buffer from the system allocators of
macOS and glibc. -/
structure Placement where
  shared : Bool := false
  hostOff : Nat := 0
  deriving Inhabited, DecidableEq, Repr

/-- An instruction account (`InstructionAccount`): its index in the transaction and its
flags. -/
structure IxAccount where
  index : Nat
  signer : Bool
  writable : Bool
  deriving Inhabited, DecidableEq, Repr

/-- An instruction as the runtime presents it to the program: the transaction's accounts,
the index of the program account in them, the instruction accounts and the data. -/
structure Instruction where
  accounts : List Account
  program : Nat
  ixAccounts : List IxAccount
  data : Bytes
  /-- The host placement of each transaction account's data (by index). -/
  placement : Nat → Placement := fun _ => {}
  /-- The index of the instruction among the transaction's top-level instructions
  (what `push` stores in the instructions sysvar). -/
  topIndex : Nat := 0

/-- The instruction's errors that serialization and deserialization can raise
(`InstructionError`). -/
inductive InstrErr
  | maxAccountsExceeded
  | invalidArgument
  | invalidRealloc
  | externalAccountLamportSpend
  | readonlyLamportChange
  | readonlyDataModified
  | externalAccountDataModified
  | maxAccountsDataAllocationsExceeded
  | modifiedProgramId
  | unbalancedInstruction
  | invalidAccountOwner
  | accountDataTooSmall
  deriving DecidableEq, Repr, Inhabited

/-- `InstructionError`'s variant name (its `Debug` form). -/
def InstrErr.name : InstrErr → String
  | .maxAccountsExceeded => "MaxAccountsExceeded"
  | .invalidArgument => "InvalidArgument"
  | .invalidRealloc => "InvalidRealloc"
  | .externalAccountLamportSpend => "ExternalAccountLamportSpend"
  | .readonlyLamportChange => "ReadonlyLamportChange"
  | .readonlyDataModified => "ReadonlyDataModified"
  | .externalAccountDataModified => "ExternalAccountDataModified"
  | .maxAccountsDataAllocationsExceeded => "MaxAccountsDataAllocationsExceeded"
  | .modifiedProgramId => "ModifiedProgramId"
  | .unbalancedInstruction => "UnbalancedInstruction"
  | .invalidAccountOwner => "InvalidAccountOwner"
  | .accountDataTooSmall => "AccountDataTooSmall"

namespace Instruction

variable (ix : Instruction)

/-- The transaction account at index `i`. -/
def account (i : Nat) : Account := ix.accounts.getD i default

/-- The program id: the program account's key (`get_program_key`). -/
def programKey : Bytes := (ix.account ix.program).key

/-- `is_instruction_account_duplicate(k)` (txc/instruction.rs:165-183): the first
instruction account with the same transaction index, if it is not `k` itself. -/
def dupOf (k : Nat) : Option Nat :=
  let i := (ix.ixAccounts.getD k default).index
  match ix.ixAccounts.findIdx? (·.index = i) with
  | some j => if j = k then none else some j
  | none => none

/-- `is_owned_by_current_program` for an account with owner `owner`. -/
def owns (owner : Bytes) : Bool := owner == ix.programKey

end Instruction

/-! ## The push (txc/transaction.rs:407-459) -/

/-- What `TransactionContext::push` does to the transaction's accounts before the
program is serialized: the instructions sysvar, if present, gets the instruction's
top-level index (`storeCurrentIndex`, `Sbpf/Env/Input.lean`). Every other check of the
push (stack depth, trace length, reentrancy) passes for a top-level instruction. The
serializer, the program and `finish` see the pushed accounts. -/
def push (ix : Instruction) : Except InstrErr Instruction :=
  match ix.accounts.findIdx? (·.key == instructionsSysvarId) with
  | none => .ok ix
  | some i =>
    let a := ix.account i
    match storeCurrentIndex a.owner a.data ix.topIndex with
    | .error .invalidAccountOwner => .error .invalidAccountOwner
    | .error .accountDataTooSmall => .error .accountDataTooSmall
    | .ok d => .ok { ix with accounts := ix.accounts.set i { a with data := d } }

/-! ## Serialization (rt/serialization.rs:78-233, 490-610) -/

/-- One region the serializer produces. `content` is what it maps: a slice of the
buffer, or an account's data. `hostMutable` is the host buffer's mutability
(`HostBuffer::Mutable`); `account` the handler payload. -/
structure InputRegion where
  start : Nat
  content : Bytes
  hostMutable : Bool
  hostOff : Nat
  account : Option Nat
  deriving Inhabited, DecidableEq, Repr

/-- The VM's view of a region: writable iff the host buffer is mutable or the handler
can make it so (note §4.5.3). -/
def InputRegion.toRegion (r : InputRegion) : Region :=
  { start := BitVec.ofNat 64 r.start, len := r.content.length,
    writable := r.hostMutable || r.account.isSome, hostOff := r.hostOff, account := r.account }

/-- The `Serializer` (rt/serialization.rs:78-86) under direct mapping: the buffer, the
regions so far, the next region's vaddr and the buffer offset where it starts. -/
structure Ser where
  buf : Bytes := []
  regions : List InputRegion := []
  vaddr : Nat := mmInputStart.toNat
  regionStart : Nat := 0

abbrev SerM := StateM Ser

/-- `Serializer::write` / `write_all`: append, and return the bytes' vaddr. -/
def wr (bs : Bytes) : SerM Nat := modifyGet fun s =>
  (s.vaddr + s.buf.length - s.regionStart, { s with buf := s.buf ++ bs })

/-- `Serializer::push_region`: the buffer from `region_start` on becomes a (mutable)
region at `vaddr`. Its host offset is `region_start` mod 16 (`AlignedMemory<16>`). -/
def pushRegion : SerM Unit := modify fun s =>
  let r : InputRegion :=
    { start := s.vaddr, content := s.buf.drop s.regionStart, hostMutable := true,
      hostOff := s.regionStart % hostAlign, account := none }
  { s with regions := s.regions ++ [r], regionStart := s.buf.length,
           vaddr := s.vaddr + (s.buf.length - s.regionStart) }

/-- The `n`-byte little-endian encoding of `v`. -/
def le (n v : Nat) : Bytes := (List.range n).map fun i => BitVec.ofNat 8 (v / 256 ^ i)

/-- `Serializer::write_account` with both features on (rt/serialization.rs:146-208):
close the header region, map the account's data directly at the next vaddr
(`create_memory_region_of_account`, :56-70) and reserve its length plus
`MAX_PERMITTED_DATA_INCREASE` of address space, then write 8 zero bytes of which the
next region skips `8 - align_offset(len)`, so that the next region starts 8-aligned on
both sides. Returns the data's vaddr. -/
def writeAccount (a : Account) (idx : Nat) (changeable : Bool) (p : Placement) : SerM Nat := do
  pushRegion
  modifyGet fun s =>
    let r : InputRegion :=
      { start := s.vaddr, content := a.data, hostMutable := changeable && !p.shared,
        hostOff := p.hostOff % hostAlign, account := if changeable then some idx else none }
    (s.vaddr,
     { s with regions := s.regions ++ [r], vaddr := s.vaddr + (a.data.length + maxDataIncrease),
              buf := s.buf ++ List.replicate alignU128 0,
              regionStart := s.buf.length + (alignU128 - alignOffset a.data.length) })

/-- The serialized size the serializer computes up front (rt/serialization.rs:509-546):
it only matters for the padding before the account pointer array. -/
def sizeBeforePointers (ix : Instruction) : Nat :=
  let accts := (List.range ix.ixAccounts.length).map fun k =>
    match ix.dupOf k with
    | some _ => 8
    | none => 1 + (3 + 4 + 32 + 32 + 8 + 8 + 8) + alignU128
  8 + accts.sum + 8 + ix.data.length + 32

/-- Serialize instruction account `k` (rt/serialization.rs:557-590); `metas` holds the
metadata of the accounts before it. -/
def serAccount (ix : Instruction) (metas : List AccountMeta) (k : Nat) : SerM AccountMeta := do
  match ix.dupOf k with
  | some j =>
    let _ ← wr [BitVec.ofNat 8 j]
    let _ ← wr (List.replicate 7 0)
    pure (metas.getD j default)
  | none =>
    let ia := ix.ixAccounts.getD k default
    let a := ix.account ia.index
    let flag := fun (b : Bool) => if b then (1 : BitVec 8) else 0
    let vmAddr ← wr [0xff]
    let _ ← wr [flag ia.signer, flag ia.writable, flag a.executable]
    let _ ← wr [0, 0, 0, 0]
    let keyAddr ← wr a.key
    let ownerAddr ← wr a.owner
    let lamportsAddr ← wr (le 8 a.lamports)
    let _ ← wr (le 8 a.data.length)
    let changeable := ia.writable && ix.owns a.owner
    let dataAddr ← writeAccount a ia.index changeable (ix.placement ia.index)
    let _ ← wr (le 8 (2 ^ 64 - 1))
    pure { vmAddr, originalDataLen := a.data.length, vmKeyAddr := keyAddr,
           vmLamportsAddr := lamportsAddr, vmOwnerAddr := ownerAddr, vmDataAddr := dataAddr }

/-- Serialize instruction accounts `k, k+1, …` (`n` of them), accumulating metadata. -/
def serAccounts (ix : Instruction) : Nat → Nat → List AccountMeta → SerM (List AccountMeta)
  | 0, _, metas => pure metas
  | n + 1, k, metas => do
    let m ← serAccount ix metas k
    serAccounts ix n (k + 1) (metas ++ [m])

/-- What `serialize_parameters` returns. -/
structure Serialized where
  /-- The serializer's buffer (`AlignedMemory<16>`), including the bytes no region
  maps (the first `8 - align_offset(len)` padding bytes after each account). -/
  buffer : Bytes
  /-- The regions in address order. -/
  regions : List InputRegion
  /-- `accounts_metadata`, one per instruction account. -/
  metas : List AccountMeta
  /-- The instruction data's vaddr (`instruction_data_offset`, which becomes `r2`). -/
  ixDataAddr : Nat
  deriving Inhabited

/-- The serializer's body (rt/serialization.rs:539-610). -/
def serBody (ix : Instruction) : SerM (List AccountMeta × Nat) := do
  let _ ← wr (le 8 ix.ixAccounts.length)
  let metas ← serAccounts ix ix.ixAccounts.length 0 []
  let _ ← wr (le 8 ix.data.length)
  let ixAddr ← wr ix.data
  let _ ← wr ix.programKey
  -- SIMD-0449: pad to 8 and append every instruction account's `vm_addr`
  let _ ← wr (List.replicate (alignOffset (sizeBeforePointers ix)) 0)
  let _ ← wr ((metas.map fun m => le 8 m.vmAddr).flatten)
  pushRegion
  pure (metas, ixAddr)

/-- `serialize_parameters` (rt/serialization.rs:239-303) for an upgradeable-loader
program with all features on. -/
def serialize (ix : Instruction) : Except InstrErr Serialized :=
  if ix.ixAccounts.length > maxAccountsPerInstruction then .error .maxAccountsExceeded
  else
    let ((metas, ixAddr), s) := (serBody ix).run {}
    .ok { buffer := s.buf, regions := s.regions, metas := metas, ixDataAddr := ixAddr }

/-! ## The entry state (rt/vm.rs:71-180, 299-313; sbpf/vm.rs:381-387) -/

/-- The byte at `a` of the regions `rs` (0 outside them). -/
def regionsMem (rs : List InputRegion) : Mem := fun a =>
  match rs.find? (fun r => r.start ≤ a.toNat && a.toNat < r.start + r.content.length) with
  | some r => r.content.getD (a.toNat - r.start) 0
  | none => 0

/-- The stack region: `stack_frame_size * max_call_depth` bytes, no gaps in v3. -/
def stackRegion : Region :=
  { start := mmStackStart, len := stackFrameSize * maxCallDepth, writable := true }

/-- `calculate_heap_cost` (rt/vm.rs:35-46) with the default `heap_cost` of 8: the CUs
`create_vm!` charges before the VM starts. -/
def heapCost (heapSize : Nat) : Nat := ((heapSize + 32 * 1024 - 1) / (32 * 1024) - 1) * 8

/-- The state at the program's entry: `[rodata, stack, heap] ++ input regions`, the
serialized input in memory (stack and heap zero), `r1 = MM_INPUT_START`, `r2` = the
instruction data's address, `r10` = the first frame's top, the meter `cu` (after the
heap cost), and the environment `env` with the program id, the heap size and the
accounts' metadata. Fails as serialization does. -/
def initState (ix : Instruction) (entry cu heapSize : Nat) (rodata : Bytes := [])
    (rodataHostOff : Nat := 0) (env : Env := {}) : Except InstrErr State := do
  let ser ← serialize ix
  let ro : InputRegion :=
    { start := 0, content := rodata, hostMutable := false, hostOff := rodataHostOff,
      account := none }
  let heap : Region := { start := mmHeapStart, len := heapSize, writable := true }
  pure { regs := initRegs mmInputStart (BitVec.ofNat 64 ser.ixDataAddr), pc := entry,
         mem := regionsMem (ro :: ser.regions), frames := [], cu,
         regions := [ro.toRegion, stackRegion, heap] ++ ser.regions.map InputRegion.toRegion,
         env := { env with programId := ix.programKey, heapSize,
                           input := { metas := ser.metas } } }

/-! ## Deserialization (rt/serialization.rs:612-698) and the balance check -/

/-- The data of the account whose data region starts at `addr`: the region's bytes
(direct mapping: the program's stores went straight into the account), of the region's
current length (`dflt` if there is no such region). -/
def currentData (s : State) (addr dflt : Nat) : Bytes :=
  let len := match s.regions.find? (·.start.toNat == addr) with
    | some r => r.len
    | none => dflt
  readBytes s.mem (BitVec.ofNat 64 addr) len

/-- The state deserialization threads: the transaction accounts, the instruction's
lamport balance and `resize_delta`. -/
structure DeState where
  accounts : List Account
  lamportsDelta : Int := 0
  resizeDelta : Int := 0

/-- `List.set` at index `i`. -/
def setAt (l : List Account) (i : Nat) (a : Account) : List Account := l.set i a

/-- Deserialize instruction account `k` (non-duplicates only; rt/serialization.rs:619-695)
from the final state `s`. -/
def deAccount (ix : Instruction) (s : State) (k : Nat) (d : DeState) : Except InstrErr DeState := do
  match ix.dupOf k with
  | some _ => pure d
  | none =>
    let ia := ix.ixAccounts.getD k default
    let m := s.env.input.metas.getD k default
    let a := d.accounts.getD ia.index default
    let owner := readBytes s.mem (BitVec.ofNat 64 m.vmOwnerAddr) 32
    let lamports := (readLE s.mem (BitVec.ofNat 64 m.vmLamportsAddr) 8).toNat
    -- `set_lamports` (txc/instruction_accounts.rs:120-142) if they changed
    let (a, lamportsDelta) ← if a.lamports = lamports then pure (a, d.lamportsDelta) else do
      if !ix.owns a.owner && lamports < a.lamports then throw .externalAccountLamportSpend
      if !ia.writable then throw .readonlyLamportChange
      pure ({ a with lamports }, d.lamportsDelta + ((lamports : Int) - a.lamports))
    let postLen := (readLE s.mem (BitVec.ofNat 64 (m.vmLamportsAddr + 8)) 8).toNat
    if postLen - m.originalDataLen > maxDataIncrease || postLen > maxPermittedDataLength then
      throw .invalidRealloc
    let data := currentData s m.vmDataAddr m.originalDataLen
    -- `set_data_length` (txc/instruction_accounts.rs:197-207) if the length changed
    let (data, resizeDelta) ← if data.length = postLen then pure (data, d.resizeDelta) else do
      -- `can_data_be_resized` (txc/transaction_accounts.rs:309-325), `can_data_be_changed`
      if postLen > maxAccountDataLen then throw .invalidRealloc
      let delta := (postLen : Int) - data.length
      if d.resizeDelta + delta > maxAccountDataGrowth then
        throw .maxAccountsDataAllocationsExceeded
      if !ia.writable then throw .readonlyDataModified
      if !ix.owns a.owner then throw .externalAccountDataModified
      pure (data.take postLen ++ List.replicate (postLen - data.length) 0,
            d.resizeDelta + delta)
    let a := { a with data }
    -- `set_owner` (txc/instruction_accounts.rs:91-111) if it changed, last
    let a ← if a.owner = owner then pure a else do
      if !ix.owns a.owner then throw .modifiedProgramId
      if !ia.writable then throw .modifiedProgramId
      if !data.all (· = 0) then throw .modifiedProgramId
      pure { a with owner }
    pure { accounts := setAt d.accounts ia.index a, lamportsDelta, resizeDelta }

/-- Deserialize instruction accounts `k, k+1, …` (`n` of them). -/
def deAccounts (ix : Instruction) (s : State) : Nat → Nat → DeState → Except InstrErr DeState
  | 0, _, d => pure d
  | n + 1, k, d => do deAccounts ix s n (k + 1) (← deAccount ix s k d)

/-- `deserialize_parameters` (rt/serialization.rs:305-334, 612-698) after a successful
run ending in state `s`: the transaction accounts with the program's changes, the lamport
balance and `resize_delta`, or the first error. The account data is the data regions'
bytes; lamports, data length and owner are read from the header fields at the
metadata's addresses (the buffer offsets deserialization computes are those of the
fields, and the buffer is what the header regions map). -/
def deserialize (ix : Instruction) (s : State) : Except InstrErr DeState :=
  deAccounts ix s ix.ixAccounts.length 0
    { accounts := ix.accounts, resizeDelta := s.sys.input.resizeDelta }

/-- What the instruction leaves after the program exited with `r0 = 0` in state `s`:
deserialization, then `TransactionContext::pop`'s check that the instruction's lamports
balance (txc/transaction.rs:461-492; the delta is 0 when a top-level instruction starts). -/
def finish (ix : Instruction) (s : State) : Except InstrErr (List Account) := do
  let d ← deserialize ix s
  if d.lamportsDelta ≠ 0 then throw .unbalancedInstruction
  pure d.accounts

end Sbpf.Input
