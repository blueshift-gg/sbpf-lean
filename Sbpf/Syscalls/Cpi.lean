import Sbpf.Syscalls.Log
import Sbpf.Syscalls.Pda

/-!
# Cross-program invocation (group D)

`sol_invoke_signed_c` and `sol_invoke_signed_rust` (sys/cpi.rs; the work is
`cpi_common`, rt/cpi.rs:773-892), under `SVMFeatureSet::all_enabled()`, where
`syscall_parameter_address_restrictions`, `virtual_address_space_adjustments` and
`account_data_direct_mapping` are all on, and `check_aligned` is true (the caller is not
owned by the deprecated loader). Note §6.18.

The **caller side** is modelled exactly, step by step in source order: the charges, the
translation of the instruction, the signer seeds and their program-derived addresses, the
authorization of the callee program, `prepare_next_cpi_instruction` (account lookup,
deduplication, privilege checks), the translation of the account infos, the update of the
callee's view of the caller's accounts (`update_callee_account`), `push`, `pop`, the
write-back into the caller's memory (`update_caller_account`) and the replacement of the
caller's account data regions (`update_caller_account_region`).

The **callee** (`process_executable_chain`) is the oracle `CpiEnv.callees` (see
`Sbpf/Env/Cpi.lean`). Before using an entry, the model checks that the callee was given
what the model computed: the program, the stack height, the instruction accounts with
their flags, the data and every transaction account as `update_callee_account` left it.
A disagreement, or a missing entry, is `SysErr.unmodelled` (the differential test then
reports a status mismatch), so the caller side's effect on the callee is compared too.

## Accounts and memory under direct mapping

The caller's input is the serialized input of group E (`Sbpf/Input.lean`, note §4.5):
`env.input.metas` is `accounts_metadata`, and an account's data is not in the input
buffer but in its data region, which maps the account's own buffer (direct mapping). The
model keeps the transaction accounts in `CpiState.accounts` (lamports and owner as the
runtime holds them, which the caller's header fields need not match) and takes the data
of every account whose region carries it as payload (`Region.account`: the caller may
change it) from memory, of the region's length (`syncData`): the account's data length
is its region's length throughout (the access-violation handler, `Sbpf.accountGrow`,
grows both). `resize_delta` is `sys.input.resizeDelta`, which the handler, the
caller-side `set_data_length` and the callee update. `update_caller_account_region`
writes the account's data into memory and replaces the region as
`create_memory_region_of_account` builds it: length = data length, payload and
writability iff the caller may change the data (a shared buffer starts read-only on the
host but the handler unshares it, so the model, as group E's, calls it writable; note
§4.5.3), host offset 0 for non-empty data (the system allocators' 16-byte alignment; an
empty buffer is never translated). The bytes the region later exposes by growth are zero
(`Sbpf.accountGrow`).
-/

namespace Sbpf.Cpi

/-! ## Constants -/

/-- `invoke_units` (`DEFAULT_INVOCATION_COST`, rt/execution_budget.rs:21). -/
def invokeUnits : Nat := 946
/-- `MAX_SIGNERS` (rt/cpi.rs:62). -/
def maxSigners : Nat := 16
/-- `MAX_SEEDS` (solana-address). -/
def maxSeeds : Nat := 16
/-- `MAX_CPI_ACCOUNT_INFOS` (rt/cpi.rs:106). -/
def maxAccountInfos : Nat := 255
/-- `MAX_ACCOUNTS_PER_INSTRUCTION` (txc/lib.rs:17). -/
def maxIxAccounts : Nat := 255
/-- `MAX_INSTRUCTION_DATA_LEN` (txc/lib.rs:18). -/
def maxIxData : Nat := 10 * 1024
/-- `ACCOUNT_INFO_BYTE_SIZE` (rt/cpi.rs:63-68). -/
def accountInfoByteSize : Nat := 80
/-- `MAX_PERMITTED_DATA_INCREASE`. -/
def maxPermittedDataIncrease : Nat := 10 * 1024
/-- `MAX_ACCOUNT_DATA_LEN` (txc/lib.rs:19). -/
def maxAccountDataLen : Nat := 10 * 1024 * 1024
/-- `MAX_ACCOUNT_DATA_GROWTH_PER_TRANSACTION` (txc/lib.rs:23). -/
def maxGrowthPerTx : Int := 2 * 10 * 1024 * 1024
/-- `size_of::<AccountMeta>()`: pubkey, is_signer, is_writable (repr(C)). -/
def accountMetaSize : Nat := 34
/-- Offset of the value in an `Rc<RefCell<T>>`'s allocation (`RcBox`: strong, weak; then
`RefCell`: borrow flag, value). Checked against the host by the differential test. -/
def rcValueOff : BitVec 64 := 24

/-- A 32-byte key from its hex spelling. -/
def keyOfHex (hex : String) : Bytes :=
  (List.range 32).map fun i =>
    let d := fun (c : Char) => if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
    BitVec.ofNat 8 (16 * d (hex.toList.getD (2 * i) '0') + d (hex.toList.getD (2 * i + 1) '0'))

/-- The loaders' program ids. -/
def nativeLoaderId : Bytes := keyOfHex "058784bf148ba4282fb012574888a9f153a07dadf765c0455c9a970380000000"
def bpfLoaderId : Bytes := keyOfHex "02a8f6914e88a16e395ae128948ffa695693376818dd47435221f3c600000000"
def bpfLoaderDeprecatedId : Bytes := keyOfHex "02a8f6914e88a16bbd2395855f6404d9b4f456b7821bb0145749428c00000000"
def bpfLoaderUpgradeableId : Bytes := keyOfHex "02a8f6914e88a1b0e210153ef763ae2b00c2b93d16c124d2c0537a1004800000"

/-! ## Small helpers -/

/-- A `u64` as `BitVec 64`, saturating like `u64::saturating_*` results. -/
def sat (n : Nat) : BitVec 64 := BitVec.ofNat 64 (min n u64Max)

/-- `Pubkey`'s `Display` (base 58). -/
def b58 (k : Bytes) : String := base58 (k.map (·.toNat))

/-- `ic_msg!(invoke_context, …)` of a string. -/
def msg (m : String) : SysM Unit := logMsg (strBytes m)

/-- Store a `u64` little-endian. -/
def writeU64 (addr : BitVec 64) (v : Nat) : SysM Unit := writeMem addr (leBytes 8 v)

/-- A byte as a bool, if it is a valid one. -/
def isBool (b : BitVec 8) : Bool := b.toNat ≤ 1

/-! ## The instruction -/

/-- An `AccountMeta`. -/
structure Meta where
  key : Bytes
  signer : Bool
  writable : Bool
  deriving Inhabited

/-- A translated `Instruction`. -/
structure Ix where
  programId : Bytes
  accounts : List Meta
  data : Bytes

/-- `check_instruction_size` (rt/cpi.rs:129-144). -/
def checkInstructionSize (accounts dataLen : Nat) : SysM Unit :=
  ensure (accounts ≤ maxIxAccounts && dataLen ≤ maxIxData)

/-- The translation charge of an instruction: `data_len / 250 + (accounts × 34) / 250`
(rt/cpi.rs:560-574, 695-709). -/
def ixCost (accounts dataLen : Nat) : Nat :=
  satAdd (dataLen / cpiBytesPerUnit) (satMul accounts accountMetaSize / cpiBytesPerUnit)

/-- `translate_instruction_rust` (rt/cpi.rs:538-601): the `StableInstruction` (80 bytes,
align 8: `accounts` and `data` as `StableVec` (ptr, cap, len), `program_id`), the account
metas (34 bytes, align 1), the data; the size limits; the charge; then each meta's two
flag bytes must be 0 or 1 (`InvalidArgument`). -/
def translateIxRust (addr : BitVec 64) : SysM Ix := do
  let _ ← translateType false addr 80 8
  let accPtr ← readU64 addr
  let accLen := (← readU64 (addr + 16)).toNat
  let dataPtr ← readU64 (addr + 24)
  let dataLen := (← readU64 (addr + 40)).toNat
  let pid ← readMem (addr + 48) 32
  let _ ← translateSlice false accPtr accLen accountMetaSize 1
  let _ ← translateSlice false dataPtr dataLen 1 1
  checkInstructionSize accLen dataLen
  consume (ixCost accLen dataLen)
  let metas ← (List.range accLen).mapM fun i => do
    let a := accPtr + BitVec.ofNat 64 (accountMetaSize * i)
    let bs ← readMem a accountMetaSize
    let s := bs[32]!
    let w := bs[33]!
    ensure (isBool s && isBool w)
    pure ({ key := bs.take 32, signer := s.toNat = 1, writable := w.toNat = 1 } : Meta)
  pure { programId := pid, accounts := metas, data := ← readMem dataPtr dataLen }

/-- `translate_instruction_c` (rt/cpi.rs:676-742): the `SolInstruction` (40 bytes, align
8: program_id_addr, accounts_addr, accounts_len, data_addr, data_len), the program id (32
bytes, align 1), the `SolAccountMeta`s (16 bytes, align 8: pubkey_addr, is_writable,
is_signer), the data; the size limits; the charge; then per meta its flag bytes and its
pubkey (32 bytes, align 1). -/
def translateIxC (addr : BitVec 64) : SysM Ix := do
  let _ ← translateType false addr 40 8
  let pidAddr ← readU64 addr
  let accPtr ← readU64 (addr + 8)
  let accLen := (← readU64 (addr + 16)).toNat
  let dataPtr ← readU64 (addr + 24)
  let dataLen := (← readU64 (addr + 32)).toNat
  let _ ← translateType false pidAddr 32 1
  let pid ← readMem pidAddr 32
  let _ ← translateSlice false accPtr accLen 16 8
  let _ ← translateSlice false dataPtr dataLen 1 1
  checkInstructionSize accLen dataLen
  consume (ixCost accLen dataLen)
  let metas ← (List.range accLen).mapM fun i => do
    let a := accPtr + BitVec.ofNat 64 (16 * i)
    let keyAddr ← readU64 a
    let bs ← readMem (a + 8) 2
    let w := bs[0]!
    let s := bs[1]!
    ensure (isBool s && isBool w)
    let _ ← translateType false keyAddr 32 1
    pure ({ key := ← readMem keyAddr 32, signer := s.toNat = 1, writable := w.toNat = 1 } : Meta)
  pure { programId := pid, accounts := metas, data := ← readMem dataPtr dataLen }

/-! ## Signers -/

/-- `translate_signers` (rt/cpi.rs:631-674): with `len > 0`, the `&[&[&[u8]]]` slice
(`VmSlice`: ptr, len; 16 bytes, align 8), at most 16 signers; per signer its seed slice,
at most 16 seeds (`MaxSeedLengthExceeded`), each seed's bytes, then the program address
(`BadSeeds` on failure), signer by signer. No charge. -/
def translateSigners (programId : Bytes) (addr : BitVec 64) (len : Nat) : SysM (List Bytes) :=
  if len = 0 then pure []
  else do
    let _ ← translateSlice false addr len 16 8
    ensure (len ≤ maxSigners)
    (List.range len).mapM fun j => do
      let sp ← readU64 (addr + BitVec.ofNat 64 (16 * j))
      let sl := (← readU64 (addr + BitVec.ofNat 64 (16 * j + 8))).toNat
      let _ ← translateSlice false sp sl 16 8
      ensure (sl ≤ maxSeeds)
      let seeds ← (List.range sl).mapM fun k => do
        let p ← readU64 (sp + BitVec.ofNat 64 (16 * k))
        let n := (← readU64 (sp + BitVec.ofNat 64 (16 * k + 8))).toNat
        let _ ← translateSlice false p n 1 1
        readMem p n
      match Crypto.createProgramAddress seeds programId with
      | some a => pure a
      | none => sysFail

/-- `check_authorized_program` (rt/cpi.rs:159-187): the loaders cannot be invoked, except
the upgradeable loader's upgrade (3), set-authority (4), set-authority-checked (7, with
`enable_bpf_loader_set_authority_checked_ix`) and close (5) instructions; nor can a
precompile. -/
def checkAuthorized (pid data : Bytes) (precompiles : List Bytes) : SysM Unit :=
  let allowedUpgradeable := match data with
    | b :: _ => b.toNat = 3 || b.toNat = 4 || b.toNat = 7 || b.toNat = 5
    | [] => false
  ensure !(pid == nativeLoaderId || pid == bpfLoaderId || pid == bpfLoaderDeprecatedId ||
    (pid == bpfLoaderUpgradeableId && !allowedUpgradeable) || precompiles.contains pid)

/-! ## Accounts -/

/-- The transaction accounts now. -/
def getAccounts : SysM (List CpiAccount) := fun s =>
  .ok (s.sys.cpi.accounts.getD s.env.cpi.accounts, s)

def setAccounts (as : List CpiAccount) : SysM Unit := fun s =>
  .ok ((), { s with sys := { s.sys with cpi := { s.sys.cpi with accounts := some as } } })

/-- The account at transaction index `t`. -/
def account (t : Nat) : SysM CpiAccount := do
  match (← getAccounts)[t]? with
  | some a => pure a
  | none => sysFail

def setAccount (t : Nat) (a : CpiAccount) : SysM Unit := do
  setAccounts ((← getAccounts).set t a)

/-- Read the data regions with a payload back into their accounts (the caller may have
written them, or grown them through the access-violation handler, since the
serialization or the last CPI). -/
def syncData : SysM Unit := do
  let s ← get
  for r in s.regions do
    if let some t := r.account then
      if let some a := (← getAccounts)[t]? then
        setAccount t { a with data := readBytes s.mem r.start r.len }

/-- `find_index_of_account`: the first transaction account with key `k`. -/
def findAccount (as : List CpiAccount) (k : Bytes) : Option Nat := as.findIdx? (·.key == k)

/-- `get_index_of_account_in_instruction` on the caller: the first caller instruction
account at transaction index `t` (`MissingAccount` without a log otherwise). -/
def callerIndex (t : Nat) : SysM Nat := do
  match (← getEnv).cpi.caller.findIdx? (·.index == t) with
  | some i => pure i
  | none => sysFail

/-- `is_owned_by_current_program`: the caller program owns the account. -/
def ownedByCaller (a : CpiAccount) : SysM Bool := do
  pure (a.owner == (← getEnv).programId)

/-- `Σ lamports - Σ lamports at the start` (`TransactionAccounts::lamports_delta`, which
`set_lamports` keeps). -/
def lamportsDelta : SysM Int := do
  let now ← getAccounts
  let init := (← getEnv).cpi.accounts
  pure ((now.map (·.lamports)).sum - (init.map (·.lamports)).sum : Int)

/-- `resize_delta` (txc/transaction_accounts.rs:295-325): group E's
`sys.input.resizeDelta`. -/
def resizeDelta : SysM Int := fun s => .ok (s.sys.input.resizeDelta, s)

/-- Add to `resize_delta`. -/
def addResizeDelta (d : Int) : SysM Unit := modify fun s =>
  { s with sys := { s.sys with input := { s.sys.input with
      resizeDelta := s.sys.input.resizeDelta + d } } }

/-- `can_data_be_changed` for caller instruction account `ci`. -/
def canChange (ci : Nat) (a : CpiAccount) : SysM Bool := do
  let w := ((← getEnv).cpi.caller[ci]?.map (·.writable)).getD false
  pure (w && (← ownedByCaller a))

/-! ## `prepare_next_cpi_instruction` (rt/invoke_context.rs:349-485) -/

/-- The callee's instruction accounts: every meta's account (`MissingAccount` with "Instruction
references an unknown account" if the key is not in the transaction), a repeated account
taking the union of the flags of all its metas; then, for each first occurrence in order,
its index in the caller (`MissingAccount`), no writable and no signer privilege escalation
(the signer may also be a derived signer); then the program must be a caller instruction
account ("Unknown program"). -/
def prepare (ix : Ix) (signers : List Bytes) : SysM (List CpiIxAccount) := do
  let accts ← getAccounts
  let env ← getEnv
  let ts ← ix.accounts.mapM fun m => do
    match findAccount accts m.key with
    | some t => pure t
    | none =>
      msg s!"Instruction references an unknown account {b58 m.key}"
      sysFail
  -- the flags of every occurrence: the union over the metas of the same account
  let flags := fun t =>
    let ms := (ix.accounts.zip ts).filter (·.2 == t)
    (ms.any (·.1.signer), ms.any (·.1.writable))
  let ias : List CpiIxAccount := ts.map fun t =>
    { index := t, signer := (flags t).1, writable := (flags t).2 }
  for (ia, i) in ias.zipIdx do
    if ts.findIdx? (· == ia.index) == some i then
      let ci ← callerIndex ia.index
      let c := env.cpi.caller[ci]!
      let key := (ix.accounts[i]!).key
      if ia.writable && !c.writable then
        msg s!"{b58 key}'s writable privilege escalated"
        sysFail
      if ia.signer && !(c.signer || signers.contains key) then
        msg s!"{b58 key}'s signer privilege escalated"
        sysFail
  let known := match findAccount accts ix.programId with
    | some t => env.cpi.caller.any (·.index == t)
    | none => false
  if !known then
    msg s!"Unknown program {b58 ix.programId}"
    sysFail
  pure ias

/-! ## Account infos (rt/cpi.rs:901-1106, 216-536) -/

/-- A translated caller account (`CallerAccount`): where its lamports, owner, data
pointer and length field are, and its original data length. -/
structure CallerAccount where
  lamportsAddr : BitVec 64
  ownerAddr : BitVec 64
  dataAddr : BitVec 64
  lenAddr : BitVec 64
  origLen : Nat

/-- One translated account (`TranslatedAccount`). -/
structure Translated where
  callerIdx : Nat
  txIdx : Nat
  ca : CallerAccount
  /-- `update_caller_account_info`: the callee account is writable. -/
  info : Bool
  /-- `update_caller_account_region`. -/
  region : Bool

/-- `check_account_info_pointer` (rt/cpi.rs:109-127). -/
def checkPtr (field : String) (v expected : BitVec 64) : SysM Unit :=
  if v == expected then pure ()
  else do
    msg s!"Invalid account info pointer `{field}': {hexAlt v.toNat} != {hexAlt expected.toNat}"
    sysFail

/-- The common end of both layouts (`get_serialized_data`, rt/cpi.rs:216-270): the length
in the account info may not exceed `original_data_len + MAX_PERMITTED_DATA_INCREASE`
(`InvalidRealloc`); with direct mapping nothing is translated. -/
def checkLen (lenAddr : BitVec 64) (origLen : Nat) : SysM Unit := do
  let len := (← readU64 lenAddr).toNat
  ensure (len ≤ origLen + maxPermittedDataIncrease)

/-- `CallerAccount::from_account_info` (rt/cpi.rs:272-406) for the `AccountInfo` at
`info` (48 bytes: key ptr, lamports `Rc`, data `Rc`, owner ptr, …): the key and owner
pointers must be the serialized ones; the lamports `RefCell` value (at the `Rc` + 24) is
read as a `u64` pointer (it must lie below the input region and equal the serialized
lamports address), which is translated for store, as is the owner; the data `RefCell`
value (below the input region) is a `&[u8]` whose pointer must be the serialized data
address, and whose length field (8 bytes further, also below the input region) is
translated for store without the alignment check. -/
def fromAccountInfo (info : BitVec 64) (m : AccountMeta) : SysM CallerAccount := do
  let keyPtr ← readU64 info
  let lamportsRc ← readU64 (info + 8)
  let dataRc ← readU64 (info + 16)
  let ownerPtr ← readU64 (info + 24)
  checkPtr "key" keyPtr (BitVec.ofNat 64 m.vmKeyAddr)
  checkPtr "owner" ownerPtr (BitVec.ofNat 64 m.vmOwnerAddr)
  let lp := lamportsRc + rcValueOff
  let _ ← translateType false lp 8 8
  let lamportsPtr ← readU64 lp
  ensure (lp < mmInputStart)
  checkPtr "lamports" lamportsPtr (BitVec.ofNat 64 m.vmLamportsAddr)
  let _ ← translateType true lamportsPtr 8 8
  let _ ← translateType true ownerPtr 32 1
  let dp := dataRc + rcValueOff
  ensure (dp < mmInputStart)
  let _ ← translateType false dp 16 8
  let dataPtr ← readU64 dp
  checkPtr "data" dataPtr (BitVec.ofNat 64 m.vmDataAddr)
  let lenAddr := sat (dp.toNat + 8)
  ensure (lenAddr < mmInputStart)
  let _ ← translateType true lenAddr 8 1
  checkLen lenAddr m.originalDataLen
  pure { lamportsAddr := lamportsPtr, ownerAddr := ownerPtr, dataAddr := dataPtr, lenAddr,
         origLen := m.originalDataLen }

/-- `CallerAccount::from_sol_account_info` (rt/cpi.rs:408-536) for the `SolAccountInfo` at
`info` (56 bytes: key_addr, lamports_addr, data_len, data_addr, owner_addr, …): the four
pointers must be the serialized ones (key, owner, lamports, data in that order); lamports
and owner are translated for store; the `data_len` field (below the input region) is
translated for store without the alignment check. -/
def fromSolAccountInfo (info : BitVec 64) (m : AccountMeta) : SysM CallerAccount := do
  let keyAddr ← readU64 info
  let lamportsAddr ← readU64 (info + 8)
  let dataAddr ← readU64 (info + 24)
  let ownerAddr ← readU64 (info + 32)
  checkPtr "key" keyAddr (BitVec.ofNat 64 m.vmKeyAddr)
  checkPtr "owner" ownerAddr (BitVec.ofNat 64 m.vmOwnerAddr)
  checkPtr "lamports" lamportsAddr (BitVec.ofNat 64 m.vmLamportsAddr)
  checkPtr "data" dataAddr (BitVec.ofNat 64 m.vmDataAddr)
  let _ ← translateType true lamportsAddr 8 8
  let _ ← translateType true ownerAddr 32 1
  let lenAddr := sat (info.toNat + 16)
  ensure (lenAddr < mmInputStart)
  let _ ← translateType true lenAddr 8 1
  checkLen lenAddr m.originalDataLen
  pure { lamportsAddr, ownerAddr, dataAddr, lenAddr, origLen := m.originalDataLen }

/-- The two C/Rust ABIs. -/
inductive Abi
  | c
  | rust

def Abi.infoSize : Abi → Nat
  | .c => 56
  | .rust => 48

/-- `translate_account_infos` and `translate_accounts_common` (rt/cpi.rs:901-1106): the
account info slice must end below the input region (`InvalidPointer`), translates, holds at
most 255 infos; charge `len × 80 / 250`; translate every info's key (32 bytes). Then for
each callee account that is not a repeat: an executable account is charged
`data_len / 250` and skipped; otherwise the first info with its key is translated
(`MissingAccount` with "Instruction references an unknown account" if none, "Internal
error: index mismatch" without serialized metadata) and its length field's value is
charged `/ 250`. -/
def translateAccounts (abi : Abi) (addr : BitVec 64) (len : Nat) (callee : List CpiIxAccount) :
    SysM (List Translated) := do
  let size := abi.infoSize
  ensure (satAdd addr.toNat (satMul len size) < mmInputStart.toNat)
  let _ ← translateSlice false addr len size 8
  ensure (len ≤ maxAccountInfos)
  consume (satMul len accountInfoByteSize / cpiBytesPerUnit)
  let keys ← (List.range len).mapM fun k => do
    let kp ← readU64 (addr + BitVec.ofNat 64 (size * k))
    let _ ← translateType false kp 32 1
    readMem kp 32
  let env ← getEnv
  let mut out : List Translated := []
  for (ia, j) in callee.zipIdx do
    if callee.findIdx? (·.index == ia.index) != some j then continue
    let ci ← callerIndex ia.index
    let a ← account ia.index
    if a.executable then
      consume (a.data.length / cpiBytesPerUnit)
    else
      match keys.findIdx? (· == a.key) with
      | none =>
        msg s!"Instruction references an unknown account {b58 a.key}"
        sysFail
      | some p =>
        let m ← match env.input.metas[ci]? with
          | some m => pure m
          | none => do
            msg s!"Internal error: index mismatch for account {b58 a.key}"
            sysFail
        let info := sat (addr.toNat + p * size)
        let ca ← match abi with
          | .rust => fromAccountInfo info m
          | .c => fromSolAccountInfo info m
        consume ((← readU64 ca.lenAddr).toNat / cpiBytesPerUnit)
        out := out ++ [{ callerIdx := ci, txIdx := ia.index, ca, info := ia.writable,
                         region := true }]
  pure out

/-! ## `update_callee_account` (rt/cpi.rs:1108-1177) and `BorrowedInstructionAccount` -/

/-- `set_lamports` (txc/instruction_accounts.rs:120-142) through caller account `ci`. -/
def setLamports (ci t v : Nat) : SysM Unit := do
  let a ← account t
  ensure ((← ownedByCaller a) || v ≥ a.lamports)
  ensure (((← getEnv).cpi.caller[ci]?.map (·.writable)).getD false)
  setAccount t { a with lamports := v }

/-- `set_data_length` (txc/instruction_accounts.rs:197-207): `can_data_be_resized` (at most
`MAX_ACCOUNT_DATA_LEN`, the transaction's growth at most
`MAX_ACCOUNT_DATA_GROWTH_PER_TRANSACTION`, then `can_data_be_changed`); zero-filled. -/
def setDataLength (ci t n : Nat) : SysM Unit := do
  let a ← account t
  ensure (n ≤ maxAccountDataLen)
  ensure ((← resizeDelta) + ((n : Int) - a.data.length) ≤ maxGrowthPerTx)
  ensure (← canChange ci a)
  if a.data.length ≠ n then
    addResizeDelta ((n : Int) - a.data.length)
    setAccount t { a with data := a.data.take n ++ List.replicate (n - a.data.length) 0 }

/-- `set_owner` (txc/instruction_accounts.rs:91-112): owned by the caller program, writable,
data all zero. -/
def setOwner (ci t : Nat) (o : Bytes) : SysM Unit := do
  let a ← account t
  ensure (← ownedByCaller a)
  ensure (((← getEnv).cpi.caller[ci]?.map (·.writable)).getD false)
  ensure (a.data.all (·.toNat = 0))
  setAccount t { a with owner := o }

/-- `update_callee_account` with direct mapping: the caller's lamports, then the length
in the account info (`set_data_length`), then the owner; a length or owner change makes the
caller's data region be replaced after the call. -/
def updateCallee (ta : Translated) : SysM Translated := do
  let a ← account ta.txIdx
  let lamports := (← readU64 ta.ca.lamportsAddr).toNat
  if a.lamports ≠ lamports then setLamports ta.callerIdx ta.txIdx lamports
  let post := (← readU64 ta.ca.lenAddr).toNat
  let mut must := false
  if (← account ta.txIdx).data.length ≠ post then
    setDataLength ta.callerIdx ta.txIdx post
    must := true
  let owner ← readMem ta.ca.ownerAddr 32
  if (← account ta.txIdx).owner ≠ owner then
    setOwner ta.callerIdx ta.txIdx owner
    must := true
  pure { ta with region := ta.info || must }

/-! ## `process_instruction` (rt/invoke_context.rs:603-616) -/

/-- `InvokeContext::push` and `TransactionContext::push` (rt/invoke_context.rs:275-306,
txc/transaction.rs:407-459): no reentrancy (a program already on the stack may only call
itself), balanced lamports, room in the trace, the nesting depth, then the instructions
sysvar if the transaction has it (`storeCurrentIndex`: owner and length checks, the
current top-level index into its last two bytes). The top-level push already stored that
index and a program can change neither the sysvar's owner, length nor data, so this
write never changes the data. -/
def push (pid : Bytes) : SysM Unit := do
  let env ← getEnv
  let stack := env.cpi.stack
  ensure !(stack.contains pid && stack.getLast? != some pid)
  ensure ((← lamportsDelta) == 0)
  let s ← get
  ensure (env.cpi.traceCalled + s.sys.cpi.pushed < env.cpi.traceCapacity)
  set { s with sys := { s.sys with cpi := { s.sys.cpi with pushed := s.sys.cpi.pushed + 1 } } }
  ensure (env.stackHeight < env.cpi.stackCapacity)
  let accts ← getAccounts
  match accts.findIdx? (·.key == instructionsSysvarId) with
  | none => pure ()
  | some i =>
    let a := accts.getD i default
    match storeCurrentIndex a.owner a.data (env.runtime.nextTopLevel - 1) with
    | .error _ => sysFail
    | .ok d => if d != a.data then setAccounts (accts.set i { a with data := d })

/-- The callee (`process_executable_chain`), from the oracle: check that it saw what the
caller side computed (otherwise `unmodelled`), then replay its logs, compute units and
return data, fail if it failed, and take its accounts. -/
def callee (pid : Bytes) (ias : List CpiIxAccount) (data : Bytes) : SysM Unit := do
  let s ← get
  let env := s.env
  let k := s.sys.cpi.calls
  set { s with sys := { s.sys with cpi := { s.sys.cpi with calls := k + 1 } } }
  let some r := env.cpi.callees[k]? | unmodelled
  let accts ← getAccounts
  if !(r.program == pid && r.height == env.stackHeight + 1 && r.accounts == ias &&
      r.data == data && r.pre == accts) then unmodelled
  for m in r.logs do logMsg m
  modify fun s => { s with cu := s.cu - r.consumed, returnData := r.returnData,
                           sys := { s.sys with returnProgram := r.returnProgram } }
  ensure r.ok
  -- every length change of the callee went through `update_accounts_resize_delta`
  addResizeDelta ((r.post.map (·.data.length)).sum - (r.pre.map (·.data.length)).sum : Int)
  setAccounts r.post

/-- `TransactionContext::pop` (txc/transaction.rs:461-486): the lamports must balance. -/
def pop : SysM Unit := do
  ensure ((← lamportsDelta) == 0)

/-! ## The write-back (rt/cpi.rs:1179-1329) -/

/-- `update_caller_account` with direct mapping: the account's lamports and owner into the
caller's memory; a length above `original + MAX_PERMITTED_DATA_INCREASE` fails
(`InvalidRealloc`, logged); a changed length goes into the account info and into the
serialized length (8 bytes before the data, translated for store). -/
def updateCaller (ta : Translated) : SysM Unit := do
  let a ← account ta.txIdx
  writeU64 ta.ca.lamportsAddr a.lamports
  writeMem ta.ca.ownerAddr a.owner
  let prev := (← readU64 ta.ca.lenAddr).toNat
  let post := a.data.length
  if post > ta.ca.origLen + maxPermittedDataIncrease then
    msg s!"Account data size realloc limited to {maxPermittedDataIncrease} in inner instructions"
    sysFail
  if prev ≠ post then
    writeU64 ta.ca.lenAddr post
    let sl := BitVec.ofNat 64 (ta.ca.dataAddr.toNat - 8)
    let _ ← translateType true sl 8 8
    writeU64 sl post

/-- `update_caller_account_region` with direct mapping: the region holding the data
address (`MissingAccount` if none) is replaced by one on the account's buffer, at the same
start, of the data's length, writable iff the caller may change the data; it may not
reach the next region (`InvalidMemoryRegion`). -/
def updateRegion (ta : Translated) : SysM Unit := do
  let s ← get
  let some r := findRegion s.regions ta.ca.dataAddr | sysFail
  let a ← account ta.txIdx
  let w ← canChange ta.callerIdx a
  let next := (s.regions.filter (·.start > r.start)).foldl (fun m r' => min m r'.start.toNat)
    (u64Max + 1)
  ensure (r.start.toNat + a.data.length ≤ next)
  let r' : Region :=
    { r with len := a.data.length, writable := w,
             hostOff := if a.data.isEmpty then r.hostOff else 0,
             account := if w then some ta.txIdx else none }
  set { s with regions := replaceRegion s.regions r r',
               mem := writeBytes s.mem r.start a.data }

/-! ## `cpi_common` (rt/cpi.rs:773-892) -/

/-- The syscall: charge `invoke_units`; translate the instruction; derive the signers;
authorize the program; prepare the callee instruction; translate the account infos;
update the callee's accounts; push, call, pop; write the writable accounts back; replace
the data regions; return 0. -/
def invoke (abi : Abi) : SysM Unit := do
  let ixAddr ← arg 1
  let infosAddr ← arg 2
  let infosLen := (← arg 3).toNat
  let seedsAddr ← arg 4
  let seedsLen := (← arg 5).toNat
  consume invokeUnits
  syncData
  let ix ← match abi with
    | .rust => translateIxRust ixAddr
    | .c => translateIxC ixAddr
  let env ← getEnv
  let signers ← translateSigners env.programId seedsAddr seedsLen
  checkAuthorized ix.programId ix.data env.cpi.precompiles
  let ias ← prepare ix signers
  let tas ← translateAccounts abi infosAddr infosLen ias
  let tas ← tas.mapM updateCallee
  push ix.programId
  callee ix.programId ias ix.data
  pop
  for ta in tas do
    if ta.info then updateCaller ta
  for ta in tas do
    if ta.region then updateRegion ta
  ret 0

/-- What a call may write in the case's memory (`sbpf-run`): every writable region below
the input region (the input regions' final state is compared separately,
`Sbpf/Run/Cpi.lean`). -/
def writes (s : State) : List (Nat × Nat) :=
  (s.regions.filter fun r => r.writable && r.start < mmInputStart).map
    fun r => (r.start.toNat, r.len)

/-- `sol_invoke_signed_c`. -/
def invokeSignedC : SyscallImpl := { exec := invoke .c, writes }

/-- `sol_invoke_signed_rust`. -/
def invokeSignedRust : SyscallImpl := { exec := invoke .rust, writes }

end Sbpf.Cpi
