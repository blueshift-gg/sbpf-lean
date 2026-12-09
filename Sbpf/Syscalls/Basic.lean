import Sbpf.Memory

/-!
# Syscalls: registry, execution monad, translation helpers

Shared by every syscall group (`Sbpf/Syscalls/<Group>.lean`); `Sbpf/Syscalls.lean`
dispatches. Sources: `solana-syscalls` 4.3.0 (`sys/`), `solana-program-runtime` 4.3.0
(`rt/`), `solana-sbpf` 0.23.0 (`sbpf/`). The note is `docs/sbpf-v3-semantics.md` (§6).

## Registry

A syscall is reached through `call imm` with `src = 0` and `imm` = the murmur3-32 hash of
its name (note §6.1). The loader (`create_program_runtime_environment` with
`SVMFeatureSet::all_enabled()` and `reject_deployment_of_broken_elfs = false`,
sys/lib.rs:313-556) registers the 42 syscalls of `Syscall`; `sol_get_fees_sysvar` is not
registered (`disable_fees_sysvar` is on), so its hash is unknown like any other. The
table is checked against the names in `Sbpf/Test/Syscalls.lean` (by `decide`) and
against the real loader's registry by the differential test.

## Execution: `SysM`

A syscall body is a `SysM Unit`: a state transformer that may fail. A failure is either
`SysErr.fail t`, the VM's `SyscallError`, with `t` the state **at the failure point**, or
`SysErr.unmodelled` (a registered syscall the model does not cover yet). Of `t` only
what survives a failed instruction is observable: the meter (several syscalls charge in
stages, and a `SyscallError` does not deplete the meter, note §5.4) and the log; the
runtime discards memory and return data.

* `consume n` is `ComputeMeter::consume_checked` (rt/invoke_context.rs:200-209): with
  fewer than `n` units left the meter drops to 0 and the syscall fails; otherwise `n` is
  subtracted (reaching 0 is fine).
* `sysFail` fails with the meter as it is (every other `SyscallError`).
* The translation helpers mirror rt/memory.rs and the `translate_mut!` macro
  (sys/lib.rs:658-713); see their docs.
-/


namespace Sbpf

/-! ## murmur3-32 (`ebpf::hash_symbol_name`, sbpf/ebpf.rs:697-701) -/

private def rotl32 (x : UInt32) (r : UInt32) : UInt32 := (x <<< r) ||| (x >>> (32 - r))

private def mixK (k : UInt32) : UInt32 := rotl32 (k * 0xcc9e2d51) 15 * 0x1b873593

/-- murmur3_32 with seed 0, as `hash32::Murmur3Hasher` computes it over the bytes of a
symbol name. -/
def murmur3 (bs : List UInt8) : UInt32 :=
  let word := fun (c : List UInt8) =>
    c.foldr (fun b (acc : UInt32) => (acc <<< 8) ||| b.toUInt32) 0
  let rec body (h : UInt32) : List UInt8 → UInt32 × List UInt8
    | a :: b :: c :: d :: rest =>
      body (rotl32 (h ^^^ mixK (word [a, b, c, d])) 13 * 5 + 0xe6546b64) rest
    | tail => (h, tail)
  let (h, tail) := body 0 bs
  let h := if tail.isEmpty then h else h ^^^ mixK (word tail)
  let h := h ^^^ bs.length.toUInt32
  let h := (h ^^^ (h >>> 16)) * 0x85ebca6b
  let h := (h ^^^ (h >>> 13)) * 0xc2b2ae35
  h ^^^ (h >>> 16)

/-- The hash of a syscall name. -/
def syscallHash (name : String) : UInt32 := murmur3 name.toUTF8.toList

/-! ## The registered syscalls -/

/-- The 42 syscalls the loader registers (sys/lib.rs:364-556), grouped by the file that
models them. -/
inductive Syscall
  -- Memory (`Sbpf/Syscalls/Mem.lean`)
  | memcpy
  | memmove
  | memset
  | memcmp
  | remainingCu
  | setReturnData
  -- Runtime: abort, panic, logging, return data, stack height, allocator, sysvars, epoch stake, sibling instructions (group A: `Log.lean`, `Runtime.lean`, `Sysvar.lean`)
  | abort
  | panic
  | log
  | log64
  | logPubkey
  | logComputeUnits
  | logData
  | getReturnData
  | getStackHeight
  | allocFree
  | getClockSysvar
  | getEpochScheduleSysvar
  | getRentSysvar
  | getLastRestartSlot
  | getEpochRewardsSysvar
  | getSysvar
  | getEpochStake
  | getProcessedSiblingInstruction
  -- Hashes and program-derived addresses (group B: `Hash.lean`, `Pda.lean`)
  | sha256
  | keccak256
  | blake3
  | sha512
  | createProgramAddress
  | tryFindProgramAddress
  -- Curves and big integers (group C: `Curve.lean`)
  | secp256k1Recover
  | curveValidatePoint
  | curveGroupOp
  | curveMultiscalarMul
  | curveDecompress
  | curvePairingMap
  | altBn128GroupOp
  | altBn128Compression
  | bigModExp
  | poseidon
  -- Cross-program invocation (group D: `Cpi.lean`)
  | invokeSignedC
  | invokeSignedRust
  deriving DecidableEq, Repr, Inhabited

def Syscall.name : Syscall → String
  | .memcpy => "sol_memcpy_"
  | .memmove => "sol_memmove_"
  | .memset => "sol_memset_"
  | .memcmp => "sol_memcmp_"
  | .remainingCu => "sol_remaining_compute_units"
  | .setReturnData => "sol_set_return_data"
  | .abort => "abort"
  | .panic => "sol_panic_"
  | .log => "sol_log_"
  | .log64 => "sol_log_64_"
  | .logPubkey => "sol_log_pubkey"
  | .logComputeUnits => "sol_log_compute_units_"
  | .logData => "sol_log_data"
  | .getReturnData => "sol_get_return_data"
  | .getStackHeight => "sol_get_stack_height"
  | .allocFree => "sol_alloc_free_"
  | .getClockSysvar => "sol_get_clock_sysvar"
  | .getEpochScheduleSysvar => "sol_get_epoch_schedule_sysvar"
  | .getRentSysvar => "sol_get_rent_sysvar"
  | .getLastRestartSlot => "sol_get_last_restart_slot"
  | .getEpochRewardsSysvar => "sol_get_epoch_rewards_sysvar"
  | .getSysvar => "sol_get_sysvar"
  | .getEpochStake => "sol_get_epoch_stake"
  | .getProcessedSiblingInstruction => "sol_get_processed_sibling_instruction"
  | .sha256 => "sol_sha256"
  | .keccak256 => "sol_keccak256"
  | .blake3 => "sol_blake3"
  | .sha512 => "sol_sha512"
  | .createProgramAddress => "sol_create_program_address"
  | .tryFindProgramAddress => "sol_try_find_program_address"
  | .secp256k1Recover => "sol_secp256k1_recover"
  | .curveValidatePoint => "sol_curve_validate_point"
  | .curveGroupOp => "sol_curve_group_op"
  | .curveMultiscalarMul => "sol_curve_multiscalar_mul"
  | .curveDecompress => "sol_curve_decompress"
  | .curvePairingMap => "sol_curve_pairing_map"
  | .altBn128GroupOp => "sol_alt_bn128_group_op"
  | .altBn128Compression => "sol_alt_bn128_compression"
  | .bigModExp => "sol_big_mod_exp"
  | .poseidon => "sol_poseidon"
  | .invokeSignedC => "sol_invoke_signed_c"
  | .invokeSignedRust => "sol_invoke_signed_rust"

def Syscall.all : List Syscall :=
  [.memcpy, .memmove, .memset, .memcmp, .remainingCu, .setReturnData, .abort, .panic, .log, .log64, .logPubkey, .logComputeUnits, .logData, .getReturnData, .getStackHeight, .allocFree, .getClockSysvar, .getEpochScheduleSysvar, .getRentSysvar, .getLastRestartSlot, .getEpochRewardsSysvar, .getSysvar, .getEpochStake, .getProcessedSiblingInstruction, .sha256, .keccak256, .blake3, .sha512, .createProgramAddress, .tryFindProgramAddress, .secp256k1Recover, .curveValidatePoint, .curveGroupOp, .curveMultiscalarMul, .curveDecompress, .curvePairingMap, .altBn128GroupOp, .altBn128Compression, .bigModExp, .poseidon, .invokeSignedC, .invokeSignedRust]

/-- The registry outside the six memory syscalls (see `syscallOfHash`). -/
def syscallOfHashOther (h : UInt32) : Option Syscall :=
  if h = 0xb6fc1a11 then some .abort
  else if h = 0x686093bb then some .panic
  else if h = 0x207559bd then some .log
  else if h = 0x5c2a3178 then some .log64
  else if h = 0x7ef088ca then some .logPubkey
  else if h = 0x52ba5096 then some .logComputeUnits
  else if h = 0x7317b434 then some .logData
  else if h = 0x5d2245e4 then some .getReturnData
  else if h = 0x85532d94 then some .getStackHeight
  else if h = 0x83f00e8f then some .allocFree
  else if h = 0xd56b5fe9 then some .getClockSysvar
  else if h = 0x23a29a61 then some .getEpochScheduleSysvar
  else if h = 0xbf7188f6 then some .getRentSysvar
  else if h = 0x188a0031 then some .getLastRestartSlot
  else if h = 0xfdba2b3b then some .getEpochRewardsSysvar
  else if h = 0x13c1b505 then some .getSysvar
  else if h = 0x5be92f4a then some .getEpochStake
  else if h = 0xadb8efc8 then some .getProcessedSiblingInstruction
  else if h = 0x11f49d86 then some .sha256
  else if h = 0xd7793abb then some .keccak256
  else if h = 0x174c5122 then some .blake3
  else if h = 0x9229cdcc then some .sha512
  else if h = 0x9377323c then some .createProgramAddress
  else if h = 0x48504a38 then some .tryFindProgramAddress
  else if h = 0x17e40350 then some .secp256k1Recover
  else if h = 0xaa2607ca then some .curveValidatePoint
  else if h = 0xdd1c41a6 then some .curveGroupOp
  else if h = 0x60a40880 then some .curveMultiscalarMul
  else if h = 0x080c98b0 then some .curveDecompress
  else if h = 0xf111a47e then some .curvePairingMap
  else if h = 0xae0c318b then some .altBn128GroupOp
  else if h = 0x334fd5ed then some .altBn128Compression
  else if h = 0x780e4c15 then some .bigModExp
  else if h = 0xc4947c21 then some .poseidon
  else if h = 0xa22b9c85 then some .invokeSignedC
  else if h = 0xd7449092 then some .invokeSignedRust
  else none

/-- The registry: `imm as u32` ↦ syscall. The literals are the murmur3 hashes of the
names (checked in `Sbpf/Test/Syscalls.lean`). The six syscalls the builtins use come
first and the rest is a separate definition, so that the VC generator's `simp`, which
unfolds only `syscallOfHash`, resolves a call to one of the six in a few steps. -/
def syscallOfHash (h : UInt32) : Option Syscall :=
  if h = 0x717cc4a3 then some .memcpy
  else if h = 0x434371f8 then some .memmove
  else if h = 0x3770fb22 then some .memset
  else if h = 0x5fdcde31 then some .memcmp
  else if h = 0xedef5aee then some .remainingCu
  else if h = 0xa226d3eb then some .setReturnData
  else syscallOfHashOther h

/-! ## Cost constants (rt/execution_budget.rs:205-262) -/

def syscallBaseCost : Nat := 100
def memOpBaseCost : Nat := 10
def cpiBytesPerUnit : Nat := 250
def sysvarBaseCost : Nat := 100
def log64Units : Nat := 100
def logPubkeyUnits : Nat := 100
/-- `MAX_RETURN_DATA` (cpi/lib.rs:330). -/
def maxReturnData : Nat := 1024

/-- `u64::MAX`. -/
def u64Max : Nat := 2 ^ 64 - 1
/-- `isize::MAX` on the 64-bit host. -/
def isizeMax : Nat := 2 ^ 63 - 1
/-- `u64::saturating_add`. -/
def satAdd (a b : Nat) : Nat := min (a + b) u64Max
/-- `u64::saturating_mul`. -/
def satMul (a b : Nat) : Nat := min (a * b) u64Max

/-! ## The syscall monad -/

/-- Why a syscall stopped (see the module doc). -/
inductive SysErr
  /-- `SyscallError`, with the state at that point. -/
  | fail (s : State)
  /-- A registered syscall the model does not cover yet. -/
  | unmodelled

/-- A syscall body: `State → Except SysErr (α × State)`. -/
abbrev SysM := StateT State (Except SysErr)

/-- `SyscallError` with the state as it is. -/
def sysFail {α : Type} : SysM α := fun s => .error (.fail s)

/-- Fail as `SysErr.unmodelled`. -/
def unmodelled {α : Type} : SysM α := fun _ => .error .unmodelled

/-- `consume_checked(n)` (see the module doc). -/
def consume (n : Nat) : SysM Unit := fun s =>
  if s.cu < n then .error (.fail { s with cu := 0 }) else .ok ((), { s with cu := s.cu - n })

/-- Argument register `r1..r5`. -/
def arg (k : Fin 16) : SysM (BitVec 64) := fun s => .ok (s.reg k, s)

/-- Set `r0`, the syscall's result. -/
def ret (v : BitVec 64) : SysM Unit := fun s => .ok ((), s.setReg 0 v)

/-- The environment. -/
def getEnv : SysM Env := fun s => .ok (s.env, s)

/-- The meter (`get_remaining()`). -/
def remaining : SysM Nat := fun s => .ok (s.cu, s)

/-- Fail unless `b`. -/
def ensure (b : Bool) : SysM Unit := if b then pure () else sysFail

/-! ## Memory translation (rt/memory.rs; sys/lib.rs:563-713)

Every syscall translation goes through `MemoryMapping::map` (`Sbpf.translate`), whose
failure is a `SyscallError`. On top of it:

* `translateType store addr size align` (`translate_type_inner!`): map `size` bytes,
  then, as `check_aligned` is true for programs not owned by the deprecated loader
  (rt/invoke_context.rs:800-810; Mollusk and the difftest use the upgradeable loader),
  the **host** address must be a multiple of `align`: `Region.hostAligned`.
* `translateSlice store addr count size align` (`translate_slice_inner!`): a slice of
  `count` elements of `size` bytes. `count = 0` is never translated (any address).
  Otherwise the byte length `count * size` (saturating) above `isize::MAX` fails
  (`InvalidLength`), then as `translateType` with that length.
* `translateMut refs` (`translate_mut!`): first *touch* every reference for store, in
  order (`map_with_access_violation_handler`, `touchAccess`: `map`, then for an account
  data region the handler that may grow it; an empty slice is not touched), then translate each one for store
  with the alignment check, in order, then fail (`CopyOverlapping`) if two of the host
  ranges overlap (`is_nonoverlapping`, sys/mem_ops.rs:13-24). Distinct regions are
  distinct host buffers and an empty slice is a dangling pointer of length 0, so two
  references overlap iff both are non-empty, in the same region, and their VM ranges
  overlap.

All failures in one syscall between two charges have the same outcome (`SyscallError`
with the same meter), so only *which* inputs fail matters, not which check fires first;
the helpers still check in source order.
-/

/-- Is `addr` (in region `r`) a multiple of `align` on the host? -/
def Region.hostAligned (r : Region) (addr : BitVec 64) (align : Nat) : Bool :=
  (r.hostOff + (addr - r.start).toNat) % align == 0

/-- `MemoryMapping::map(access, addr, n)`. -/
def mapAccess (store : Bool) (addr : BitVec 64) (n : Nat) : SysM Region := fun s =>
  match translate s.regions store addr n with
  | .ok r => .ok (r, s)
  | .error _ => .error (.fail s)

/-- `translate_type_inner!` (rt/memory.rs:27-57). -/
def translateType (store : Bool) (addr : BitVec 64) (size align : Nat) : SysM Region := do
  let r ← mapAccess store addr size
  if r.hostAligned addr align then pure r else sysFail

/-- `translate_slice_inner!` (rt/memory.rs:59-124): `none` for an empty slice. -/
def translateSlice (store : Bool) (addr : BitVec 64) (count size align : Nat) :
    SysM (Option Region) :=
  if count = 0 then pure none
  else if satMul count size > isizeMax then sysFail
  else some <$> translateType store addr (satMul count size) align

/-- One reference of a `translate_mut!` (sys/lib.rs:658-713): `&mut T` (`slice = false`,
`count = 1`) or `&mut [T]` with `count` elements; `size`/`align` are `T`'s. -/
structure MutRef where
  addr : BitVec 64
  count : Nat
  size : Nat
  align : Nat
  slice : Bool

/-- `&mut T` at `addr`. -/
def MutRef.type (addr : BitVec 64) (size align : Nat) : MutRef :=
  { addr, count := 1, size, align, slice := false }

/-- `&mut [T]` of `count` elements at `addr`. -/
def MutRef.slc (addr : BitVec 64) (count size align : Nat) : MutRef :=
  { addr, count, size, align, slice := true }

/-- `map_with_access_violation_handler(Store, addr, n)`: `map`, and if that fails the
access-violation handler (`Sbpf.accountGrow`), which may grow an account's data region
so that the access fits (note §4.5.4). -/
def touchAccess (addr : BitVec 64) (n : Nat) : SysM Unit := fun s =>
  match translate s.regions true addr n with
  | .ok _ => .ok ((), s)
  | .error _ =>
    match accountGrow s addr n with
    | some s' => if (translate s'.regions true addr n).toBool then .ok ((), s') else .error (.fail s)
    | none => .error (.fail s)

/-- `touch_type_mut` / `touch_slice_mut` (sys/lib.rs:631-656). -/
def MutRef.touch (m : MutRef) : SysM Unit :=
  if m.slice && m.count == 0 then pure ()
  else touchAccess m.addr (satMul m.count m.size)

/-- The translation of one reference: its region and VM range, `none` for an empty
slice. -/
def MutRef.translate (m : MutRef) : SysM (Option (Region × BitVec 64 × Nat)) :=
  if m.slice then do
    let r ← translateSlice true m.addr m.count m.size m.align
    pure (r.map fun r => (r, m.addr, m.count * m.size))
  else do
    let r ← translateType true m.addr m.size m.align
    pure (some (r, m.addr, m.size))

/-- Do two translated references overlap on the host (see the section doc)? -/
def hostOverlap : Option (Region × BitVec 64 × Nat) → Option (Region × BitVec 64 × Nat) → Bool
  | some (r, a, n), some (r', b, k) =>
    r.start == r'.start &&
      !(if a > b then (a - b).toNat ≥ k else (b - a).toNat ≥ n)
  | _, _ => false

/-- Does any pair of the list overlap? -/
def anyOverlap : List (Option (Region × BitVec 64 × Nat)) → Bool
  | [] => false
  | h :: t => t.any (hostOverlap h) || anyOverlap t

/-- `translate_mut!` (see the section doc). -/
def translateMut (ms : List MutRef) : SysM Unit := do
  ms.forM MutRef.touch
  let hs ← ms.mapM MutRef.translate
  if anyOverlap hs then sysFail else pure ()

/-! ## Reading and writing memory -/

/-- The `n` bytes at `addr`. -/
def readMem (addr : BitVec 64) (n : Nat) : SysM Bytes := fun s => .ok (readBytes s.mem addr n, s)

/-- The little-endian `u64` at `addr`. -/
def readU64 (addr : BitVec 64) : SysM (BitVec 64) := fun s => .ok (readLE s.mem addr 8, s)

/-- Store `bs` at `addr`. -/
def writeMem (addr : BitVec 64) (bs : Bytes) : SysM Unit := fun s =>
  .ok ((), { s with mem := writeBytes s.mem addr bs })

/-! ## Byte strings -/

/-- The UTF-8 bytes of a string. -/
def strBytes (s : String) : Bytes := s.toUTF8.toList.map (·.toBitVec)

/-- The `n`-byte little-endian encoding of `v`. -/
def leBytes (n v : Nat) : Bytes := (List.range n).map fun i => BitVec.ofNat 8 (v / 256 ^ i)

/-- The little-endian value of a byte string. -/
def leNat (bs : Bytes) : Nat := bs.foldr (fun b acc => b.toNat + 256 * acc) 0

/-! ## The log collector (svm-log-collector/src/lib.rs:28-44) -/

/-- `LogCollector::log(m)` with byte limit `limit`: a message that would bring the
bytes written to the limit or beyond is dropped, and the first such drop records
"Log truncated" (which does not count against the limit). -/
def Log.push (limit : Option Nat) (l : Log) (m : Bytes) : Log :=
  match limit with
  | none => { l with msgs := l.msgs ++ [m] }
  | some lim =>
    let b := l.bytes + m.length
    if b ≥ lim then
      if l.truncated then l
      else { l with truncated := true, msgs := l.msgs ++ [strBytes "Log truncated"] }
    else { l with bytes := b, msgs := l.msgs ++ [m] }

/-- `ic_logger_msg!(collector, m)`. -/
def logMsg (m : Bytes) : SysM Unit := fun s =>
  .ok ((), { s with log := s.log.push s.env.logLimit m })

/-! ## Implementations -/

/-- A syscall's model: its body, and for `sbpf-run` (`Sbpf/Main.lean`) the memory
ranges `(start, length)` a successful call from state `s` may write (an
over-approximation; the runner reports those bytes and the differential test checks
that they cover every byte the VM changed). -/
structure SyscallImpl where
  exec : SysM Unit
  writes : State → List (Nat × Nat) := fun _ => []

/-- A syscall the model does not cover yet. -/
def SyscallImpl.unmodelled : SyscallImpl := { exec := Sbpf.unmodelled }

end Sbpf
