import Sbpf.Syscalls.Hash

/-!
# The program-derived-address syscalls (group B)

`sol_create_program_address` and `sol_try_find_program_address` (sys/lib.rs:795-910).
A program address is `sha256(seed₀ ‖ … ‖ seedₖ ‖ program_id ‖ "ProgramDerivedAddress")`
(`Address::create_program_address`, solana-address 2.7.0 src/syscalls.rs:392-423,
off-chain branch), rejected when the digest is the encoding of a point on the ed25519
curve (`bytes_are_curve_point`, solana-address src/lib.rs:188-199:
`CompressedEdwardsY::decompress().is_some()`, curve25519-dalek 4.1.3). The curve check
is implemented concretely below (`onCurve`). Note §6.16.
-/

namespace Sbpf

namespace Crypto

/-! ## The ed25519 decompression test (curve25519-dalek 4.1.3) -/

/-- `p = 2^255 - 19`. -/
def p25519 : Nat := 2 ^ 255 - 19

/-- `d = -121665/121666 mod p` (`constants::EDWARDS_D`). -/
def edwardsD : Nat := 37095705934669439343138083508754565189542113879843219016388785533085940283555

/-- `b ^ e mod m` by square-and-multiply over the `fuel` low bits of `e`. -/
def powMod (b e m : Nat) : Nat :=
  go (Nat.log2 e + 1) (b % m) e 1
where
  go : Nat → Nat → Nat → Nat → Nat
    | 0, _, _, acc => acc
    | fuel + 1, b, e, acc =>
      if e = 0 then acc
      else go fuel (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc)

/-- `CompressedEdwardsY(bytes).decompress().is_some()` (edwards.rs:194-220,
field.rs:243-289). `FieldElement::from_bytes` ignores bit 255 (the sign bit) and does
not reduce, so `y` is the low 255 bits taken mod `p` (a non-canonical `y ≥ p` is
accepted). With `u = y² - 1` and `v = d y² + 1`, `sqrt_ratio_i(u, v)` computes
`r = u v³ (u v⁷)^((p-5)/8)` and `check = v r²`, and the point is valid iff
`check = u` or `check = -u`. The sign bit is used only after this test, so `x = 0` with
the sign bit set is accepted too (dalek 4 does not reject it). -/
def onCurve (bs : ByteArray) : Bool :=
  let p := p25519
  let y := ((List.range 32).foldr (fun k acc => (byteAt bs k).toNat + 256 * acc) 0 % 2 ^ 255) % p
  let yy := y * y % p
  let u := (yy + p - 1) % p
  let v := (edwardsD * yy + 1) % p
  let v3 := v * v % p * v % p
  let v7 := v3 * v3 % p * v % p
  let r := u * v3 % p * powMod (u * v7 % p) ((p - 5) / 8) p % p
  let check := v * (r * r % p) % p
  check == u || check == (p - u) % p

/-- `Address::create_program_address(seeds, program_id)`: `none` for more than 16 seeds,
a seed longer than 32 bytes (`MaxSeedLengthExceeded`), or a digest on the curve
(`InvalidSeeds`). -/
def createProgramAddress (seeds : List Bytes) (programId : Bytes) : Option Bytes :=
  if seeds.length > 16 || seeds.any (·.length > 32) then none
  else
    let h := sha256 (toByteArray (seeds.flatten ++ programId ++ strBytes "ProgramDerivedAddress"))
    if onCurve h then none else some (ofByteArray h)

end Crypto

/-! ## The syscalls -/

/-- `create_program_address_units` (rt/execution_budget.rs:211). -/
def createProgramAddressUnits : Nat := 1500
/-- `MAX_SEEDS` (solana-address src/lib.rs:60). -/
def maxSeeds : Nat := 16
/-- `MAX_SEED_LEN` (solana-address src/lib.rs:58). -/
def maxSeedLen : Nat := 32

/-- Translate and read each seed: a seed longer than 32 bytes fails (`BadSeeds`) before
its translation (a load, never translated when empty). -/
def translateSeeds : List (BitVec 64 × BitVec 64) → SysM (List Bytes)
  | [] => pure []
  | (p, l) :: rest => do
    if l.toNat > maxSeedLen then sysFail
    let _ ← translateSlice false p l.toNat 1 1
    let d ← readMem p l.toNat
    let ds ← translateSeeds rest
    pure (d :: ds)

/-- `translate_and_check_program_address_inputs` (sys/lib.rs:795-818): translate the
`VmSlice<u8>` array (16 bytes each, align 8, never translated when empty); more than 16
seeds fail (`BadSeeds`, after that translation); then the seeds in order
(`translateSeeds`); then the 32-byte program id (a load, align 1). -/
def pdaInputs (seedsAddr : BitVec 64) (n : Nat) (pidAddr : BitVec 64) :
    SysM (List Bytes × Bytes) := do
  let _ ← translateSlice false seedsAddr n 16 8
  if n > maxSeeds then sysFail
  let fields ← Log.readSlices seedsAddr n
  let seeds ← translateSeeds fields
  let _ ← translateType false pidAddr 32 1
  let pid ← readMem pidAddr 32
  pure (seeds, pid)

/-- The bump search of `sol_try_find_program_address` from bump `b`, with `k`
iterations left: a valid address is written (with the `translate_mut!` of the bump byte
and the address, overlap rejected) and returns 0; otherwise the bump is decremented
(saturating) and the cost charged again. After 255 failed tries return 1. -/
def findLoop (seeds : List Bytes) (pid : Bytes) (bumpAddr addrAddr : BitVec 64) :
    Nat → Nat → SysM Unit
  | 0, _ => ret 1
  | k + 1, b =>
    match Crypto.createProgramAddress (seeds ++ [[BitVec.ofNat 8 b]]) pid with
    | some a => do
      translateMut [MutRef.type bumpAddr 1 1, MutRef.slc addrAddr 32 1 1]
      writeMem bumpAddr [BitVec.ofNat 8 b]
      writeMem addrAddr a
      ret 0
    | none => do
      consume createProgramAddressUnits
      findLoop seeds pid bumpAddr addrAddr k (b - 1)

namespace Pda

/-- `sol_create_program_address(seeds, n, program_id, address)` (sys/lib.rs:820-857):
charge 1500, translate the inputs (`pdaInputs`); if there is no valid address (a digest
on the curve) return 1 without writing; else `translate_mut!` the 32-byte address
(store), write it and return 0. -/
def createProgramAddress : SyscallImpl where
  exec := do
    let seedsAddr ← arg 1
    let n := (← arg 2).toNat
    let pidAddr ← arg 3
    let addrAddr ← arg 4
    consume createProgramAddressUnits
    let (seeds, pid) ← pdaInputs seedsAddr n pidAddr
    match Crypto.createProgramAddress seeds pid with
    | none => ret 1
    | some a => do
      translateMut [MutRef.slc addrAddr 32 1 1]
      writeMem addrAddr a
      ret 0
  writes := fun s => [((s.reg 4).toNat, 32)]

/-- `sol_try_find_program_address(seeds, n, program_id, address, bump)`
(sys/lib.rs:859-910): charge 1500, translate the inputs (`pdaInputs`), then try the
bumps 255, 254, …, 1 (`findLoop`; `for _ in 0..u8::MAX`), appending the bump as one more
seed, and charging 1500 after **each** failed try (also after the last). With 16 seeds
the bump makes 17 and every try fails (`MaxSeedLengthExceeded`, mapped to a failed
try), so the call charges `256 · 1500` and returns 1. -/
def tryFindProgramAddress : SyscallImpl where
  exec := do
    let seedsAddr ← arg 1
    let n := (← arg 2).toNat
    let pidAddr ← arg 3
    let addrAddr ← arg 4
    let bumpAddr ← arg 5
    consume createProgramAddressUnits
    let (seeds, pid) ← pdaInputs seedsAddr n pidAddr
    findLoop seeds pid bumpAddr addrAddr 255 255
  writes := fun s => [((s.reg 4).toNat, 32), ((s.reg 5).toNat, 1)]

end Pda

end Sbpf
