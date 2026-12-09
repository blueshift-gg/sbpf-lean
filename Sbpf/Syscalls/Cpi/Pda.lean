import Sbpf.Syscalls.Basic

/-!
# Program-derived addresses for CPI signers (group D)

`translate_signers` (rt/cpi.rs:612-655) derives one address per signer with
`Pubkey::create_program_address(seeds, caller_program_id)` (solana-address 2.7.0,
src/syscalls.rs:392-423): more than `MAX_SEEDS = 16` seeds or a seed longer than
`MAX_SEED_LEN = 32` bytes is `MaxSeedLengthExceeded`; otherwise the address is
`sha256(seed₀ ‖ … ‖ seedₙ ‖ program_id ‖ "ProgramDerivedAddress")`, rejected
(`InvalidSeeds`) when the 32 bytes decompress to an ed25519 point
(`bytes_are_curve_point`, solana-address 2.7.0 src/lib.rs:188-199).

DEDUPE NOTE for the merge: group B (`Sbpf/Syscalls/Hash.lean`, `Pda.lean`) models SHA-256
and the curve check for `sol_sha256`/`sol_create_program_address`. These are this group's
own copies, under `Sbpf.Cpi.*` names (`Cpi.sha256`, `Cpi.isCurvePoint`,
`Cpi.createProgramAddress`), so that the CPI model builds without group B; once both are
merged, `Cpi.createProgramAddress` should call group B's functions.
-/

namespace Sbpf.Cpi

/-! ## SHA-256 (FIPS 180-4) -/

def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def sha256H0 : Array UInt32 :=
  #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

private def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- The big-endian word at `i` of a block. -/
private def word (b : Array UInt8) (i : Nat) : UInt32 :=
  (b[i]!.toUInt32 <<< 24) ||| (b[i + 1]!.toUInt32 <<< 16) ||| (b[i + 2]!.toUInt32 <<< 8) |||
    b[i + 3]!.toUInt32

/-- One compression of the 64-byte block at `off`. -/
def sha256Block (h : Array UInt32) (msg : Array UInt8) (off : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := (List.range 16).toArray.map fun i => word msg (off + 4 * i)
  for i in [16:64] do
    let s0 := rotr w[i - 15]! 7 ^^^ rotr w[i - 15]! 18 ^^^ (w[i - 15]! >>> 3)
    let s1 := rotr w[i - 2]! 17 ^^^ rotr w[i - 2]! 19 ^^^ (w[i - 2]! >>> 10)
    w := w.push (w[i - 16]! + s0 + w[i - 7]! + s1)
  let mut a := h[0]!
  let mut b := h[1]!
  let mut c := h[2]!
  let mut d := h[3]!
  let mut e := h[4]!
  let mut f := h[5]!
  let mut g := h[6]!
  let mut hh := h[7]!
  for i in [0:64] do
    let s1 := rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25
    let ch := (e &&& f) ^^^ ((~~~e) &&& g)
    let t1 := hh + s1 + ch + sha256K[i]! + w[i]!
    let s0 := rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let t2 := s0 + maj
    hh := g
    g := f
    f := e
    e := d + t1
    d := c
    c := b
    b := a
    a := t1 + t2
  return #[h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d, h[4]! + e, h[5]! + f, h[6]! + g,
    h[7]! + hh]

/-- SHA-256 of a byte string. -/
def sha256 (msg : Bytes) : Bytes := Id.run do
  let n := msg.length
  let pad := (119 - n % 64) % 64
  let lenBits := 8 * n
  let full : Array UInt8 :=
    (msg.map (fun (b : BitVec 8) => b.toNat.toUInt8) ++ [(0x80 : UInt8)] ++ List.replicate pad 0 ++
      (List.range 8).reverse.map fun i => (lenBits / 256 ^ i % 256).toUInt8 : List UInt8).toArray
  let mut h := sha256H0
  for k in [0:full.size / 64] do
    h := sha256Block h full (64 * k)
  return h.toList.flatMap fun (x : UInt32) =>
    [BitVec.ofNat 8 (x >>> 24).toNat, BitVec.ofNat 8 ((x >>> 16) &&& 0xff).toNat,
     BitVec.ofNat 8 ((x >>> 8) &&& 0xff).toNat, BitVec.ofNat 8 (x &&& 0xff).toNat]

/-! ## The ed25519 point check -/

/-- The field prime `2^255 - 19`. -/
def fieldP : Nat := 2 ^ 255 - 19

/-- `d = -121665/121666 mod p`, the twisted Edwards curve constant. -/
def edwardsD : Nat :=
  37095705934669439343138083508754565189542113879843219016388785533085940283555

/-- `b^e mod m` by square-and-multiply. -/
def powMod (b e m : Nat) : Nat := Id.run do
  let mut r := 1 % m
  let mut b := b % m
  let mut e := e
  for _ in [0:256] do
    if e = 0 then break
    if e % 2 = 1 then r := r * b % m
    b := b * b % m
    e := e / 2
  return r

/-- `CompressedEdwardsY::decompress().is_some()` (curve25519-dalek 4.1.3,
src/edwards.rs:194-219): `y` is the little-endian number with bit 255 cleared (not
reduced: `FieldElement::from_bytes` accepts non-canonical encodings), `u = y² - 1`,
`v = d·y² + 1`, and the point exists iff `sqrt_ratio_i(u, v)` succeeds, i.e. `u = 0` or
`u/v` is a square mod p. `v` is never 0 (`-1/d` is not a square), so by Euler's
criterion that is `(u·v)^((p-1)/2) = 1`. The sign bit never makes it fail. -/
def isCurvePoint (bs : Bytes) : Bool :=
  let y := leNat bs % 2 ^ 255 % fieldP
  let yy := y * y % fieldP
  let u := (yy + fieldP - 1) % fieldP
  let v := (edwardsD * yy + 1) % fieldP
  u == 0 || powMod (u * v % fieldP) ((fieldP - 1) / 2) fieldP == 1

/-- `PDA_MARKER`. -/
def pdaMarker : Bytes := strBytes "ProgramDerivedAddress"

/-- `Pubkey::create_program_address(seeds, program_id)`: `none` for an error
(`MaxSeedLengthExceeded` or `InvalidSeeds`). -/
def createProgramAddress (seeds : List Bytes) (programId : Bytes) : Option Bytes :=
  if seeds.length > 16 then none
  else if seeds.any (·.length > 32) then none
  else
    let h := sha256 (seeds.flatten ++ programId ++ pdaMarker)
    if isCurvePoint h then none else some h

end Sbpf.Cpi
