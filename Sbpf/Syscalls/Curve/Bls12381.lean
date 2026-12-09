import Sbpf.Syscalls.Curve.Pairing

/-!
# BLS12-381: point decoding, validation, add, sub, mul, decompression, pairing (concrete)

What `solana-bls12-381-syscall` 0.1.1 computes with `blstrs` 0.7.1 / `blst` 0.3.17
(sources: `solana-bls12-381-syscall-0.1.1/src/{encoding,validation,addition,subtraction,
multiplication,decompression,pairing}.rs`, `blstrs-0.7.1/src/{g1,g2,scalar,pairing,lib}.rs`,
`blst-0.3.17/src/{e1,e2,pairing,exports,map_to_g1,map_to_g2}.c`).

**Byte orders.** The crate works on the Zcash big-endian encoding: a field element is 48
bytes BE, a G2 coordinate `c0 + c1·u` is `c1 ‖ c0`. The little-endian syscall ids
(`5`, `6`, `4`) reverse every 48-byte element, and in G2 put `c0` before `c1`
(`swap_fq_endianness`, `swap_g2_c0_c1`); their outputs are converted back the same way.

**Uncompressed points** (`to_affine_subgroup_unchecked`, after the conversion to BE): the
first byte must not carry the compression (`0x80`) or sign (`0x20`) flag; then
`blst_p{1,2}_deserialize`: with no flag in the top three bits, `x` and `y` are read (each
element `< p`, else an error), the point must be on the curve, and in G1 `x = 0` (the
points `(0, ±2)` of order 3) is rejected; with the infinity flag (`0x40`) every other bit
must be zero and the point is the identity. `to_affine` adds the subgroup check
(`blst_p{1,2}_affine_in_g{1,2}`, Scott's endomorphism tests, equivalent on the curve to
`r·P = O`; the identity passes).

**Compressed points** (`blst_p{1,2}_uncompress`, decompression only): the compression flag
is required; with the infinity flag every other bit must be zero (the identity);
otherwise `x` is the 381 low bits (the three flag bits cleared), `< p` (both elements in
G2), `y = √(x³ + b)` must exist, and `y` is negated unless its sign (`sgn0`: in `F_p`,
`y > (p - 1) / 2`; in `F_p²`, the sign of `c1`, or of `c0` if `c1 = 0`) equals the
`0x20` flag; in G1 `x = 0` is rejected; then the subgroup check.

**Outputs** (`to_uncompressed`): the identity is `0x40` followed by zeros; otherwise
`x ‖ y`.

**Scalars** (`Scalar::from_bytes_{be,le}`, `blst_scalar_fr_check`): 32 bytes, `< r`
(zero allowed).

**Operations**: add and sub check the encodings and the curve only (`_unchecked`: no
subgroup check), mul checks the point fully, then the scalar; the results are the group
law on the curve. The pairing map (`n ≤ 8` pairs, every point fully checked) is
`Bls12::multi_miller_loop` then `final_exponentiation`: blst's Miller loop runs over
`|z|` and conjugates (`z < 0`), and its final exponentiation (zkcrypto's addition chain)
raises to `3 · (p¹² - 1) / r`, so the value is `conj(f_{|z|,Q}(P) ^ (3 (p¹² - 1) / r))`
(`Tower.finalExp`; pinned against the crate in `Sbpf/Test/Curve.lean`). No pairs give
the identity. The Gt element is written as blst's `fp12` (`c0.c0.c0, c0.c0.c1, c0.c1.c0,
…, c1.c2.c1`), each `F_p` 48 bytes LE (`blst_lendian_from_fp`); the big-endian output is
the whole 576 bytes reversed (`serialize_gt`).
-/

namespace Sbpf.Crypto.Bls12381

/-- The base field modulus. -/
def P : Nat :=
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
/-- The group order. -/
def R : Nat := 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
/-- `|z|` (`z = -0xd201000000010000`), the ate pairing's loop. -/
def Z : Nat := 0xd201000000010000

def F1 : FieldOps Nat := fpOps P 4
/-- G2 is `y² = x³ + 4(1 + u)` (an M-type twist). -/
def F2 : FieldOps Fp2 := fp2Ops P (4, 4)
/-- The tower over `F_p` (`ξ = 1 + u`). -/
def tower : Tower := ⟨P, (1, 1)⟩

/-! ## Encodings -/

/-- Swap the two 48-byte halves of every 96-byte chunk (`swap_g2_c0_c1`). -/
def swapC (bs : Bytes) : Bytes :=
  (List.range (bs.length / 96)).flatMap fun i => slice bs (96 * i + 48) 48 ++ slice bs (96 * i) 48

/-- Between the syscall's byte order and the crate's big-endian one (an involution). -/
def conv (g2 be : Bool) (bs : Bytes) : Bytes :=
  if be then bs else if g2 then swapC (revChunks 48 bs) else revChunks 48 bs

/-- `sgn0` of an `F_p` element: `y > (p - 1) / 2`. -/
def sgn (a : Nat) : Bool := 2 * a ≥ P

/-- `sgn0` of an `F_p²` element: that of `c1`, or of `c0` if `c1 = 0`. -/
def sgn2 (a : Fp2) : Bool := if a.2 = 0 then sgn a.1 else sgn a.2

def flagByte (bs : Bytes) : Nat := (bs.headD 0).toNat

/-- The identity's encoding when the infinity flag is set: no other bit. -/
def infOk (bs : Bytes) : Bool := flagByte bs % 0x40 == 0 && allZero (bs.drop 1)

def fe (bs : Bytes) (a : Nat) : Option Nat :=
  let v := beNat (slice bs a 48)
  if v < P then some v else none

def fe2 (bs : Bytes) (a : Nat) : Option Fp2 := do
  let c1 ← fe bs a
  let c0 ← fe bs (a + 48)
  return (c0, c1)

/-- An uncompressed point (BE): `to_affine_subgroup_unchecked`. -/
def decode (g2 : Bool) (bs : Bytes) : Option (Pt Nat ⊕ Pt Fp2) :=
  let b0 := flagByte bs
  if b0 &&& 0xa0 != 0 then none
  else if b0 &&& 0x40 != 0 then
    if infOk bs then some (if g2 then .inr .inf else .inl .inf) else none
  else if g2 then do
    let x ← fe2 bs 0
    let y ← fe2 bs 96
    let q := Pt.pt x y
    if q.onCurve F2 then some (.inr q) else none
  else do
    let x ← fe bs 0
    let y ← fe bs 48
    let q := Pt.pt x y
    if q.onCurve F1 && x != 0 then some (.inl q) else none

def g1 (bs : Bytes) : Option (Pt Nat) :=
  match decode false bs with | some (.inl q) => some q | _ => none

def g2 (bs : Bytes) : Option (Pt Fp2) :=
  match decode true bs with | some (.inr q) => some q | _ => none

def inG1 (q : Pt Nat) : Bool := q.mulJ F1 R == .inf
def inG2 (q : Pt Fp2) : Bool := q.mulJ F2 R == .inf

/-- `to_affine`: decoded and in the subgroup. -/
def g1Full (bs : Bytes) : Option (Pt Nat) := do
  let q ← g1 bs
  if inG1 q then some q else none

def g2Full (bs : Bytes) : Option (Pt Fp2) := do
  let q ← g2 bs
  if inG2 q then some q else none

def zeros (n : Nat) : Bytes := List.replicate n 0

def enc1 : Pt Nat → Bytes
  | .inf => 0x40 :: zeros 95
  | .pt x y => beBytes 48 x ++ beBytes 48 y

def enc2 : Pt Fp2 → Bytes
  | .inf => 0x40 :: zeros 191
  | .pt x y => beBytes 48 x.2 ++ beBytes 48 x.1 ++ beBytes 48 y.2 ++ beBytes 48 y.1

/-- A scalar (32 bytes in the syscall's order), `< r`. -/
def scalar (be : Bool) (bs : Bytes) : Option Nat :=
  let k := if be then beNat bs else leNat bs
  if k < R then some k else none

/-! ## The operations (`none`: the crate returns `None` / `false`) -/

/-- `bls12_381_g{1,2}_point_validation`. -/
def validate (g2' be : Bool) (bs : Bytes) : Bool :=
  if g2' then (g2Full (conv true be bs)).isSome else (g1Full (conv false be bs)).isSome

/-- `bls12_381_g{1,2}_{addition,subtraction}_unchecked` (`neg`: subtraction). -/
def addSub (g2' neg be : Bool) (a b : Bytes) : Option Bytes :=
  if g2' then do
    let p ← g2 (conv true be a)
    let q ← g2 (conv true be b)
    return conv true be (enc2 (p.add F2 (if neg then q.neg F2 else q)))
  else do
    let p ← g1 (conv false be a)
    let q ← g1 (conv false be b)
    return conv false be (enc1 (p.add F1 (if neg then q.neg F1 else q)))

/-- `bls12_381_g{1,2}_multiplication(point, scalar)`. -/
def mul (g2' be : Bool) (k pt : Bytes) : Option Bytes :=
  if g2' then do
    let p ← g2Full (conv true be pt)
    let s ← scalar be k
    return conv true be (enc2 (p.mulJ F2 s))
  else do
    let p ← g1Full (conv false be pt)
    let s ← scalar be k
    return conv false be (enc1 (p.mulJ F1 s))

/-- A compressed G1 point (48 bytes BE): `blst_p1_uncompress`. -/
def uncompress1 (bs : Bytes) : Option (Pt Nat) := do
  let b0 := flagByte bs
  if b0 &&& 0x80 == 0 then none
  if b0 &&& 0x40 != 0 then
    if infOk bs then return .inf else none
  let x := beNat bs % 2 ^ 381
  if x ≥ P then none
  let y ← sqrt3mod4 P ((x * x % P * x + 4) % P)
  let y := if sgn y == (b0 &&& 0x20 != 0) then y else (P - y) % P
  if x == 0 then none
  return .pt x y

/-- A compressed G2 point (96 bytes BE): `blst_p2_uncompress`. -/
def uncompress2 (bs : Bytes) : Option (Pt Fp2) := do
  let b0 := flagByte bs
  if b0 &&& 0x80 == 0 then none
  if b0 &&& 0x40 != 0 then
    if infOk bs then return .inf else none
  let c1 := beNat (slice bs 0 48) % 2 ^ 381
  let c0 := beNat (slice bs 48 48)
  if c1 ≥ P || c0 ≥ P then none
  let x : Fp2 := (c0, c1)
  let y ← fp2Sqrt P (F2.add (F2.mul (F2.mul x x) x) F2.b)
  let y := if sgn2 y == (b0 &&& 0x20 != 0) then y else F2.neg y
  return .pt x y

/-- `bls12_381_g{1,2}_decompress`: the compressed point (48 / 96 bytes; the LE ids reverse
the 48-byte elements and swap `c0`/`c1`), then the subgroup check. -/
def decompress (g2' be : Bool) (bs : Bytes) : Option Bytes :=
  if g2' then do
    let q ← uncompress2 (conv true be bs)
    if !inG2 q then none
    return conv true be (enc2 q)
  else do
    let q ← uncompress1 (conv false be bs)
    if !inG1 q then none
    return conv false be (enc1 q)

/-- A Gt element as `serialize_gt` writes it (LE; BE: reversed). -/
def gtBytes (be : Bool) (f : Fp12) : Bytes :=
  let e2 := fun (a : Fp2) => leBytes 48 a.1 ++ leBytes 48 a.2
  let e6 := fun (a : Fp6) => e2 a.1 ++ e2 a.2.1 ++ e2 a.2.2
  let out := e6 f.1 ++ e6 f.2
  if be then out.reverse else out

/-- The pairing value of blst (see the module doc). -/
def pairingValue (pairs : List (Pt Nat × Pt Fp2)) : Fp12 :=
  let f := pairs.foldl (fun acc ab => match ab with
    | (.pt x y, b@(.pt _ _)) => tower.mul acc (tower.miller F2 true Z (x, y) b)
    | _ => acc) Tower.one
  tower.conj (tower.finalExp R 3 f)

/-- `bls12_381_pairing_map(g1s, g2s)`: `n ≤ blsMaxPairs` (8); no pairs: the identity. -/
def pairingMap (be : Bool) (g1s g2s : List Bytes) : Option Bytes := do
  if g1s.length != g2s.length || g1s.length > blsMaxPairs then none
  if g1s.isEmpty then return gtBytes be Tower.one
  let pairs ← (g1s.zip g2s).mapM fun (a, b) => do
    let p ← g1Full (conv false be a)
    let q ← g2Full (conv true be b)
    pure (p, q)
  return gtBytes be (pairingValue pairs)

end Sbpf.Crypto.Bls12381
