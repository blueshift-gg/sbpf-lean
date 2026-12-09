import Sbpf.Syscalls.Curve.Pairing

/-!
# alt_bn128 (bn254): G1 and G2 points, addition, multiplication, compression, pairing (concrete)

What `solana-bn254` 3.2.1 computes with `ark-bn254`/`ark-ec`/`ark-ff`/`ark-serialize`
0.5 (sources: `solana-bn254-3.2.1/src/{lib,addition,multiplication,compression,
pairing}.rs`, `ark-ec-0.5.0/src/models/short_weierstrass/{mod,affine,
serialization_flags}.rs`, `ark-ff-0.5.0/src/fields/models/{fp/mod,quadratic_extension}.rs`).

The pairing check (`pairing`) needs only *whether* the product of the pairings is 1: ark's
optimal ate pairing and the ate pairing with loop `t - 1 = 6u²` computed here
(`Sbpf/Syscalls/Curve/Pairing.lean`) are both non-degenerate bilinear maps
`G1 × G2 → μ_r`, hence powers of each other by an exponent prime to `r`, so a product of
either is 1 exactly when the other is (non-degeneracy of this one: `Sbpf/Test/Curve.lean`
checks `e(G1, G2) ≠ 1`).

Encoding (little-endian, the crate's internal form; big-endian inputs and outputs have
every 32-byte field (G1) or 64-byte `Fp2` (G2) reversed, `convert_endianness`):

* `Fp` element: 32 bytes LE, must be `< p` (`Fp::from_bigint`).
* `Fp2` element: `c0 ‖ c1`.
* A coordinate carrying `SWFlags` (the `y` of an uncompressed point, the `x` of a
  compressed one; in `Fp2`, its `c1`) keeps the flags in bits 7 (`YIsNegative`) and 6
  (`PointAtInfinity`) of its last byte: both set is an error; the set flag bit is
  removed before the `< p` check; `PointAtInfinity` makes the point the identity
  whatever the coordinates (which must still be `< p`).
* All-zero bytes are the identity (checked first, before any parsing).
* Uncompressed parsing ignores `YIsNegative`. `Validate::Yes` checks the curve
  equation and the subgroup (G1 has cofactor 1; G2 is checked as `r·P = O`);
  `into_affine_unchecked` (G2 addition) checks only the curve equation; the
  compression syscalls parse with `Validate::No` (no check at all).
* Results: the identity is all zeros (`x = y = 0` serialised without flags).
* Compression writes `x` with flag `PointAtInfinity` for the identity and
  `YIsNegative` when `y > -y` (`SWFlags::from_y_coordinate`; `Fp2` compares `c1`
  first); decompression picks the smaller root (`get_ys_from_x_unchecked`) when the flag
  is clear, the larger when `YIsNegative`.
-/

namespace Sbpf.Crypto.Bn254

/-- The base field modulus. -/
def P : Nat := 21888242871839275222246405745257275088696311157297823662689037894645226208583
/-- The group order. -/
def R : Nat := 21888242871839275222246405745257275088548364400416034343698204186575808495617

def F1 : FieldOps Nat := fpOps P 3

/-- `b' = 3 / (9 + u)`, the G2 twist coefficient. -/
def b2 : Fp2 := (fp2Ops P (0, 0)).mul (3, 0) ((fp2Ops P (0, 0)).inv (9, 1))

def F2 : FieldOps Fp2 := fp2Ops P b2

/-! ## Parsing -/

/-- A coordinate carrying `SWFlags` (32 LE bytes): `(value, infinity, negative)`, or
`none` (both flags, or the value `≥ p`). -/
def flagged (bs : Bytes) : Option (Nat × Bool × Bool) :=
  let n := leNat bs
  let neg := n / 2 ^ 255 % 2 == 1
  let inf := n / 2 ^ 254 % 2 == 1
  if neg && inf then none else
  -- the set flag bit is removed; with neither set, bits 254 and 255 are clear
  let v := n % 2 ^ 254
  if v < P then some (v, inf, neg) else none

/-- A plain `Fp` (32 LE bytes, `< p`). -/
def fp (bs : Bytes) : Option Nat :=
  let n := leNat bs
  if n < P then some n else none

/-- An uncompressed G1 point (64 LE bytes) as `deserialize_with_mode(Compress::No, _)`;
`check` adds the curve equation (`Validate::Yes`, and the explicit `is_on_curve`). -/
def g1 (bs : Bytes) (check : Bool) : Option (Pt Nat) := do
  if allZero bs then return .inf
  let x ← fp (slice bs 0 32)
  let (y, inf, _) ← flagged (slice bs 32 32)
  if inf then return .inf
  let q := Pt.pt x y
  if check && !q.onCurve F1 then none
  return q

/-- `Fp2` with `SWFlags` on `c1` (64 LE bytes). -/
def flagged2 (bs : Bytes) : Option (Fp2 × Bool × Bool) := do
  let c0 ← fp (slice bs 0 32)
  let (c1, inf, neg) ← flagged (slice bs 32 32)
  return ((c0, c1), inf, neg)

def fp2 (bs : Bytes) : Option Fp2 := do
  return (← fp (slice bs 0 32), ← fp (slice bs 32 32))

/-- How much of a G2 point to check. -/
inductive Check
  | none
  | curve
  | subgroup

/-- An uncompressed G2 point (128 LE bytes). -/
def g2 (bs : Bytes) (check : Check) : Option (Pt Fp2) := do
  if allZero bs then return .inf
  let x ← fp2 (slice bs 0 64)
  let (y, inf, _) ← flagged2 (slice bs 64 64)
  if inf then return .inf
  let q := Pt.pt x y
  match check with
  | .none => return q
  | .curve => if q.onCurve F2 then return q else none
  | .subgroup =>
    if q.onCurve F2 && (Pt.mulJ F2 R q == .inf) then return q else none

/-! ## Serialising -/

def g1Bytes : Pt Nat → Bytes
  | .inf => List.replicate 64 0
  | .pt x y => leBytes 32 x ++ leBytes 32 y

def fp2Bytes (a : Fp2) : Bytes := leBytes 32 a.1 ++ leBytes 32 a.2

def g2Bytes : Pt Fp2 → Bytes
  | .inf => List.replicate 128 0
  | .pt x y => fp2Bytes x ++ fp2Bytes y

/-- `y > -y` in `Fp` (`SWFlags::from_y_coordinate` gives `YIsNegative`). -/
def negY1 (y : Nat) : Bool := y > (P - y) % P

/-- `y > -y` in `Fp2` (`c1` compared first). -/
def negY2 (y : Fp2) : Bool :=
  let n := F2.neg y
  y.2 > n.2 || (y.2 == n.2 && y.1 > n.1)

/-! ## The operations (`none`: the crate returns `Err`) -/

/-- Endianness: `be` inputs and outputs reverse every `k`-byte chunk. -/
def conv (be : Bool) (k : Nat) (bs : Bytes) : Bytes := if be then revChunks k bs else bs

/-- `alt_bn128_versioned_g1_addition(V0)`: BE input up to 128 bytes, zero-padded; LE
exactly 128. -/
def g1Add (be : Bool) (input : Bytes) : Option Bytes := do
  if (be && input.length > 128) || (!be && input.length != 128) then none
  let input := input ++ List.replicate (128 - input.length) 0
  let p ← g1 (conv be 32 (slice input 0 64)) true
  let q ← g1 (conv be 32 (slice input 64 64)) true
  return conv be 32 (g1Bytes (p.add F1 q))

/-- `alt_bn128_versioned_g1_multiplication(V1)`: point (64) and a 32-byte integer
scalar (not reduced); BE input up to 96 bytes, zero-padded; LE exactly 96. -/
def g1Mul (be : Bool) (input : Bytes) : Option Bytes := do
  if (be && input.length > 96) || (!be && input.length != 96) then none
  let input := input ++ List.replicate (96 - input.length) 0
  let p ← g1 (conv be 32 (slice input 0 64)) true
  let k := leNat (conv be 32 (slice input 64 32))
  return conv be 32 (g1Bytes (p.mul F1 k))

/-- `alt_bn128_versioned_g2_addition(V0)`: exactly 256 bytes; points only on the curve
(`into_affine_unchecked`). -/
def g2Add (be : Bool) (input : Bytes) : Option Bytes := do
  if input.length != 256 then none
  let p ← g2 (conv be 64 (slice input 0 128)) .curve
  let q ← g2 (conv be 64 (slice input 128 128)) .curve
  return conv be 64 (g2Bytes (p.add F2 q))

/-- `alt_bn128_versioned_g2_multiplication(V0)`: exactly 160 bytes; the point in the
subgroup (`try_into`, `Validate::Yes`). -/
def g2Mul (be : Bool) (input : Bytes) : Option Bytes := do
  if input.length != 160 then none
  let p ← g2 (conv be 64 (slice input 0 128)) .subgroup
  let k := leNat (conv be 32 (slice input 128 32))
  return conv be 64 (g2Bytes (p.mul F2 k))

/-- The tower over bn254's `F_p` (`ξ = 9 + u`). -/
def tower : Tower := ⟨P, (9, 1)⟩

/-- The BN parameter `u` (`ark_bn254::Config::X`). -/
def U : Nat := 4965661367192848881

/-- The ate pairing's loop: `t - 1 = 6u²`. -/
def ateLoop : Nat := 6 * U * U

/-- `alt_bn128_versioned_pairing(V1)`: a multiple of 192 bytes, every G1 and G2 point
valid (`try_into`: on the curve, G2 in the subgroup); the result is 1 if the product of
the pairings is 1 (no pairs: 1) else 0, as a 32-byte integer. -/
def pairing (be : Bool) (input : Bytes) : Option Bytes := do
  if input.length % 192 != 0 then none
  let pairs ← (List.range (input.length / 192)).mapM fun i => do
    let a ← g1 (conv be 32 (slice input (192 * i) 64)) true
    let b ← g2 (conv be 64 (slice input (192 * i + 64) 128)) .subgroup
    pure (a, b)
  let f := pairs.foldl (fun acc ab => match ab with
    | (.pt x y, b@(.pt _ _)) => tower.mul acc (tower.miller F2 false ateLoop (x, y) b)
    | _ => acc) Tower.one
  let v := if tower.finalExp R 1 f == Tower.one then 1 else 0
  return if be then beBytes 32 v else leBytes 32 v

/-- `alt_bn128_g1_compress_{be,le}`: exactly 64 bytes, `Validate::No`. -/
def g1Compress (be : Bool) (input : Bytes) : Option Bytes := do
  if input.length != 64 then none
  if allZero input then return List.replicate 32 0
  match ← g1 (conv be 32 input) false with
  | .inf => return conv be 32 (leBytes 32 (2 ^ 254))
  | .pt x y => return conv be 32 (leBytes 32 (x + if negY1 y then 2 ^ 255 else 0))

/-- `alt_bn128_g1_decompress_{be,le}`: exactly 32 bytes. -/
def g1Decompress (be : Bool) (input : Bytes) : Option Bytes := do
  if input.length != 32 then none
  if allZero input then return List.replicate 64 0
  let (x, inf, neg) ← flagged (conv be 32 input)
  if inf then return List.replicate 64 0
  let y ← sqrt3mod4 P ((x * x % P * x + 3) % P)
  let (lo, hi) := if y < (P - y) % P then (y, (P - y) % P) else ((P - y) % P, y)
  return conv be 32 (g1Bytes (.pt x (if neg then hi else lo)))

/-- `alt_bn128_g2_compress_{be,le}`: exactly 128 bytes, `Validate::No`. -/
def g2Compress (be : Bool) (input : Bytes) : Option Bytes := do
  if input.length != 128 then none
  if allZero input then return List.replicate 64 0
  match ← g2 (conv be 64 input) .none with
  | .inf => return conv be 64 (List.replicate 32 0 ++ leBytes 32 (2 ^ 254))
  | .pt x y =>
    return conv be 64 (leBytes 32 x.1 ++ leBytes 32 (x.2 + if negY2 y then 2 ^ 255 else 0))

/-- `alt_bn128_g2_decompress_{be,le}`: exactly 64 bytes. -/
def g2Decompress (be : Bool) (input : Bytes) : Option Bytes := do
  if input.length != 64 then none
  if allZero input then return List.replicate 128 0
  let (x, inf, neg) ← flagged2 (conv be 64 input)
  if inf then return List.replicate 128 0
  let y ← fp2Sqrt P (F2.add (F2.mul (F2.mul x x) x) b2)
  let ny := F2.neg y
  let (lo, hi) := if negY2 y then (ny, y) else (y, ny)
  return conv be 64 (g2Bytes (.pt x (if neg then hi else lo)))

end Sbpf.Crypto.Bn254
