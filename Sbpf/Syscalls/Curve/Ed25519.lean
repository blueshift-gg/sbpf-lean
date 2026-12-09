import Sbpf.Syscalls.Curve.Field

/-!
# Curve25519: Edwards and Ristretto (concrete)

What `solana-curve25519` 4.0.1 computes with `curve25519-dalek` 4.1.3 (sources:
`solana-curve25519-4.0.1/src/{edwards,ristretto,scalar}.rs`, `curve25519-dalek-4.1.3/src/
{edwards,ristretto,field}.rs`):

* A `PodEdwardsPoint` is a compressed Edwards `y` (`CompressedEdwardsY::decompress`):
  `y` is the low 255 bits **not** reduced (any value below `2^255` is accepted, read
  mod `p`), bit 255 the sign of `x`; it decompresses iff `(y² - 1)/(d y² + 1)` is a
  square (`sqrt_ratio_i`); `x` is the non-negative root, negated when the sign bit is set
  (so `x = 0` with the sign bit set is accepted). No torsion check.
* A `PodRistrettoPoint` decodes as RFC 9496 (`CompressedRistretto::decompress`): `s`
  canonical (`< p`, bit 255 clear) and non-negative, then the `invsqrt` step, then `t`
  non-negative and `y ≠ 0`.
* A `PodScalar` must be canonical (`Scalar::from_canonical_bytes`: `< ℓ`).
* Results are compressed (`compress()`), so they are canonical encodings.

Group operations use projective coordinates with the complete twisted-Edwards addition
law (`a = -1`, `d` a non-square), so they are exact for every point including torsion
points; Ristretto operations act on representatives and encode the result (the encoding
does not depend on the representative).
-/

namespace Sbpf.Crypto.Ed25519

/-- `2^255 - 19`. -/
def P : Nat := 2 ^ 255 - 19
/-- The order of the prime subgroup. -/
def L : Nat := 2 ^ 252 + 27742317777372353535851937790883648493

def fadd (a b : Nat) : Nat := (a + b) % P
def fsub (a b : Nat) : Nat := (a + P - b % P) % P
def fmul (a b : Nat) : Nat := a * b % P
def fneg (a : Nat) : Nat := (P - a % P) % P
def finv (a : Nat) : Nat := powMod a (P - 2) P

/-- `d = -121665/121666`. -/
def D : Nat := fmul (P - 121665) (finv 121666)
/-- `SQRT_M1` (curve25519-dalek constants, RFC 9496 §4.1). -/
def sqrtM1 : Nat := 19681161376707505956807079304988542015446066515923890162744021073123829784752
/-- `INVSQRT_A_MINUS_D` (RFC 9496 §4.1). -/
def invsqrtAMinusD : Nat :=
  54469307008909316920995813868745141605393597292927456921205312896311721017578

/-- `FieldElement::is_negative`: the low bit of the canonical encoding. -/
def isNeg (a : Nat) : Bool := a % P % 2 == 1

/-- `FieldElement::sqrt_ratio_i(u, v)` (field.rs:243-289): `(was_nonzero_square, r)`. -/
def sqrtRatioI (u v : Nat) : Bool × Nat :=
  let u := u % P
  let v3 := fmul (fmul v v) v
  let v7 := fmul (fmul v3 v3) v
  let r := fmul (fmul u v3) (powMod (fmul u v7) ((P - 5) / 8) P)
  let check := fmul v (fmul r r)
  let correct := check == u
  let flipped := check == fneg u
  let flippedI := check == fmul (fneg u) sqrtM1
  let r := if flipped || flippedI then fmul sqrtM1 r else r
  let r := if isNeg r then fneg r else r
  (correct || flipped, r)

/-- `invsqrt(x) = sqrt_ratio_i(1, x)`. -/
def invsqrt (x : Nat) : Bool × Nat := sqrtRatioI 1 x

/-- A projective Edwards point `(X : Y : Z)`. -/
structure Pt where
  x : Nat
  y : Nat
  z : Nat

def identity : Pt := ⟨0, 1, 1⟩

/-- The complete addition law (add-2008-bbjlp, `a = -1`). -/
def add (p q : Pt) : Pt :=
  let a := fmul p.z q.z
  let b := fmul a a
  let c := fmul p.x q.x
  let d := fmul p.y q.y
  let e := fmul (fmul D c) d
  let f := fsub b e
  let g := fadd b e
  let x3 := fmul (fmul a f) (fsub (fsub (fmul (fadd p.x p.y) (fadd q.x q.y)) c) d)
  let y3 := fmul (fmul a g) (fadd d c)
  ⟨x3, y3, fmul f g⟩

def neg (p : Pt) : Pt := ⟨fneg p.x, p.y, p.z⟩

/-- `k · P`. -/
def mulAux (k : Nat) (q acc : Pt) : Pt :=
  if _h : k = 0 then acc
  else mulAux (k / 2) (add q q) (if k % 2 = 1 then add acc q else acc)
termination_by k
decreasing_by omega

def mul (k : Nat) (q : Pt) : Pt := mulAux k q identity

/-- Affine coordinates. -/
def affine (p : Pt) : Nat × Nat :=
  let zi := finv p.z
  (fmul p.x zi, fmul p.y zi)

/-- `CompressedEdwardsY::decompress`. -/
def decompress (bs : Bytes) : Option Pt :=
  let n := leNat bs
  let y := n % 2 ^ 255 % P
  let yy := fmul y y
  let (ok, x) := sqrtRatioI (fsub yy 1) (fadd (fmul yy D) 1)
  if ok then some ⟨if n / 2 ^ 255 % 2 == 1 then fneg x else x, y, 1⟩ else none

/-- `EdwardsPoint::compress`. -/
def compress (p : Pt) : Bytes :=
  let (x, y) := affine p
  leBytes 32 (y + (if x % 2 == 1 then 2 ^ 255 else 0))

/-- `Scalar::from_canonical_bytes`. -/
def scalar (bs : Bytes) : Option Nat :=
  let s := leNat bs
  if s < L then some s else none

/-! ## Ristretto -/

/-- `CompressedRistretto::decompress` (ristretto.rs:255-334). -/
def rDecompress (bs : Bytes) : Option Pt :=
  let s := leNat bs
  if s ≥ P || isNeg s then none else
  let ss := fmul s s
  let u1 := fsub 1 ss
  let u2 := fadd 1 ss
  let u2sqr := fmul u2 u2
  let v := fsub (fmul (fneg D) (fmul u1 u1)) u2sqr
  let (ok, i) := invsqrt (fmul v u2sqr)
  let dx := fmul i u2
  let dy := fmul i (fmul dx v)
  let x := fmul (fadd s s) dx
  let x := if isNeg x then fneg x else x
  let y := fmul u1 dy
  let t := fmul x y
  if !ok || isNeg t || y == 0 then none else some ⟨x, y, 1⟩

/-- `RistrettoPoint::compress` (ristretto.rs:489-522), on the affine representative
(`Z = 1`, `T = XY`). -/
def rCompress (p : Pt) : Bytes :=
  let (x, y) := affine p
  let t := fmul x y
  let u1 := fmul (fadd 1 y) (fsub 1 y)
  let u2 := fmul x y
  let (_, isq) := invsqrt (fmul u1 (fmul u2 u2))
  let i1 := fmul isq u1
  let i2 := fmul isq u2
  let zInv := fmul i1 (fmul i2 t)
  let rotate := isNeg (fmul t zInv)
  let (x', y', denInv) :=
    if rotate then (fmul y sqrtM1, fmul x sqrtM1, fmul i1 invsqrtAMinusD) else (x, y, i2)
  let y' := if isNeg (fmul x' zInv) then fneg y' else y'
  let s := fmul denInv (fsub 1 y')
  leBytes 32 (if isNeg s then fneg s else s)

/-! ## The syscalls' operations (`None`: the `Option` the crate returns is `None`) -/

/-- The decoder and encoder of a curve id: Edwards (`false`) or Ristretto (`true`). -/
def decode (ristretto : Bool) : Bytes → Option Pt := if ristretto then rDecompress else decompress
def encode (ristretto : Bool) : Pt → Bytes := if ristretto then rCompress else compress

def validate (r : Bool) (a : Bytes) : Bool := (decode r a).isSome

def addOp (r : Bool) (a b : Bytes) : Option Bytes := do
  let p ← decode r a
  let q ← decode r b
  pure (encode r (add p q))

def subOp (r : Bool) (a b : Bytes) : Option Bytes := do
  let p ← decode r a
  let q ← decode r b
  pure (encode r (add p (neg q)))

def mulOp (r : Bool) (s a : Bytes) : Option Bytes := do
  let k ← scalar s
  let p ← decode r a
  pure (encode r (mul k p))

/-- `multiscalar_multiply_{edwards,ristretto}`: every scalar canonical, then every
point decodes, then `Σ sᵢ·Pᵢ` (the identity for none). -/
def msmOp (r : Bool) (scalars points : List Bytes) : Option Bytes := do
  let ks ← scalars.mapM scalar
  let ps ← points.mapM (decode r)
  pure (encode r ((ks.zip ps).foldl (fun acc (k, p) => add acc (mul k p)) identity))

end Sbpf.Crypto.Ed25519
