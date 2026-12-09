import Sbpf.Syscalls.Basic

/-!
# Arithmetic shared by the curve models

Prime fields as `Nat` residues (`Nat` is arbitrary precision; compiled and interpreted
code use GMP, so the curve operations run fast enough for `sbpf-run` and `#guard`),
byte-string conversions, and short-Weierstrass curves `y² = x³ + b` over any field given
as a `FieldOps` record (bn254 G1 over `Fp`, G2 over `Fp2`, secp256k1 over its `Fp`).

Nothing here is trusted beyond being ordinary mathematics: the differential test runs
every concrete curve operation against the Rust crates the syscalls use.
-/

namespace Sbpf.Crypto

/-- `b ^ e % m` by square-and-multiply (`m ≥ 1`). -/
def powModAux (m : Nat) (b e acc : Nat) : Nat :=
  if _h : e = 0 then acc % m
  else powModAux m (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc)
termination_by e
decreasing_by omega

/-- `b ^ e % m` (`m ≥ 1`). -/
def powMod (b e m : Nat) : Nat := powModAux m (b % m) e 1

/-! ## Byte strings -/

/-- The big-endian value of a byte string. -/
def beNat (bs : Bytes) : Nat := bs.foldl (fun acc b => 256 * acc + b.toNat) 0

/-- The `n`-byte big-endian encoding of `v` (mod `256 ^ n`). -/
def beBytes (n v : Nat) : Bytes := (leBytes n v).reverse

/-- Reverse every `k`-byte chunk (`convert_endianness::<k, _>`, solana-bn254 lib.rs). -/
def revChunks (k : Nat) (bs : Bytes) : Bytes :=
  if _h : k = 0 then bs
  else if bs.length ≤ k then bs.reverse
  else (bs.take k).reverse ++ revChunks k (bs.drop k)
termination_by bs.length
decreasing_by simp only [List.length_drop]; omega

/-- Is every byte zero? -/
def allZero (bs : Bytes) : Bool := bs.all (· == 0)

/-- Bytes `[a, a + n)` of `bs`. -/
def slice (bs : Bytes) (a n : Nat) : Bytes := (bs.drop a).take n

/-! ## Fields -/

/-- The operations of a field, for the generic curve code. -/
structure FieldOps (α : Type) where
  zero : α
  one : α
  add : α → α → α
  sub : α → α → α
  mul : α → α → α
  neg : α → α
  inv : α → α
  eq : α → α → Bool
  /-- `b` of `y² = x³ + b`. -/
  b : α

/-- `F_p` for a prime `p`. -/
def fpOps (p b : Nat) : FieldOps Nat where
  zero := 0
  one := 1
  add x y := (x + y) % p
  sub x y := (x + p - y % p) % p
  mul x y := x * y % p
  neg x := (p - x % p) % p
  inv x := powMod x (p - 2) p
  eq x y := x % p == y % p
  b := b % p

/-- A square root in `F_p` for `p ≡ 3 (mod 4)`, if one exists. -/
def sqrt3mod4 (p a : Nat) : Option Nat :=
  let r := powMod a ((p + 1) / 4) p
  if r * r % p == a % p then some r else none

/-! ## `F_p²` with `u² = -1` (bn254) -/

/-- `c0 + c1·u`. -/
abbrev Fp2 := Nat × Nat

def fp2Mul (p : Nat) (x y : Fp2) : Fp2 :=
  ((x.1 * y.1 + (p - x.2 * y.2 % p)) % p, (x.1 * y.2 + x.2 * y.1) % p)

def fp2Ops (p : Nat) (b : Fp2) : FieldOps Fp2 where
  zero := (0, 0)
  one := (1, 0)
  add x y := ((x.1 + y.1) % p, (x.2 + y.2) % p)
  sub x y := ((x.1 + p - y.1) % p, (x.2 + p - y.2) % p)
  mul := fp2Mul p
  neg x := ((p - x.1) % p, (p - x.2) % p)
  inv x :=
    let n := powMod ((x.1 * x.1 + x.2 * x.2) % p) (p - 2) p
    (x.1 * n % p, (p - x.2) % p * n % p)
  eq x y := x.1 == y.1 && x.2 == y.2
  b := b

/-- `x ^ e` in `F_p²`. -/
def fp2PowAux (p : Nat) (b : Fp2) (e : Nat) (acc : Fp2) : Fp2 :=
  if _h : e = 0 then acc
  else fp2PowAux p (fp2Mul p b b) (e / 2) (if e % 2 = 1 then fp2Mul p acc b else acc)
termination_by e
decreasing_by omega

def fp2Pow (p : Nat) (b : Fp2) (e : Nat) : Fp2 := fp2PowAux p b e (1, 0)

/-- A square root in `F_p²` (`p ≡ 3 (mod 4)`, `u² = -1`), if one exists: Algorithm 9 of
Adj and Rodríguez-Henríquez, "Square root computation over even extension fields", then
checked. Any root will do: callers normalise the sign. -/
def fp2Sqrt (p : Nat) (a : Fp2) : Option Fp2 :=
  if a.1 % p == 0 && a.2 % p == 0 then some (0, 0) else
  let a1 := fp2Pow p a ((p - 3) / 4)
  let alpha := fp2Mul p (fp2Mul p a1 a1) a
  let x0 := fp2Mul p a1 a
  let x :=
    if alpha == (p - 1, 0) then fp2Mul p (0, 1) x0
    else fp2Mul p (fp2Pow p ((1 + alpha.1) % p, alpha.2) ((p - 1) / 2)) x0
  if fp2Mul p x x == (a.1 % p, a.2 % p) then some x else none

/-! ## Short-Weierstrass curves `y² = x³ + b` (affine) -/

/-- A point: the identity or affine coordinates. -/
inductive Pt (α : Type) where
  | inf
  | pt (x y : α)
  deriving Inhabited, BEq

namespace Pt

variable {α : Type} (F : FieldOps α)

def onCurve : Pt α → Bool
  | .inf => true
  | .pt x y => F.eq (F.mul y y) (F.add (F.mul (F.mul x x) x) F.b)

def neg : Pt α → Pt α
  | .inf => .inf
  | .pt x y => .pt x (F.neg y)

def dbl : Pt α → Pt α
  | .inf => .inf
  | .pt x y =>
    if F.eq y F.zero then .inf else
    let x2 := F.mul x x
    let l := F.mul (F.add x2 (F.add x2 x2)) (F.inv (F.add y y))
    let x3 := F.sub (F.mul l l) (F.add x x)
    .pt x3 (F.sub (F.mul l (F.sub x x3)) y)

/-- The group law (points on the curve). -/
def add : Pt α → Pt α → Pt α
  | .inf, q => q
  | p, .inf => p
  | .pt x1 y1, .pt x2 y2 =>
    if F.eq x1 x2 then
      if F.eq y1 y2 then dbl F (.pt x1 y1) else .inf
    else
      let l := F.mul (F.sub y2 y1) (F.inv (F.sub x2 x1))
      let x3 := F.sub (F.sub (F.mul l l) x1) x2
      .pt x3 (F.sub (F.mul l (F.sub x1 x3)) y1)

/-- `k · P` (double-and-add, from the low bit). -/
def mulAux (k : Nat) (q acc : Pt α) : Pt α :=
  if _h : k = 0 then acc
  else mulAux (k / 2) (dbl F q) (if k % 2 = 1 then add F acc q else acc)
termination_by k
decreasing_by omega

def mul (k : Nat) (q : Pt α) : Pt α := mulAux F k q .inf

end Pt

/-! ## Jacobian coordinates (scalar multiplication without an inversion per step) -/

/-- `(X, Y, Z)` for the affine point `(X / Z², Y / Z³)`; `Z = 0` is the identity. -/
abbrev Jac (α : Type) := α × α × α

namespace Jac

variable {α : Type} (F : FieldOps α)

def ofPt : Pt α → Jac α
  | .inf => (F.one, F.one, F.zero)
  | .pt x y => (x, y, F.one)

def isInf (q : Jac α) : Bool := F.eq q.2.2 F.zero

def toPt (q : Jac α) : Pt α :=
  if isInf F q then .inf else
  let zi := F.inv q.2.2
  let zi2 := F.mul zi zi
  .pt (F.mul q.1 zi2) (F.mul q.2.1 (F.mul zi2 zi))

/-- Doubling (`dbl-2009-l`, `a = 0`). -/
def dbl (q : Jac α) : Jac α :=
  let (x, y, z) := q
  if isInf F q || F.eq y F.zero then ofPt F .inf else
  let a := F.mul x x
  let b := F.mul y y
  let c := F.mul b b
  let xb := F.add x b
  let d0 := F.sub (F.sub (F.mul xb xb) a) c
  let d := F.add d0 d0
  let e := F.add a (F.add a a)
  let f := F.mul e e
  let x3 := F.sub f (F.add d d)
  let c8 := F.add c c
  let c8 := F.add c8 c8
  let c8 := F.add c8 c8
  let y3 := F.sub (F.mul e (F.sub d x3)) c8
  let yz := F.mul y z
  (x3, y3, F.add yz yz)

/-- The group law (`add-2007-bl`, with the identity and doubling cases). -/
def add (q r : Jac α) : Jac α :=
  if isInf F q then r else if isInf F r then q else
  let (x1, y1, z1) := q
  let (x2, y2, z2) := r
  let z1z1 := F.mul z1 z1
  let z2z2 := F.mul z2 z2
  let u1 := F.mul x1 z2z2
  let u2 := F.mul x2 z1z1
  let s1 := F.mul y1 (F.mul z2 z2z2)
  let s2 := F.mul y2 (F.mul z1 z1z1)
  if F.eq u1 u2 then
    if F.eq s1 s2 then dbl F q else ofPt F .inf
  else
  let h := F.sub u2 u1
  let h2 := F.add h h
  let i := F.mul h2 h2
  let j := F.mul h i
  let rr := F.add (F.sub s2 s1) (F.sub s2 s1)
  let v := F.mul u1 i
  let x3 := F.sub (F.sub (F.mul rr rr) j) (F.add v v)
  let s1j := F.mul s1 j
  let y3 := F.sub (F.mul rr (F.sub v x3)) (F.add s1j s1j)
  let zs := F.add z1 z2
  (x3, y3, F.mul (F.sub (F.sub (F.mul zs zs) z1z1) z2z2) h)

def mulAux (k : Nat) (q acc : Jac α) : Jac α :=
  if _h : k = 0 then acc
  else mulAux (k / 2) (dbl F q) (if k % 2 = 1 then add F acc q else acc)
termination_by k
decreasing_by omega

end Jac

/-- `k · P`, computed in Jacobian coordinates (the same point as `Pt.mul`). -/
def Pt.mulJ {α : Type} (F : FieldOps α) (k : Nat) (q : Pt α) : Pt α :=
  Jac.toPt F (Jac.mulAux F k (Jac.ofPt F q) (Jac.ofPt F .inf))

end Sbpf.Crypto
