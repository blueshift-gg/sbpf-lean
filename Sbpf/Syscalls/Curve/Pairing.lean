import Sbpf.Syscalls.Curve.Field

/-!
# Pairings: the tower `F_p¹²` and the ate pairing (concrete)

Both pairing-friendly curves of the syscalls (bn254 and BLS12-381) have embedding degree
12 and a sextic twist, and both build `F_p¹²` the same way:

* `F_p² = F_p[u] / (u² + 1)` (`Fp2`, `Sbpf/Syscalls/Curve/Field.lean`),
* `F_p⁶ = F_p²[v] / (v³ - ξ)` with `ξ = 9 + u` (bn254) or `1 + u` (BLS12-381),
* `F_p¹² = F_p⁶[w] / (w² - v)`, so `w⁶ = ξ`.

An element of `F_p¹²` is `c0 + c1·w` with `cᵢ = aᵢ₀ + aᵢ₁·v + aᵢ₂·v²` — the layout of
ark-ff's `Fp12` and blst's `vec384fp12` — so its coefficient of `wᵏ` is `a₀,ₖ/₂` for even
`k` and `a₁,(ₖ₋₁)/₂` for odd `k`.

`miller` computes the Miller function `f_{n,Q}(P)` of the ate pairing for `Q` on the
twist (`F_p²`, affine) and `P` on the curve over `F_p`, up to factors in proper subfields
of `F_p¹²` (vertical lines and the twist's scaling), which the final exponentiation
`(p¹² - 1) / r` removes. `finalExp f k` is `f ^ (k · (p¹² - 1) / r)`: the easy part
`(p⁶ - 1)(p² + 1)` by conjugation, inversion and the Frobenius, then the hard part
`k · (p⁴ - p² + 1) / r` by square-and-multiply.
-/

namespace Sbpf.Crypto

abbrev Fp6 := Fp2 × Fp2 × Fp2
abbrev Fp12 := Fp6 × Fp6

/-- The tower over `F_p` with the sextic non-residue `ξ` (see the module doc). -/
structure Tower where
  p : Nat
  xi : Fp2

namespace Tower

variable (T : Tower)

/-! ## `F_p²` (all values reduced mod `p`) -/

def f2add (a b : Fp2) : Fp2 := ((a.1 + b.1) % T.p, (a.2 + b.2) % T.p)
def f2sub (a b : Fp2) : Fp2 := ((a.1 + T.p - b.1) % T.p, (a.2 + T.p - b.2) % T.p)
def f2neg (a : Fp2) : Fp2 := ((T.p - a.1) % T.p, (T.p - a.2) % T.p)
def f2mul (a b : Fp2) : Fp2 := fp2Mul T.p a b
def f2inv (a : Fp2) : Fp2 := (fp2Ops T.p (0, 0)).inv a
def f2conj (a : Fp2) : Fp2 := (a.1, (T.p - a.2) % T.p)

/-! ## `F_p⁶` -/

def f6add (a b : Fp6) : Fp6 := (T.f2add a.1 b.1, T.f2add a.2.1 b.2.1, T.f2add a.2.2 b.2.2)
def f6sub (a b : Fp6) : Fp6 := (T.f2sub a.1 b.1, T.f2sub a.2.1 b.2.1, T.f2sub a.2.2 b.2.2)
def f6neg (a : Fp6) : Fp6 := (T.f2neg a.1, T.f2neg a.2.1, T.f2neg a.2.2)

def f6mul (a b : Fp6) : Fp6 :=
  let (a0, a1, a2) := a
  let (b0, b1, b2) := b
  let m := T.f2mul
  ( T.f2add (m a0 b0) (m T.xi (T.f2add (m a1 b2) (m a2 b1))),
    T.f2add (T.f2add (m a0 b1) (m a1 b0)) (m T.xi (m a2 b2)),
    T.f2add (T.f2add (m a0 b2) (m a1 b1)) (m a2 b0) )

/-- `a · v`. -/
def f6mulV (a : Fp6) : Fp6 := (T.f2mul T.xi a.2.2, a.1, a.2.1)

def f6inv (a : Fp6) : Fp6 :=
  let (a0, a1, a2) := a
  let m := T.f2mul
  let t0 := T.f2sub (m a0 a0) (m T.xi (m a1 a2))
  let t1 := T.f2sub (m T.xi (m a2 a2)) (m a0 a1)
  let t2 := T.f2sub (m a1 a1) (m a0 a2)
  let d := T.f2add (m a0 t0) (m T.xi (T.f2add (m a2 t1) (m a1 t2)))
  let di := T.f2inv d
  (m t0 di, m t1 di, m t2 di)

/-! ## `F_p¹²` -/

def zero2 : Fp2 := (0, 0)
def one : Fp12 := (((1, 0), zero2, zero2), (zero2, zero2, zero2))

def mul (a b : Fp12) : Fp12 :=
  let t0 := T.f6mul a.1 b.1
  let t1 := T.f6mul a.2 b.2
  let s := T.f6mul (T.f6add a.1 a.2) (T.f6add b.1 b.2)
  (T.f6add t0 (T.f6mulV t1), T.f6sub (T.f6sub s t0) t1)

/-- `a^(p⁶)`: `w ↦ -w`. -/
def conj (a : Fp12) : Fp12 := (a.1, T.f6neg a.2)

def inv (a : Fp12) : Fp12 :=
  let d := T.f6sub (T.f6mul a.1 a.1) (T.f6mulV (T.f6mul a.2 a.2))
  let di := T.f6inv d
  (T.f6mul a.1 di, T.f6neg (T.f6mul a.2 di))

/-- The element with coefficients `c₀ … c₅` of `w⁰ … w⁵`. -/
def ofW (c : List Fp2) : Fp12 :=
  let g := fun i => c.getD i zero2
  ((g 0, g 2, g 4), (g 1, g 3, g 5))

/-- `a^p`: conjugate every coefficient of `wᵏ` and multiply it by `w^(k(p-1)) =
ξ^(k(p-1)/6)`. -/
def frob (a : Fp12) : Fp12 :=
  let g := fun (k : Nat) (c : Fp2) => T.f2mul (T.f2conj c) (fp2Pow T.p T.xi (k * (T.p - 1) / 6))
  ((g 0 a.1.1, g 2 a.1.2.1, g 4 a.1.2.2), (g 1 a.2.1, g 3 a.2.2.1, g 5 a.2.2.2))

def powAux (b : Fp12) (e : Nat) (acc : Fp12) : Fp12 :=
  if _h : e = 0 then acc
  else powAux (T.mul b b) (e / 2) (if e % 2 = 1 then T.mul acc b else acc)
termination_by e
decreasing_by omega

def pow (b : Fp12) (e : Nat) : Fp12 := T.powAux b e Tower.one

/-- `f ^ (k · (p¹² - 1) / r)` (see the module doc). -/
def finalExp (r k : Nat) (f : Fp12) : Fp12 :=
  let f1 := T.mul (T.conj f) (T.inv f)
  let f2 := T.mul (T.frob (T.frob f1)) f1
  T.pow f2 (k * ((T.p ^ 4 - T.p ^ 2 + 1) / r))

/-! ## The Miller loop -/

/-- The bits of `n` below the top one, most significant first. -/
def lowBits (n : Nat) : List Bool :=
  ((Nat.toDigits 2 n).drop 1).map (· == '1')

/-- The line through the twist point `(x, y)` with slope `l`, untwisted and evaluated at
`P = (xP, yP)`. D-type twist (`(x, y) ↦ (x w², y w³)`, bn254): `yP - l·xP·w + (l·x - y)·w³`.
M-type twist (`(x, y) ↦ (x w⁻², y w⁻³)`, BLS12-381), times `w³`:
`(l·x - y) - l·xP·w² + yP·w³`. -/
def line (mtype : Bool) (P : Nat × Nat) (l x y : Fp2) : Fp12 :=
  let c := T.f2sub (T.f2mul l x) y
  let lx := T.f2mul l ((T.p - P.1 % T.p) % T.p, 0)
  let yP : Fp2 := (P.2 % T.p, 0)
  if mtype then ofW [c, zero2, lx, yP] else ofW [yP, lx, zero2, c]

/-- One step: the line through `R` and `S` (the tangent if `S = R`) at `P`, and `R + S`.
A vertical line (or the identity) contributes 1, which the final exponentiation would
remove anyway. -/
def lineStep (F2 : FieldOps Fp2) (mtype : Bool) (P : Nat × Nat) (R S : Pt Fp2) :
    Fp12 × Pt Fp2 :=
  match R, S with
  | .pt x1 y1, .pt x2 y2 =>
    if F2.eq x1 x2 then
      if F2.eq y1 y2 && !F2.eq y1 F2.zero then
        let x2' := T.f2mul x1 x1
        let l := T.f2mul (T.f2add x2' (T.f2add x2' x2')) (T.f2inv (T.f2add y1 y1))
        (T.line mtype P l x1 y1, R.add F2 S)
      else (Tower.one, R.add F2 S)
    else
      let l := T.f2mul (T.f2sub y2 y1) (T.f2inv (T.f2sub x2 x1))
      (T.line mtype P l x1 y1, R.add F2 S)
  | _, _ => (Tower.one, R.add F2 S)

/-- `f_{n,Q}(P)` (`n ≥ 1`) up to subfield factors (see the module doc). -/
def miller (F2 : FieldOps Fp2) (mtype : Bool) (n : Nat) (P : Nat × Nat) (Q : Pt Fp2) : Fp12 :=
  ((lowBits n).foldl (fun (acc : Fp12 × Pt Fp2) bit =>
    let (f, R) := acc
    let (l, R) := T.lineStep F2 mtype P R R
    let f := T.mul (T.mul f f) l
    if bit then
      let (l, R) := T.lineStep F2 mtype P R Q
      (T.mul f l, R)
    else (f, R)) (Tower.one, Q)).1

end Tower

end Sbpf.Crypto
