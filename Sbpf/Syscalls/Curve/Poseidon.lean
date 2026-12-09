import Sbpf.Syscalls.Curve.Bn254

/-!
# Poseidon over the bn254 scalar field (concrete)

What `solana-poseidon` 4.0.0 `hashv(Bn254X5, endianness, vals)` computes with
`light-poseidon` 0.4.0 (`Poseidon::<Fr>::new_circom(n)`, `hash_bytes_{be,le}`; sources:
`light-poseidon-0.4.0/src/{lib.rs,parameters/bn254_x5.rs}`): the circom-compatible
Poseidon permutation over `F_r` (`r` the bn254 group order) with `x⁵` S-boxes, width
`t = n + 1` (2 … 13), 8 full rounds and the partial rounds of `partialRounds`; the state
starts as `0 ‖ inputs` and the hash is the first element after the permutation.

**The parameters are generated here**, not embedded: light-poseidon's tables were
produced by the Poseidon reference script `generate_parameters_grain.sage 1 0 254 t 8
R_P p` (its file header), and `params` runs that procedure — the Grain LFSR seeded with
the parameters, 160 discarded bits, self-shrinking output; `(8 + R_P)·t` round constants
of 254 bits each, rejecting values `≥ r`; then `2t` more values (reduced mod `r`)
`x₀ … x_{t-1}, y₀ … y_{t-1}` and the Cauchy MDS matrix `M[i][j] = 1 / (xᵢ + yⱼ)`. The
script would resample the matrix if the values repeated, a sum were 0, or a security
check (its algorithms 1-3) failed; for t = 2 … 13 none of that happens (the generated
tables equal light-poseidon's, which the differential test confirms for every width).

**Input checks** (`hash_bytes_*`, `new_circom`): `n = 0` (width 1) fails; every input
must be exactly 32 bytes, and its value (big- or little-endian) `< r`. The hash is
written as 32 bytes in the same byte order.
-/

namespace Sbpf.Crypto.Poseidon

/-- The field: the bn254 group order. -/
def P : Nat := Bn254.R

/-- `R_P` for widths 2 … 13 (`PARTIAL_ROUNDS`). -/
def partialRounds : List Nat := [56, 57, 56, 60, 60, 63, 64, 63, 60, 66, 60, 65]

def fullRounds : Nat := 8

/-! ## The Grain LFSR (80 bits; bit `i` of the state is the script's `bit_sequence[i]`) -/

structure Grain where
  lo : UInt64
  hi : UInt64

/-- One shift: the new bit is `b₆₂ ⊕ b₅₁ ⊕ b₃₈ ⊕ b₂₃ ⊕ b₁₃ ⊕ b₀`, appended at bit 79. -/
def Grain.step (g : Grain) : Grain × Bool :=
  let s := g.lo
  let b := ((s >>> 62) ^^^ (s >>> 51) ^^^ (s >>> 38) ^^^ (s >>> 23) ^^^ (s >>> 13) ^^^ s) &&& 1
  (⟨(s >>> 1) ||| ((g.hi &&& 1) <<< 63), (g.hi >>> 1) ||| (b <<< 15)⟩, b == 1)

/-- `w`-bit big-endian bits of `v`. -/
def bitsOf (w v : Nat) : List Bool := (List.range w).reverse.map fun i => v / 2 ^ i % 2 == 1

def Grain.ofBits (bs : List Bool) : Grain :=
  let v := (bs.zipIdx).foldl (fun acc (b, i) => if b then acc ||| (1 <<< i) else acc) 0
  ⟨UInt64.ofNat (v % 2 ^ 64), UInt64.ofNat (v / 2 ^ 64)⟩

def Grain.skip : Nat → Grain → Grain
  | 0, g => g
  | n + 1, g => Grain.skip n (g.step.1)

/-- The seeded generator for width `t` with `rp` partial rounds, after 160 shifts. -/
def Grain.init (t rp : Nat) : Grain :=
  Grain.skip 160 (Grain.ofBits (bitsOf 2 1 ++ bitsOf 4 0 ++ bitsOf 12 254 ++ bitsOf 12 t ++
    bitsOf 10 fullRounds ++ bitsOf 10 rp ++ List.replicate 30 true))

/-- One output bit (self-shrinking: pairs `(a, b)`, emit `b` when `a = 1`). The fuel
bounds the run of discarded pairs; it is never reached for these parameters. -/
def Grain.bit : Nat → Grain → Grain × Bool
  | 0, g => (g, false)
  | fuel + 1, g =>
    let (g, a) := g.step
    let (g, b) := g.step
    if a then (g, b) else Grain.bit fuel g

/-- `k ≤ 64` bits as a `UInt64` (first bit most significant). -/
def Grain.word : Nat → Grain → UInt64 → Grain × UInt64
  | 0, g, acc => (g, acc)
  | k + 1, g, acc =>
    let (g, b) := Grain.bit 256 g
    Grain.word k g ((acc <<< 1) ||| (if b then 1 else 0))

/-- `grain_random_bits(n)`: `n` bits as a big-endian integer. -/
def Grain.nat (n : Nat) (g : Grain) : Grain × Nat :=
  if _h : n ≤ 64 then
    let (g, w) := Grain.word n g 0
    (g, w.toNat)
  else
    let (g, hi) := Grain.nat (n - 64) g
    let (g, w) := Grain.word 64 g 0
    (g, hi * 2 ^ 64 + w.toNat)
termination_by n
decreasing_by omega

/-- A round constant: 254-bit values until one is `< r`. -/
def Grain.below : Nat → Grain → Grain × Nat
  | 0, g => (g, 0)
  | fuel + 1, g =>
    let (g, v) := Grain.nat 254 g
    if v < P then (g, v) else Grain.below fuel g

/-- `k` values of `f`, in order. -/
def Grain.many (f : Grain → Grain × Nat) : Nat → Grain → Array Nat → Grain × Array Nat
  | 0, g, acc => (g, acc)
  | k + 1, g, acc =>
    let (g, v) := f g
    Grain.many f k g (acc.push v)

/-- The round constants (`(8 + R_P)·t`, round-major) and the MDS matrix of width `t`. -/
def params (t : Nat) : Array Nat × Array (Array Nat) :=
  let rp := partialRounds.getD (t - 2) 0
  let g := Grain.init t rp
  let (g, ark) := Grain.many (Grain.below 64) ((fullRounds + rp) * t) g #[]
  let (_, xy) := Grain.many (fun g => let (g, v) := Grain.nat 254 g; (g, v % P)) (2 * t) g #[]
  let mds := (Array.range t).map fun i => (Array.range t).map fun j =>
    powMod ((xy[i]! + xy[t + j]!) % P) (P - 2) P
  (ark, mds)

/-! ## The permutation -/

def sbox (a : Nat) : Nat := let a2 := a * a % P; a2 * a2 % P * a % P

/-- The permutation of width `t = state.size` (`Poseidon::hash`): per round add the
constants, the S-box (all elements in the first and last 4 rounds, the first one in the
`R_P` partial rounds between), multiply by the MDS matrix. -/
def permute (state : Array Nat) : Array Nat :=
  let t := state.size
  let rp := partialRounds.getD (t - 2) 0
  let (ark, mds) := params t
  let half := fullRounds / 2
  (List.range (fullRounds + rp)).foldl (fun st round =>
    let st := st.mapIdx fun i a => (a + ark[round * t + i]!) % P
    let st := if round < half ∨ round ≥ half + rp then st.map sbox
      else st.modify 0 sbox
    mds.map fun row => (row.zip st).foldl (fun acc (m, a) => (acc + m * a) % P) 0) state

/-- `hashv(Bn254X5, endianness, vals)` (`be`: big-endian); `none`: an error. -/
def hashv (be : Bool) (vals : List Bytes) : Option Bytes := do
  if vals.isEmpty || vals.length > poseidonMaxInputs then none
  let xs ← vals.mapM fun v => do
    if v.length != 32 then none
    let x := if be then beNat v else leNat v
    if x < P then some x else none
  let h := (permute (#[0] ++ xs.toArray))[0]!
  return if be then beBytes 32 h else leBytes 32 h

end Sbpf.Crypto.Poseidon
