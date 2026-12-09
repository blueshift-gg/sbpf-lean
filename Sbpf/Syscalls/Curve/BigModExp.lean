import Sbpf.Constants
import Sbpf.Syscalls.Curve.Field

/-!
# Big-integer modular exponentiation (concrete)

`solana-big-mod-exp` 4.0.0 (`src/lib.rs`): all three numbers are **little-endian** byte
strings. `big_mod_exp` returns `None` unless every length is at most 512 and the
modulus is odd and greater than 1 (`validate_modulus`); otherwise the result is
`base ^ exponent mod modulus`, little-endian, zero-padded to the modulus length. (Its
special cases — exponent 0 gives 1, base 0 gives 0, base 1 or exponent 1 gives
`base mod modulus` — all agree with that since the modulus is above 1.)

The operation cost is computed by the syscall (sys/lib.rs:2286-2366), see `opCost`.
-/

namespace Sbpf.Crypto.BigModExp

/-! The limits and costs (`bigModExpMaxBytes`, `bigModExpBaseCost`,
`bigModExpCostDivisor`, `bigModExpMinExponentLength`,
`bigModExpModReductionComplexityFactor`) are in `Sbpf/Constants.lean`. -/

/-- `validate_modulus`: odd and `> 1` (empty is invalid). -/
def validModulus (m : Bytes) : Bool :=
  match m with
  | [] => false
  | b :: rest => b.toNat % 2 == 1 && (b.toNat > 1 || rest.any (· != 0))

/-- `big_mod_exp(base, exponent, modulus)`. -/
def bigModExp (base exponent modulus : Bytes) : Option Bytes :=
  if base.length ≤ bigModExpMaxBytes && exponent.length ≤ bigModExpMaxBytes &&
      modulus.length ≤ bigModExpMaxBytes &&
      validModulus modulus then
    some (leBytes modulus.length (powMod (leNat base) (leNat exponent) (leNat modulus)))
  else none

/-- `big_mod_exp_mult_complexity` (`u128` checked arithmetic; `none` on overflow or a
negative result, which lengths `≤ 512` never give). -/
def multComplexity (len : Nat) : Option Nat :=
  if len ≤ 64 then some (len * len)
  else if len ≤ 1024 then
    let v := len * len / 4 + 96 * len
    if v < 3072 then none else some (v - 3072)
  else
    let v := len * len / 16 + 480 * len
    if v < 199680 then none else some (v - 199680)

/-- `big_mod_exp_highest_set_bit_index_le`: the index of the highest set bit of a
little-endian number (`none` for zero). -/
def highestBit (bs : Bytes) : Option Nat :=
  let n := leNat bs
  if n = 0 then none else some (Nat.log2 n)

/-- `big_mod_exp_adjusted_exponent_length`. -/
def adjustedExponentLength (e : Bytes) : Nat :=
  if e.length ≤ 32 then (highestBit e).getD 0
  else (e.length - 32) * 8 + (highestBit (e.drop (e.length - 32))).getD 0

/-- `big_mod_exp_is_one_le`. -/
def isOne (e : Bytes) : Bool :=
  match e with
  | b :: rest => b == 1 && rest.all (· == 0)
  | [] => false

/-- `big_mod_exp_operation_cost(189, params, exponent)`: `none` when it does not fit
a `u64` (or the `u128` arithmetic overflows). -/
def opCost (baseLen modulusLen : Nat) (exponent : Bytes) : Option Nat := do
  let mc ← multComplexity (max baseLen modulusLen)
  let oc :=
    if isOne exponent then mc * bigModExpModReductionComplexityFactor
    else mc * max (adjustedExponentLength exponent) bigModExpMinExponentLength
  if oc ≥ 2 ^ 128 then none
  let c := (oc + (bigModExpCostDivisor - 1)) / bigModExpCostDivisor
  if c > u64Max then none else some c

end Sbpf.Crypto.BigModExp
