import Sbpf.Syscalls.Curve.Field

/-!
# secp256k1 public-key recovery (concrete)

`libsecp256k1` 0.7.2 (`src/lib.rs`: `Message::parse_slice`, `RecoveryId::parse`,
`Signature::parse_standard_slice`, `recover`; `libsecp256k1-core-0.3.0/src/ecdsa.rs:58-103`,
`recover_raw`), as `sol_secp256k1_recover` calls it (sys/lib.rs:911-977):

* the message hash is a 32-byte big-endian scalar, **reduced** mod `n` (overflow is
  fine, so `InvalidHash` cannot happen);
* `r` and `s` are 32-byte big-endian and must both be `< n` (`parse_standard`: high-`s`
  signatures are accepted, there is no malleability check);
* `recover_raw`: `r = 0` or `s = 0` fails; with recovery-id bit 1 the x coordinate of
  `R` is `r + n`, which must be `< p` (`r < p - n`); `R` must exist with the y parity of
  bit 0; `Q = r⁻¹(s·R - m·G)`; `Q = O` fails. The result is `Q`'s `x ‖ y` (big-endian,
  64 bytes: the uncompressed key without its `0x04` tag).
-/

namespace Sbpf.Crypto.Secp256k1

def P : Nat := 2 ^ 256 - 2 ^ 32 - 977
def N : Nat := 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
def G : Pt Nat :=
  .pt 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798
    0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8

def F : FieldOps Nat := fpOps P 7

/-- Why recovery fails, as `Secp256k1RecoverError` (the syscall's `r0`). -/
def invalidRecoveryId : Nat := 2
def invalidSignature : Nat := 3

/-- Recover the public key from the 32-byte hash, the recovery id (`r2` as a `u64`) and
the 64-byte signature: the 64 bytes `x ‖ y`, or the error code. -/
def recover (hash : Bytes) (recId : Nat) (sig : Bytes) : Except Nat Bytes := do
  -- `recovery_id_val.try_into::<u8>()`, then `RecoveryId::parse` (`< 4`)
  if recId ≥ 4 then throw invalidRecoveryId
  let r := beNat (slice sig 0 32)
  let s := beNat (slice sig 32 32)
  if r ≥ N || s ≥ N then throw invalidSignature
  let m := beNat hash % N
  if r == 0 || s == 0 then throw invalidSignature
  let fx ← if recId / 2 % 2 == 1 then
      (if r ≥ P - N then throw invalidSignature else pure (r + N))
    else pure r
  let some y := sqrt3mod4 P ((fx * fx % P * fx + 7) % P) | throw invalidSignature
  let y := if y % 2 == recId % 2 then y else (P - y) % P
  let rn := powMod r (N - 2) N
  let u1 := (N - rn * m % N) % N
  let u2 := rn * s % N
  match (Pt.mul F u2 (.pt fx y)).add F (Pt.mul F u1 G) with
  | .inf => throw invalidSignature
  | .pt x y => return beBytes 32 x ++ beBytes 32 y

end Sbpf.Crypto.Secp256k1
