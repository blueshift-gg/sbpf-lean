import Sbpf.Syscalls.Curve

/-!
# The concrete curve and big-integer mathematics on known values

The differential test checks these functions against the Rust crates on many inputs;
these pin a few published values in the build (`#guard` runs them at elaboration).
-/

namespace Sbpf.Test

open Sbpf Crypto

/-- Bytes of a hex string (test helper). -/
def hx (s : String) : Bytes :=
  let d := fun (c : Char) => if c ≤ '9' then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
  (List.range (s.length / 2)).map fun i =>
    BitVec.ofNat 8 (16 * d (s.toList.getD (2 * i) '0') + d (s.toList.getD (2 * i + 1) '0'))

/-! ## Field helpers -/

#guard powMod 3 5 7 = 5
#guard powMod 2 0 7 = 1
#guard beNat (beBytes 32 123456789) = 123456789
#guard revChunks 2 [1, 2, 3, 4] = [2, 1, 4, 3]

/-! ## Curve25519 (RFC 8032 base point, RFC 9496 test vectors) -/

-- the constants: SQRT_M1² = -1, INVSQRT_A_MINUS_D² · (-1 - d) = 1
#guard Ed25519.fmul Ed25519.sqrtM1 Ed25519.sqrtM1 = Ed25519.P - 1
#guard Ed25519.fmul (Ed25519.fmul Ed25519.invsqrtAMinusD Ed25519.invsqrtAMinusD)
    (Ed25519.fsub (Ed25519.P - 1) Ed25519.D) = 1

def edB : Bytes := hx "5866666666666666666666666666666666666666666666666666666666666666"
def edB2 : Bytes := hx "c9a3f86aae465f0e56513864510f3997561fa2c9e85ea21dc2292309f3cd6022"
def ristB : Bytes := hx "e2f2ae0a6abc4e71a884a961c500515f58e30b6aa582dd8db6a65945e08d2d76"
def ristB2 : Bytes := hx "6a493210f7499cd17fecb510ae0cea23a110e8d5b901f8acadd3095c73a3b919"
def ristB3 : Bytes := hx "94741f5d5d52755ece4f23f044ee27d5d1ea1e2bd196b462166b16152a9d0259"

#guard Ed25519.validate false edB
#guard Ed25519.addOp false edB edB = some edB2
#guard Ed25519.mulOp false (leBytes 32 2) edB = some edB2
#guard Ed25519.subOp false edB2 edB = some edB
#guard Ed25519.mulOp false (leBytes 32 Ed25519.L) edB = none
#guard Ed25519.msmOp false [] [] = some (leBytes 32 1)
#guard Ed25519.validate true ristB
#guard Ed25519.addOp true ristB ristB = some ristB2
#guard Ed25519.mulOp true (leBytes 32 3) ristB = some ristB3
#guard Ed25519.msmOp true [leBytes 32 1, leBytes 32 2] [ristB, ristB] = some ristB3
#guard Ed25519.msmOp true [] [] = some (List.replicate 32 0)
-- non-canonical and negative Ristretto encodings (RFC 9496 §A.2)
#guard !Ed25519.validate true
  (hx "00ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff")
#guard !Ed25519.validate true
  (hx "0100000000000000000000000000000000000000000000000000000000000000")

/-! ## secp256k1 -/

#guard (Pt.mul Secp256k1.F 2 Secp256k1.G) matches .pt 0xc6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5 _
#guard Secp256k1.recover (List.replicate 32 1) 4 (List.replicate 64 1) matches .error 2
#guard Secp256k1.recover (List.replicate 32 1) 0 (List.replicate 64 0) matches .error 3

/-! ## bn254 -/

#guard (Pt.mul Bn254.F1 2 (.pt 1 2)) ==
  .pt 1368015179489954701390400359078579693043519447331113978918064868415326638035
    9918110051302171585080402603319702774565515993150576347155970296011118125764

def g2Gen : Pt Fp2 :=
  .pt (10857046999023057135944570762232829481370756359578518086990519993285655852781,
       11559732032986387107991004021392285783925812861821192530917403151452391805634)
      (8495653923123431417604973247489272438418190587263600148770280649306958101930,
       4082367875863433681332203403145435568316851327593401208105741076214120093531)

#guard g2Gen.onCurve Bn254.F2
#guard Pt.mul Bn254.F2 Bn254.R g2Gen == .inf
-- compress then decompress the generators (both byte orders)
#guard (do let c ← Bn254.g1Compress false (Bn254.g1Bytes (.pt 1 2)); Bn254.g1Decompress false c)
  = some (Bn254.g1Bytes (.pt 1 2))
#guard (do let c ← Bn254.g2Compress true (Bn254.conv true 64 (Bn254.g2Bytes g2Gen))
           Bn254.g2Decompress true c)
  = some (Bn254.conv true 64 (Bn254.g2Bytes g2Gen))

/-! ## Big-integer modular exponentiation -/

#guard BigModExp.bigModExp [3] [5] [7, 0] = some [5, 0]
#guard BigModExp.bigModExp [3] [] [7] = some [1]
#guard BigModExp.bigModExp [3] [5] [8] = none
#guard BigModExp.bigModExp [3] [5] [1, 0] = none
#guard BigModExp.opCost 32 32 [1] = some ((32 * 32 * 15 + 188) / 189)
#guard BigModExp.opCost 1 1 [] = some 1

end Sbpf.Test
