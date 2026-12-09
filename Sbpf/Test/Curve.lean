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

/-! ## bn254 pairing -/

def bnG1 : Bytes := Bn254.g1Bytes (.pt 1 2)
def bnNegG1 : Bytes := Bn254.g1Bytes (.pt 1 (Bn254.P - 2))
def bnG2 : Bytes := Bn254.g2Bytes g2Gen

-- non-degenerate: e(G1, G2) ≠ 1 (so the product check agrees with ark's, see `Bn254`)
#guard Bn254.tower.finalExp Bn254.R 1
  (Bn254.tower.miller Bn254.F2 false Bn254.ateLoop (1, 2) g2Gen) != Tower.one
-- e(G1, G2) · e(-G1, G2) = 1; e(G1, G2)² ≠ 1; no pairs: 1
#guard Bn254.pairing false (bnG1 ++ bnG2 ++ bnNegG1 ++ bnG2) = some (leBytes 32 1)
#guard Bn254.pairing false (bnG1 ++ bnG2 ++ bnG1 ++ bnG2) = some (leBytes 32 0)
#guard Bn254.pairing true [] = some (beBytes 32 1)
#guard Bn254.pairing false (List.replicate 191 0) = none

/-! ## BLS12-381 (generators from blstrs; the Gt value from `bls12_381_pairing_map`) -/

def blsG1 : Bytes := hx (
  "17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aef" ++
  "fb3af00adb22c6bb08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3ed" ++
  "d03cc744a2888ae40caa232946c5e7e1")
def blsG2 : Bytes := hx (
  "13e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57" ++
  "e5ac7d055d042b7e024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d177" ++
  "0bac0326a805bbefd48056c8c121bdb80606c4a02ea734cc32acd2b02bc28b99cb3e287e85a763af" ++
  "267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be0ce5d527727d6e118cc9cdc6da2e351a" ++
  "adfd9baa8cbdd3a76d429a695160d12c923ac9cc3baca289e193548608b82801")
def blsGt : Bytes := hx (
  "0f41e58663bf08cf068672cbd01a7ec73baca4d72ca93544deff686bfd6df543d48eaa24afe47e1e" ++
  "fde449383b67663104c581234d086a9902249b64728ffd21a189e87935a954051c7cdba7b3872629" ++
  "a4fafc05066245cb9108f0242d0fe3ef03350f55a7aefcd3c31b4fcb6ce5771cc6a0e9786ab59733" ++
  "20c806ad360829107ba810c5a09ffdd9be2291a0c25a99a211b8b424cd48bf38fcef68083b0b0ec5" ++
  "c81a93b330ee1a677d0d15ff7b984e8978ef48881e32fac91b93b47333e2ba5706fba23eb7c5af0d" ++
  "9f80940ca771b6ffd5857baaf222eb95a7d2809d61bfe02e1bfd1b68ff02f0b8102ae1c2d5d5ab1a" ++
  "19f26337d205fb469cd6bd15c3d5a04dc88784fbb3d0b2dbdea54d43b2b73f2cbb12d58386a8703e" ++
  "0f948226e47ee89d018107154f25a764bd3c79937a45b84546da634b8f6be14a8061e55cceba478b" ++
  "23f7dacaa35c8ca78beae9624045b4b601b2f522473d171391125ba84dc4007cfbf2f8da752f7c74" ++
  "185203fcca589ac719c34dffbbaad8431dad1c1fb597aaa5193502b86edb8857c273fa075a505129" ++
  "37e0794e1e65a7617c90d8bd66065b1fffe51d7a579973b1315021ec3c19934f1368bb445c7c2d20" ++
  "9703f239689ce34c0378a68e72a6b3b216da0e22a5031b54ddff57309396b38c881c4c849ec23e87" ++
  "089a1c5b46e5110b86750ec6a532348868a84045483c92b7af5af689452eafabf1a8943e50439f1d" ++
  "59882a98eaa0170f1250ebd871fc0a92a7b2d83168d0d727272d441befa15c503dd8e90ce98db3e7" ++
  "b6d194f60839c508a84305aaca1789b6")
/-- The compressed generators (Zcash format). -/
def blsG1c : Bytes := hx (
  "97f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb")

#guard Bls12381.validate false true blsG1
#guard Bls12381.validate true true blsG2
#guard Bls12381.validate false false (Bls12381.conv false false blsG1)
#guard Bls12381.validate true false (Bls12381.conv true false blsG2)
-- the identity is valid; all zeros is not (not on the curve); x = p is not
#guard Bls12381.validate false true (0x40 :: List.replicate 95 0)
#guard !Bls12381.validate false true (List.replicate 96 0)
#guard !Bls12381.validate false true (beBytes 48 Bls12381.P ++ blsG1.drop 48)
-- a compression flag on an uncompressed point is rejected
#guard !Bls12381.validate false true (blsG1.set 0 (blsG1.headD 0 ||| 0x80))
#guard Bls12381.decompress false true blsG1c = some blsG1
#guard Bls12381.addSub false false true blsG1 blsG1 = Bls12381.mul false true (beBytes 32 2) blsG1
#guard Bls12381.addSub true false true blsG2 blsG2 = Bls12381.mul true true (beBytes 32 2) blsG2
#guard Bls12381.addSub false true true blsG1 blsG1 = some (0x40 :: List.replicate 95 0)
#guard Bls12381.mul false true (beBytes 32 Bls12381.R) blsG1 = none
#guard Bls12381.pairingMap true [blsG1] [blsG2] = some blsGt
#guard Bls12381.pairingMap false [] [] = some (Bls12381.gtBytes false Tower.one)
#guard (Bls12381.gtBytes true Tower.one).getLast? = some 1

/-! ## Poseidon (solana-poseidon's tests) -/

#guard Poseidon.hashv true [List.replicate 32 1] = some (hx
  "05bface581ee6177cc19c6c56363a68882f11e8407ac639db991e0d27f1b75e6")
#guard Poseidon.hashv false [List.replicate 32 1] = some (hx
  "e6751b7fd2e091b99d63ac07841ef18288a66363c5c619cc7761ee81e5acbf05")
#guard Poseidon.hashv true [List.replicate 32 1, List.replicate 32 2] = some (hx
  "0d54e1938f8a8c1c7deb5e0355f26319207b84fe9ca2ce1b26e735c829821990")
#guard Poseidon.hashv true [] = none
#guard Poseidon.hashv true [List.replicate 31 1] = none
#guard Poseidon.hashv true [List.replicate 32 0xff] = none

/-! ## Big-integer modular exponentiation -/

#guard BigModExp.bigModExp [3] [5] [7, 0] = some [5, 0]
#guard BigModExp.bigModExp [3] [] [7] = some [1]
#guard BigModExp.bigModExp [3] [5] [8] = none
#guard BigModExp.bigModExp [3] [5] [1, 0] = none
#guard BigModExp.opCost 32 32 [1] = some ((32 * 32 * 15 + 188) / 189)
#guard BigModExp.opCost 1 1 [] = some 1

end Sbpf.Test
