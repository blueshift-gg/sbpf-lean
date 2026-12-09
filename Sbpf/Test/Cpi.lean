import Sbpf.Syscalls
import Sbpf.Run.Json

/-!
# Cross-program invocation: pinned values

SHA-256 (FIPS 180-4 test vectors), and `create_program_address` against values computed
by `solana-pubkey` 4.3.0 (`Pubkey::create_program_address` with program id `[2; 32]`):
two valid program addresses and four seed sets whose hash is an ed25519 point
(`InvalidSeeds`). The differential test checks the rest against the runtime.
-/

namespace Sbpf.Test

open Sbpf Sbpf.Cpi

def hexOf (bs : Bytes) : String := Run.toHex bs

#guard hexOf (sha256 []) = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard hexOf (sha256 (strBytes "abc")) =
  "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard hexOf (sha256 (strBytes "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")) =
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
-- 64 bytes: the padding takes a block of its own
#guard hexOf (sha256 (List.replicate 64 (BitVec.ofNat 8 0x61))) =
  "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb"

def pid2 : Bytes := List.replicate 32 2

#guard (createProgramAddress [strBytes "hello"] pid2).map hexOf =
  some "dd8175b7c2e49990a1befaf18d405f7720ee3c021cee4e38ec1c5115b57c55dd"
#guard (createProgramAddress [strBytes "y"] pid2).map hexOf =
  some "7a71b2228c5453db4c14b501e86b9317c8d76251f14a69503b3eca4128871cea"
#guard createProgramAddress [[], [1, 2, 3]] pid2 = none
#guard createProgramAddress [strBytes "vault", [255]] pid2 = none
#guard createProgramAddress [strBytes "x"] pid2 = none
#guard createProgramAddress [strBytes "z"] pid2 = none
-- the limits
#guard createProgramAddress (List.replicate 17 []) pid2 = none
#guard createProgramAddress [List.replicate 33 0] pid2 = none
-- the ed25519 base point's y (4/5) is a curve point; y = 2 is not
#guard isCurvePoint (leBytes 32 (4 * powMod 5 (fieldP - 2) fieldP % fieldP))
#guard !isCurvePoint (leBytes 32 2)
#guard isCurvePoint (leBytes 32 1)

#guard b58 nativeLoaderId = "NativeLoader1111111111111111111111111111111"
#guard b58 bpfLoaderUpgradeableId = "BPFLoaderUpgradeab1e11111111111111111111111"
#guard b58 bpfLoaderId = "BPFLoader2111111111111111111111111111111111"
#guard b58 bpfLoaderDeprecatedId = "BPFLoader1111111111111111111111111111111111"

end Sbpf.Test
