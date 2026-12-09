import Sbpf.Syscalls
import Sbpf.Run.Json

/-!
# Cross-program invocation: pinned values

The signers' `create_program_address` (group B's `Sbpf.Crypto`) against values computed
by `solana-pubkey` 4.3.0 (`Pubkey::create_program_address` with program id `[2; 32]`):
two valid program addresses and four seed sets whose hash is an ed25519 point
(`InvalidSeeds`). The differential test checks the rest against the runtime.
-/

namespace Sbpf.Test

open Sbpf Sbpf.Cpi

def hexOf (bs : Bytes) : String := Run.toHex bs

def pid2 : Bytes := List.replicate 32 2

#guard (Crypto.createProgramAddress [strBytes "hello"] pid2).map hexOf =
  some "dd8175b7c2e49990a1befaf18d405f7720ee3c021cee4e38ec1c5115b57c55dd"
#guard (Crypto.createProgramAddress [strBytes "y"] pid2).map hexOf =
  some "7a71b2228c5453db4c14b501e86b9317c8d76251f14a69503b3eca4128871cea"
#guard Crypto.createProgramAddress [[], [1, 2, 3]] pid2 = none
#guard Crypto.createProgramAddress [strBytes "vault", [255]] pid2 = none
#guard Crypto.createProgramAddress [strBytes "x"] pid2 = none
#guard Crypto.createProgramAddress [strBytes "z"] pid2 = none
-- the limits
#guard Crypto.createProgramAddress (List.replicate 17 []) pid2 = none
#guard Crypto.createProgramAddress [List.replicate 33 0] pid2 = none
#guard b58 nativeLoaderId = "NativeLoader1111111111111111111111111111111"
#guard b58 bpfLoaderUpgradeableId = "BPFLoaderUpgradeab1e11111111111111111111111"
#guard b58 bpfLoaderId = "BPFLoader2111111111111111111111111111111111"
#guard b58 bpfLoaderDeprecatedId = "BPFLoader1111111111111111111111111111111111"

end Sbpf.Test
