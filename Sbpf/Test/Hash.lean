import Sbpf.Syscalls.Pda

/-!
# The hash functions and the curve check of group B, on known vectors

FIPS 180-4 / NIST vectors for SHA-256 and SHA-512, the Keccak team's Keccak-256 vectors
(original padding, as `sha3::Keccak256`), the BLAKE3 reference vectors, and the program
addresses of `test_create_program_address` (solana-syscalls 4.3.0 lib.rs:5979-6075). The
differential test checks the same functions against the Rust crates on random inputs;
these pin a few values in the build (`#guard` evaluates them; the kernel is not
involved, so they cost nothing at proof time).
-/

namespace Sbpf.Test

open Sbpf Crypto

/-- Lowercase hex of a byte array. -/
def hex (a : ByteArray) : String :=
  String.join (a.toList.map fun b =>
    let n := b.toNat
    String.ofList [Nat.digitChar (n / 16), Nat.digitChar (n % 16)])

def str (s : String) : ByteArray := s.toUTF8

def rep (n : Nat) (b : UInt8) : ByteArray := ⟨(List.replicate n b).toArray⟩

-- SHA-256
#guard hex (sha256 (str "")) = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard hex (sha256 (str "abc")) = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard hex (sha256 (str "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")) =
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
#guard hex (sha256 (rep 1000 0x61)) = "41edece42d63e8d9bf515a9ba6932e1c20cbc9f5a5d134645adb5db1b9737ea3"

-- SHA-512
#guard hex (sha512 (str "")) =
  "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce" ++
  "47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e"
#guard hex (sha512 (str "abc")) =
  "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a" ++
  "2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"
#guard hex (sha512 (rep 1000 0x61)) =
  "67ba5535a46e3f86dbfbed8cbbaf0125c76ed549ff8b0b9e03e0c88cf90fa634" ++
  "fa7b12b47d77b694de488ace8d9a65967dc96df599727d3292a8d9d447709c97"

-- Keccak-256 (original padding, not SHA3-256)
#guard hex (keccak256 (str "")) = "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"
#guard hex (keccak256 (str "abc")) = "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45"
-- around the rate (136 bytes: one-byte padding 0x81 at 135; from `sha3` 0.10.9)
#guard hex (keccak256 (rep 135 7)) = "316ef5fac392334013c099d269106bf60e177aa75b6b3e0ccefc0cd19ef6adb2"
#guard hex (keccak256 (rep 136 7)) = "fe7b19f0a766c96fdae42d45fa0de3423bfe68a710492afee13853eb6004d9c4"
#guard hex (keccak256 (rep 137 7)) = "3c6a2e16e744148c29f3367513abb9736f8c108b9d1ebf928f065f51a1cd3374"
#guard hex (keccak256 (rep 272 7)) = "b87ea078c26acee4fd7c5835f09ee72f695b731a2fce79480bbf0cc8e0a47ddc"

-- BLAKE3
#guard hex (blake3 (str "")) = "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
#guard hex (blake3 (str "abc")) = "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85"
-- one chunk, two, a full two-chunk tree, an unbalanced tree (from `blake3` 1.8.5)
#guard hex (blake3 (rep 1024 1)) = "88dba6ea92dd3ced3c319072cc2c814c7b8eb3269b920ac8c83e6b5c33699420"
#guard hex (blake3 (rep 1025 1)) = "12884aded41fee91011dc8bf67d530dac52c8a477de1071856f91b9be2042b27"
#guard hex (blake3 (rep 2048 2)) = "2c3465f993eca019e0de8d085ac02284d0f1e9ad592e0fda9b6f33ee7ecf8adb"
#guard hex (blake3 (rep 3073 3)) = "b51d2950f78ca35e592c4e35b279e615859d8c1645e13cd8df20a354ed6b31c5"
#guard hex (blake3 (rep 5000 7)) = "a6f502f83772988f36feb7c624436dbb01061fcaf6685649b3e20eb4aedff11a"

-- The curve check: d, small y, the base point (y = 4/5), non-canonical y ≥ p, the sign bit.
theorem edwardsD_spec : edwardsD * 121666 % p25519 = p25519 - 121665 := by decide +kernel
def yBytes (y : Nat) : ByteArray := ⟨((List.range 32).map fun k => (y / 256 ^ k).toUInt8).toArray⟩
#guard [0, 1, 2, 3, 4, 5].map (onCurve ∘ yBytes) = [true, true, false, true, true, true]
#guard [p25519 - 1, p25519, p25519 + 1, p25519 + 2, 2 ^ 255 - 1].map (onCurve ∘ yBytes) =
  [true, true, true, false, true]
#guard onCurve (yBytes (2 ^ 255 + 2)) = false   -- the sign bit is ignored
#guard onCurve (yBytes (2 ^ 255 + 1)) = true    -- x = 0 with the sign bit set
#guard onCurve (yBytes (4 * powMod 5 (p25519 - 2) p25519 % p25519))

-- Program addresses (`test_create_program_address`), with program id
-- `BPFLoaderUpgradeab1e11111111111111111111111`.
def upgradeable : Bytes := [2, 168, 246, 145, 78, 136, 161, 176, 226, 16, 21, 62, 247, 99, 174,
  43, 0, 194, 185, 61, 22, 193, 36, 210, 192, 83, 122, 16, 4, 128, 0, 0]
def seedPubkey : Bytes := [6, 146, 22, 253, 104, 104, 101, 33, 142, 39, 92, 160, 151, 134, 69,
  132, 93, 139, 182, 26, 37, 18, 113, 241, 23, 63, 138, 200, 0, 0, 0, 0]
def pda (seeds : List Bytes) : Option String :=
  (Crypto.createProgramAddress seeds upgradeable).map fun a => base58 (a.map (·.toNat))
#guard pda [[], [1]] = some "BwqrghZA2htAcqq8dzP1WDAhTXYTYWj7CHxF5j7TDBAe"
#guard pda [strBytes "☉", [0]] = some "13yWmRpaTR4r5nAktwLqMpRNr28tnVUZw26rTvPSSB19"
#guard pda [strBytes "Talking", strBytes "Squirrels"] = some "2fnQrngrQT4SeLcdToJAD96phoEjNL2man2kfRLCASVk"
#guard pda [seedPubkey, [1]] = some "976ymqVnfE32QFe6NfGDctSvVa36LWnvYxhU6G2232YL"
#guard (pda [List.replicate 32 0]).isSome
#guard pda [List.replicate 33 127] = none
#guard (pda ((List.range 16).map fun k => [BitVec.ofNat 8 (k + 1)])).isSome
#guard pda ((List.range 17).map fun k => [BitVec.ofNat 8 (k + 1)]) = none

end Sbpf.Test
