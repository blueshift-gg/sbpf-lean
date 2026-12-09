import Sbpf.Syscalls

/-!
# The syscall registry, checked by the kernel

Each of the 42 registered names hashes (murmur3, `syscallHash`) to its own constructor,
the table is complete and duplicate-free, and `sol_get_fees_sysvar` (not registered under
`disable_fees_sysvar`) is unknown. The differential test checks the same table against
the real loader's registry (`conformance/src/syscalls/mod.rs`).
-/

namespace Sbpf.Test

open Sbpf

theorem syscallOfHash_name :
    Syscall.all.all (fun sc => syscallOfHash (syscallHash sc.name) == some sc) = true := by
  decide +kernel

theorem syscall_mem_all (sc : Syscall) : sc ∈ Syscall.all := by
  cases sc <;> decide

theorem syscall_all_length : Syscall.all.length = 42 := rfl

theorem syscall_hashes_nodup : (Syscall.all.map fun sc => syscallHash sc.name).Nodup := by
  decide +kernel

theorem fees_sysvar_unknown : syscallOfHash (syscallHash "sol_get_fees_sysvar") = none := by
  decide +kernel

end Sbpf.Test

/-! The message encodings of the logging syscalls (the difftest compares the logs
byte for byte; these pin a few values in the build). -/

namespace Sbpf.Test

#guard hexAlt 0 = "0x0"
#guard hexAlt 0xdeadbeef = "0xdeadbeef"
#guard base58 (List.replicate 32 0) = "11111111111111111111111111111111"
#guard base58 [0, 0, 1] = "112"
#guard base58 [255] = "5Q"
#guard String.ofList (base64 ("hello".toUTF8.toList.map (·.toNat))) = "aGVsbG8="
#guard String.ofList (base64 ("hell".toUTF8.toList.map (·.toNat))) = "aGVsbA=="
#guard String.ofList (base64 [0xfb, 0xff]) = "+/8="
#guard validUtf8 [0xe2, 0x82, 0xac]
#guard validUtf8 [0xf0, 0x9f, 0x98, 0x80]
#guard !validUtf8 [0xed, 0xa0, 0x80]       -- a surrogate
#guard !validUtf8 [0xc0, 0x80]             -- overlong
#guard !validUtf8 [0xe0, 0x80, 0x80]       -- overlong
#guard !validUtf8 [0xf4, 0x90, 0x80, 0x80] -- above U+10FFFF
#guard !validUtf8 [0xe2, 0x82]             -- truncated
#guard clockId.length = 32

end Sbpf.Test
