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
