import Sbpf.Env.Runtime

/-!
# Environment of hashes and program-derived addresses (group B)

Empty: the hash functions and the curve check are implemented concretely
(`Sbpf/Syscalls/Hash.lean`, `Sbpf/Syscalls/Pda.lean`) and the syscalls keep no state
between calls. The structures stay so that the group has a place for fields later.
-/

namespace Sbpf

/-- Constant inputs of hashes and program-derived addresses (group B). -/
structure HashEnv where
  deriving Inhabited

/-- Mutable state of hashes and program-derived addresses (group B). -/
structure HashState where
  deriving Inhabited

end Sbpf
