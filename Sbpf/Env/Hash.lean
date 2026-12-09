import Sbpf.Env.Runtime

/-!
# Environment of hashes and program-derived addresses (group B)

Placeholder: no fields yet. The group that models these syscalls adds its constant inputs
(e.g. oracles) to `HashEnv` and its mutable per-run state to `HashState`, every field
with a default value, so that `{ … }` constructions of `Sbpf.State` keep working.
-/

namespace Sbpf

/-- Constant inputs of hashes and program-derived addresses (group B). -/
structure HashEnv where
  deriving Inhabited

/-- Mutable state of hashes and program-derived addresses (group B). -/
structure HashState where
  deriving Inhabited

end Sbpf
