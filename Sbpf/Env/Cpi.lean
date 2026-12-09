import Sbpf.Env.Runtime

/-!
# Environment of cross-program invocation (group D)

Placeholder: no fields yet. The group that models these syscalls adds its constant inputs
(e.g. oracles) to `CpiEnv` and its mutable per-run state to `CpiState`, every field
with a default value, so that `{ … }` constructions of `Sbpf.State` keep working.
-/

namespace Sbpf

/-- Constant inputs of cross-program invocation (group D). -/
structure CpiEnv where
  deriving Inhabited

/-- Mutable state of cross-program invocation (group D). -/
structure CpiState where
  deriving Inhabited

end Sbpf
