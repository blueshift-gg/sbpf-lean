import Sbpf.Env.Runtime

/-!
# Environment of curve and big-integer syscalls (group C)

Placeholder: no fields yet. The group that models these syscalls adds its constant inputs
(e.g. oracles) to `CurveEnv` and its mutable per-run state to `CurveState`, every field
with a default value, so that `{ … }` constructions of `Sbpf.State` keep working.
-/

namespace Sbpf

/-- Constant inputs of curve and big-integer syscalls (group C). -/
structure CurveEnv where
  deriving Inhabited

/-- Mutable state of curve and big-integer syscalls (group C). -/
structure CurveState where
  deriving Inhabited

end Sbpf
