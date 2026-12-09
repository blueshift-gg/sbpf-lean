import Sbpf.Env.Runtime

/-!
# Environment of the serialized input (group E)

Placeholder: no fields yet. The group that models these syscalls adds its constant inputs
(e.g. oracles) to `InputEnv` and its mutable per-run state to `InputState`, every field
with a default value, so that `{ … }` constructions of `Sbpf.State` keep working.
-/

namespace Sbpf

/-- Constant inputs of the serialized input (group E). -/
structure InputEnv where
  deriving Inhabited

/-- Mutable state of the serialized input (group E). -/
structure InputState where
  deriving Inhabited

end Sbpf
