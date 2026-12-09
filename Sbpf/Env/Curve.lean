import Sbpf.Env.Runtime

/-!
# Environment of curve and big-integer syscalls (group C)

Empty: every curve and big-integer primitive — including the bn254 pairing, BLS12-381
and Poseidon — is implemented concretely (`Sbpf/Syscalls/Curve/*.lean`) and the
syscalls keep no state between calls. The structures stay so that the group has a place
for fields later.
-/

namespace Sbpf

/-- Constant inputs of curve and big-integer syscalls (group C). -/
structure CurveEnv where
  deriving Inhabited

/-- Mutable state of curve and big-integer syscalls (group C). -/
structure CurveState where
  deriving Inhabited

end Sbpf
