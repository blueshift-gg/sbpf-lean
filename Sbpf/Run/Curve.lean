import Sbpf.Run.Json

/-!
# `sbpf-run`: the `CurveEnv` part of a case's environment

TODO: placeholder (`CurveEnv` has no fields yet). The group that adds fields to
`CurveEnv`/`CurveState` reads them here from the case's `env.curve` object and
reports anything observable in `output`.
-/

namespace Sbpf.Run.Curve

open Lean (Json)

def parseEnv (_ : Json) : Except String CurveEnv := pure {}

/-- Extra fields of the outcome, from the final state. -/
def output (_ : State) : List (String × Json) := []

end Sbpf.Run.Curve
