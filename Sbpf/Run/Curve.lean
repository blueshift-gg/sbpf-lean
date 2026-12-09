import Sbpf.Run.Json

/-!
# `sbpf-run`: the `CurveEnv` part of a case's environment

`CurveEnv` and `CurveState` are empty (group C needs no oracle: every primitive is
concrete), so there is nothing to read from `env.curve` and nothing to report.
-/

namespace Sbpf.Run.Curve

open Lean (Json)

def parseEnv (_ : Json) : Except String CurveEnv := pure {}

/-- Extra fields of the outcome, from the final state. -/
def output (_ : State) : List (String × Json) := []

end Sbpf.Run.Curve
