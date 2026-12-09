import Sbpf.Run.Json

/-!
# `sbpf-run`: the `InputEnv` part of a case's environment

TODO: placeholder (`InputEnv` has no fields yet). The group that adds fields to
`InputEnv`/`InputState` reads them here from the case's `env.input` object and
reports anything observable in `output`.
-/

namespace Sbpf.Run.Input

open Lean (Json)

def parseEnv (_ : Json) : Except String InputEnv := pure {}

/-- Extra fields of the outcome, from the final state. -/
def output (_ : State) : List (String × Json) := []

end Sbpf.Run.Input
