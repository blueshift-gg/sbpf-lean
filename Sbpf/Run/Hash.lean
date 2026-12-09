import Sbpf.Run.Json

/-!
# `sbpf-run`: the `HashEnv` part of a case's environment

TODO: placeholder (`HashEnv` has no fields yet). The group that adds fields to
`HashEnv`/`HashState` reads them here from the case's `env.hash` object and
reports anything observable in `output`.
-/

namespace Sbpf.Run.Hash

open Lean (Json)

def parseEnv (_ : Json) : Except String HashEnv := pure {}

/-- Extra fields of the outcome, from the final state. -/
def output (_ : State) : List (String × Json) := []

end Sbpf.Run.Hash
