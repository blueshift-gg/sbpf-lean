import Sbpf.Run.Json

/-!
# `sbpf-run`: the `CpiEnv` part of a case's environment

TODO: placeholder (`CpiEnv` has no fields yet). The group that adds fields to
`CpiEnv`/`CpiState` reads them here from the case's `env.cpi` object and
reports anything observable in `output`.
-/

namespace Sbpf.Run.Cpi

open Lean (Json)

def parseEnv (_ : Json) : Except String CpiEnv := pure {}

/-- Extra fields of the outcome, from the final state. -/
def output (_ : State) : List (String × Json) := []

end Sbpf.Run.Cpi
