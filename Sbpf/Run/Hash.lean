import Sbpf.Run.Json

/-!
# `sbpf-run`: the `HashEnv` part of a case's environment

`HashEnv` and `HashState` are empty (group B needs no oracle: its hashes and curve check
are concrete), so there is nothing to read from `env.hash` and nothing to report.
-/

namespace Sbpf.Run.Hash

open Lean (Json)

def parseEnv (_ : Json) : Except String HashEnv := pure {}

/-- Extra fields of the outcome, from the final state. -/
def output (_ : State) : List (String × Json) := []

end Sbpf.Run.Hash
