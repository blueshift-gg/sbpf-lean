import Sbpf.Run.Json

/-!
# `sbpf-run`: the `CurveEnv` part of a case's environment

```
"curve": { "oracle": [[name, hex input, hex output | null], ...]? }
```

The outcome carries `"curve_misses": [[name, hex input], ...]` (every status): the
oracle queries the run made that had no answer (`CurveState.misses`; on a fault, as the
state was at the fault). A client answers them and runs the case again.
-/

namespace Sbpf.Run.Curve

open Lean (Json)

def parseEnv (j : Json) : Except String CurveEnv := do
  let oracle ← (← arrD j "oracle").toList.mapM fun e => do
    let e ← e.getArr?
    if e.size != 3 then throw "curve oracle entries are [name, input, output]"
    let out ← match e[2]! with
      | Json.null => pure none
      | v => some <$> bytesOfHex (← v.getStr?)
    return (← e[0]!.getStr?, ← bytesOfHex (← e[1]!.getStr?), out)
  return { oracle }

/-- Extra fields of the outcome on exit (none: see `misses`). -/
def output (_ : State) : List (String × Json) := []

/-- The `curve_misses` field from the state the run ended in. -/
def misses (s : State) : String × Json :=
  ("curve_misses", Json.arr (s.sys.curve.misses.toArray.map fun (n, i) =>
    Json.arr #[Lean.toJson n, Lean.toJson (toHex i)]))

end Sbpf.Run.Curve
