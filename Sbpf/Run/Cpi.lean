import Sbpf.Run.Json
import Sbpf.Memory

/-!
# `sbpf-run`: the group-D environment (`Sbpf.CpiEnv`) and outcome

```
"cpi": {
  "accounts": [{"key": hex32, "lamports": n, "owner": hex32, "data": hex, "executable": b}],
  "caller": [[index, signer, writable], ...],
  "stack": [hex32, ...], "trace_called": n, "trace_capacity": n, "stack_capacity": n,
  "precompiles": [hex32, ...],
  "callees": [{"program": hex32, "height": n, "accounts": [[index, signer, writable]],
               "data": hex, "pre": [account], "ok": b, "consumed": n, "logs": [hex],
               "return_program": hex32, "return_data": hex, "post": [account]}] }
```

The serialized metadata is group E's `env.input.metas` (`Sbpf/Run/Input.lean`), and the
input regions (headers and account data, with their payloads) are ordinary regions of
the case.

Output on exit, for a case with transaction accounts: `"cpi_regions": [[start, len,
writable, account | null, host_off, hex], ...]`, every region at or above
`MM_INPUT_START` in address order (`host_off` 0 for an empty region).
-/

namespace Sbpf.Run.Cpi

open Lean (Json)

def parseAccount (j : Json) : Except String CpiAccount := do
  return { key := ← bytesD j "key" zeroKey, lamports := ← natD j "lamports" 0,
           owner := ← bytesD j "owner" zeroKey, data := ← bytesD j "data" [],
           executable := ((field? j "executable").map (·.getBool?.toOption.getD false)).getD false }

def parseIxAccount (j : Json) : Except String CpiIxAccount := do
  let a ← j.getArr?
  return { index := ← a[0]!.getNat?, signer := ← a[1]!.getBool?, writable := ← a[2]!.getBool? }

def parseKeys (j : Json) (k : String) : Except String (List Bytes) := do
  (← arrD j k).toList.mapM fun v => do bytesOfHex (← v.getStr?)

def parseCallee (j : Json) : Except String CalleeRun := do
  return { program := ← bytesD j "program" zeroKey, height := ← natD j "height" 0,
           accounts := ← (← arrD j "accounts").toList.mapM parseIxAccount,
           data := ← bytesD j "data" [],
           pre := ← (← arrD j "pre").toList.mapM parseAccount,
           ok := ((field? j "ok").map (·.getBool?.toOption.getD false)).getD false,
           consumed := ← natD j "consumed" 0,
           logs := ← parseKeys j "logs",
           returnProgram := ← bytesD j "return_program" zeroKey,
           returnData := ← bytesD j "return_data" [],
           post := ← (← arrD j "post").toList.mapM parseAccount }

def parseEnv (j : Json) : Except String CpiEnv := do
  return { accounts := ← (← arrD j "accounts").toList.mapM parseAccount,
           caller := ← (← arrD j "caller").toList.mapM parseIxAccount,
           stack := ← parseKeys j "stack",
           traceCalled := ← natD j "trace_called" 1,
           traceCapacity := ← natD j "trace_capacity" maxInstructionTraceLength,
           stackCapacity := ← natD j "stack_capacity" maxInstructionStackDepth,
           precompiles := ← parseKeys j "precompiles",
           callees := ← (← arrD j "callees").toList.mapM parseCallee }

/-- Extra fields of the outcome, from the final state: the input regions. -/
def output (s : State) : List (String × Json) :=
  if s.env.cpi.accounts.isEmpty then [] else
  let J := fun {α} [Lean.ToJson α] (x : α) => Lean.toJson x
  let rs := (s.regions.filter (·.start ≥ mmInputStart)).toArray.qsort (·.start < ·.start)
  [("cpi_regions", Json.arr (rs.map fun r =>
    Json.arr #[J r.start.toNat, J r.len, J r.writable,
               match r.account with | some t => J t | none => Json.null,
               J (if r.len = 0 then 0 else r.hostOff % 16),
               J (toHex (readBytes s.mem r.start r.len))]))]

end Sbpf.Run.Cpi
