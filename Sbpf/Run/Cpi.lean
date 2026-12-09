import Sbpf.Run.Json
import Sbpf.Memory

/-!
# `sbpf-run`: the group-D environment (`Sbpf.CpiEnv`) and outcome

```
"cpi": {
  "accounts": [{"key": hex32, "lamports": n, "owner": hex32, "data": hex, "executable": b}],
  "caller": [[index, signer, writable], ...],
  "meta": [[key_addr, owner_addr, lamports_addr, data_addr, original_len], ...],
  "bindings": [[region_start, index], ...],
  "stack": [hex32, ...], "trace_called": n, "trace_capacity": n, "stack_capacity": n,
  "precompiles": [hex32, ...],
  "callees": [{"program": hex32, "height": n, "accounts": [[index, signer, writable]],
               "data": hex, "pre": [account], "ok": b, "consumed": n, "logs": [hex],
               "return_program": hex32, "return_data": hex, "post": [account]}] }
```

Output on exit: `"cpi_regions": [[start, len, writable, hex], ...]`, the final account
data regions (one per binding of the environment, by start; `null` if no region starts
there any more).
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
  let metas ← (← arrD j "meta").toList.mapM fun m => do
    let a ← m.getArr?
    let n := fun (i : Nat) => do return BitVec.ofNat 64 (← a[i]!.getNat?)
    return ({ keyAddr := ← n 0, ownerAddr := ← n 1, lamportsAddr := ← n 2, dataAddr := ← n 3,
              origLen := ← a[4]!.getNat? } : CpiMeta)
  let bindings ← (← arrD j "bindings").toList.mapM fun b => do
    let a ← b.getArr?
    return (BitVec.ofNat 64 (← a[0]!.getNat?), ← a[1]!.getNat?)
  return { accounts := ← (← arrD j "accounts").toList.mapM parseAccount,
           caller := ← (← arrD j "caller").toList.mapM parseIxAccount,
           metas, bindings,
           stack := ← parseKeys j "stack",
           traceCalled := ← natD j "trace_called" 1,
           traceCapacity := ← natD j "trace_capacity" 64,
           stackCapacity := ← natD j "stack_capacity" 9,
           precompiles := ← parseKeys j "precompiles",
           callees := ← (← arrD j "callees").toList.mapM parseCallee }

/-- Extra fields of the outcome, from the final state: the account data regions. -/
def output (s : State) : List (String × Json) :=
  if s.env.cpi.bindings.isEmpty then [] else
  let J := fun {α} [Lean.ToJson α] (x : α) => Lean.toJson x
  [("cpi_regions", Json.arr (s.env.cpi.bindings.toArray.map fun (start, _) =>
    match s.regions.find? (·.start == start) with
    | some r => Json.arr #[J start.toNat, J r.len, J r.writable,
                           J (toHex (readBytes s.mem start r.len))]
    | none => Json.null))]

end Sbpf.Run.Cpi
