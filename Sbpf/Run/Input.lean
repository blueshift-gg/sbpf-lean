import Sbpf.Run.Json
import Sbpf.Input

/-!
# `sbpf-run`: the program input (group E)

## In a program case

`env.input` carries the accounts' metadata (`Sbpf.InputEnv`):

```
"input": { "metas": [[vm_addr, original_data_len, vm_key_addr, vm_lamports_addr,
                      vm_owner_addr, vm_data_addr], ...]? }
```

and a region may carry `"account": n` (`Region.account`, the handler payload).

## Input cases

A line with an `input` object is an input case (`runInput`): the model serializes the
instruction (`Sbpf.Input.serialize`), builds the entry state (`Sbpf.Input.initState`, heap
size 0), applies the
stores `edits` in order as `st`/`stx` would (`Sbpf.storeH`, access-violation handler
included) until one faults, and if none did, deserializes and checks the balance
(`Sbpf.Input.finish`).

```
{ "input": {
    "accounts": [{"key": hex32, "lamports": n, "data": hex, "data_len": n?,
                  "owner": hex32, "executable": b?, "shared": b?, "host_off": n?}, ...],
    "program": n,                                 -- the program account's index
    "ix": [[index, signer, writable], ...],       -- instruction accounts
    "data": hex,                                  -- instruction data
    "edits": [[addr, width, value], ...]? } }     -- width 1, 2, 4 or 8
```

`data_len` pads `data` with zeros to that length. Output:

```
{ "serialize_error": str }
| { "buffer": hex, "ix_data": n,
    "regions": [[vaddr, len, host_mutable, account | null, host_off, fnv], ...],
    "metas": [[vm_addr, original_data_len, key, lamports, owner, data], ...],
    "edits_ok": n, "fault": b,
    "regions_after": [[vaddr, len, writable], ...],
    "result": {"error": str} | {"accounts": [[lamports, owner, executable, data_len, fnv], ...]}?,
    "resize_delta": n }
```

`fnv` is FNV-1a (64-bit) of the bytes. `result` is absent when an edit faulted.
-/

namespace Sbpf.Run.Input

open Lean (Json)
open Sbpf.Input

def parseMeta (m : Json) : Except String AccountMeta := do
  let a ← m.getArr?
  if a.size != 6 then throw "metas entries have 6 numbers"
  let n := fun (k : Nat) => a[k]!.getNat?
  return { vmAddr := ← n 0, originalDataLen := ← n 1, vmKeyAddr := ← n 2,
           vmLamportsAddr := ← n 3, vmOwnerAddr := ← n 4, vmDataAddr := ← n 5 }

def parseEnv (j : Json) : Except String InputEnv := do
  return { metas := ← (← arrD j "metas").toList.mapM parseMeta }

/-- Extra fields of the outcome, from the final state. -/
def output (_ : State) : List (String × Json) := []

/-- FNV-1a, 64 bits. -/
def fnv (bs : Bytes) : Nat :=
  (bs.foldl (fun (h : UInt64) b => (h ^^^ b.toNat.toUInt64) * 0x100000001b3)
    0xcbf29ce484222325).toNat

/-- The regions' contents as arrays. -/
def regionArrays (rs : List InputRegion) : Array (Nat × ByteArray) :=
  (rs.map fun r => (r.start, ByteArray.mk (r.content.map (·.toNat.toUInt8)).toArray)).toArray

/-- Memory from the regions' contents as arrays (extensionally `regionsMem`). -/
@[noinline] def fastMem (arr : Array (Nat × ByteArray)) : Mem :=
  fun a =>
    let a := a.toNat
    match arr.find? (fun (st, d) => st ≤ a && a < st + d.size) with
    | some (st, d) => BitVec.ofNat 8 (d.get! (a - st)).toNat
    | none => 0

/-- The bytes `[addr, addr + n)` of `m`, without building a list per byte twice. -/
def fnvMem (m : Mem) (addr n : Nat) : Nat := Id.run do
  let mut h : UInt64 := 0xcbf29ce484222325
  for i in [0:n] do
    h := (h ^^^ (m (BitVec.ofNat 64 (addr + i))).toNat.toUInt64) * 0x100000001b3
  return h.toNat

def parseAccount (a : Json) : Except String (Account × Placement) := do
  let data ← bytesOfHex (← (← a.getObjVal? "data").getStr?)
  let len ← natD a "data_len" data.length
  let data := data ++ List.replicate (len - data.length) 0
  let flag := fun k => (((a.getObjVal? k).toOption.bind (·.getBool?.toOption)).getD false)
  return ({ key := ← bytesOfHex (← (← a.getObjVal? "key").getStr?),
            lamports := ← getNat a "lamports", data,
            owner := ← bytesOfHex (← (← a.getObjVal? "owner").getStr?),
            executable := flag "executable" },
          { shared := flag "shared", hostOff := ← natD a "host_off" 0 })

/-- Apply the stores in order; the state and the number that succeeded, and whether
one faulted. -/
def applyEdits (s : State) : List (Nat × Nat × Nat) → State × Nat × Bool
  | [] => (s, 0, false)
  | (addr, w, v) :: rest =>
    match storeH s (BitVec.ofNat 64 addr) w (BitVec.ofNat 64 v) with
    | .error _ => (s, 0, true)
    | .ok s' => let (t, k, f) := applyEdits s' rest; (t, k + 1, f)

def runInput (j : Json) : Except String Json := do
  let J := fun {α} [Lean.ToJson α] (x : α) => Lean.toJson x
  let i ← j.getObjVal? "input"
  let accts ← (← arrD i "accounts").toList.mapM parseAccount
  let ixAccounts ← (← arrD i "ix").toList.mapM fun e => do
    let e ← e.getArr?
    return ({ index := ← e[0]!.getNat?, signer := ← e[1]!.getBool?,
              writable := ← e[2]!.getBool? } : IxAccount)
  let edits ← (← arrD i "edits").toList.mapM fun e => do
    let e ← e.getArr?
    return ((← e[0]!.getNat?), (← e[1]!.getNat?), (← e[2]!.getNat?))
  let placements := accts.map (·.2)
  let ix : Instruction :=
    { accounts := accts.map (·.1), program := ← getNat i "program", ixAccounts,
      data := ← bytesOfHex (← (← i.getObjVal? "data").getStr?),
      placement := fun k => placements.getD k {} }
  match serialize ix with
  | .error e => return Json.mkObj [("serialize_error", J e.name)]
  | .ok ser =>
    let arrs ← pure (regionArrays ser.regions)
    -- the entry state (`initState`, which cannot fail here) with array-backed memory
    let s0 ← match initState ix 0 0 0 with
      | .ok s => pure { s with mem := fastMem arrs }
      | .error _ => throw "initState failed after serialize succeeded"
    let (s, ok, fault) := applyEdits s0 edits
    let result : List (String × Json) :=
      if fault then [] else
      match finish ix s with
      | .error e => [("result", Json.mkObj [("error", J e.name)])]
      | .ok accts => [("result", Json.mkObj [("accounts", Json.arr (accts.toArray.map fun a =>
          Json.arr #[J a.lamports, J (toHex a.owner), J a.executable, J a.data.length,
                     J (fnv a.data)]))])]
    return Json.mkObj ([
      ("buffer", J (toHex ser.buffer)), ("ix_data", J ser.ixDataAddr),
      ("regions", Json.arr (ser.regions.toArray.map fun r =>
        Json.arr #[J r.start, J r.content.length, J r.hostMutable,
                   match r.account with | some a => J a | none => Json.null,
                   J r.hostOff, J (fnv r.content)])),
      ("metas", Json.arr (ser.metas.toArray.map fun m =>
        Json.arr #[J m.vmAddr, J m.originalDataLen, J m.vmKeyAddr, J m.vmLamportsAddr,
                   J m.vmOwnerAddr, J m.vmDataAddr])),
      ("edits_ok", J ok), ("fault", J fault),
      ("regions_after", Json.arr ((s.regions.filter (·.start ≥ mmInputStart)).toArray.map fun r =>
        Json.arr #[J r.start.toNat, J r.len, J r.writable])),
      ("resize_delta", J s.sys.input.resizeDelta)] ++ result)

end Sbpf.Run.Input
