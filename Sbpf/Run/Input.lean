import Sbpf.Run.Json
import Sbpf.Input
import Sbpf.Syscalls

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

A line with an `input` object is an input case (`runInput`): the model pushes the
instruction (`Sbpf.Input.push`: the instructions sysvar), serializes it
(`Sbpf.Input.serialize`), builds the entry state (`Sbpf.Input.initState`, heap
size 0), applies `edits` in order until one faults (a store as `st`/`stx` run it,
`Sbpf.storeH`, access-violation handler included; or a syscall with `r1..r4`,
`Syscall.run`), and if none did, deserializes and checks the balance
(`Sbpf.Input.finish`).

```
{ "input": {
    "accounts": [{"key": hex32, "lamports": n, "data": hex, "data_len": n?,
                  "owner": hex32, "executable": b?, "shared": b?, "host_off": n?}, ...],
    "program": n,                                 -- the program account's index
    "ix": [[index, signer, writable], ...],       -- instruction accounts
    "data": hex,                                  -- instruction data
    "top": n?,                                    -- its top-level index (default 0)
    "edits": [[addr, width, value]                -- a store, width 1, 2, 4 or 8
              | {"sys": name, "args": [r1, r2, r3, r4]}, ...]? } }  -- a syscall
```

`data_len` pads `data` with zeros to that length. Output:

```
{ "push_error": str }
| { "serialize_error": str }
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

/-- One step after serialization: a store (`st`/`stx`) or a syscall with `r1..r4`. -/
inductive Edit
  | store (addr w v : Nat)
  | sys (sc : Syscall) (args : List Nat)

/-- Run one step: a store through `storeH`, a syscall through `Syscall.run` (with a
meter that cannot run out). -/
def Edit.run (s : State) : Edit → Except Fault State
  | .store addr w v => storeH s (BitVec.ofNat 64 addr) w (BitVec.ofNat 64 v)
  | .sys sc args =>
    let s := (List.range 4).foldl (fun s k => s.setReg (k + 1) (BitVec.ofNat 64 (args.getD k 0)))
      { s with cu := 1000000 }
    sc.run s

/-- Apply the steps in order; the state and the number that succeeded, and whether
one faulted. -/
def applyEdits (s : State) : List Edit → State × Nat × Bool
  | [] => (s, 0, false)
  | e :: rest =>
    match e.run s with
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
    match e.getArr? with
    | .ok e => return Edit.store (← e[0]!.getNat?) (← e[1]!.getNat?) (← e[2]!.getNat?)
    | .error _ =>
      let name ← (← e.getObjVal? "sys").getStr?
      let some sc := Syscall.all.find? (·.name == name) | throw s!"unknown syscall {name}"
      return Edit.sys sc ((← (← e.getObjVal? "args").getArr?).toList.map fun a => a.getNat?.toOption.getD 0)
  let placements := accts.map (·.2)
  let ix : Instruction :=
    { accounts := accts.map (·.1), program := ← getNat i "program", ixAccounts,
      data := ← bytesOfHex (← (← i.getObjVal? "data").getStr?),
      placement := fun k => placements.getD k {}, topIndex := ← natD i "top" 0 }
  let ix ← match push ix with
    | .error e => return Json.mkObj [("push_error", J e.name)]
    | .ok ix => pure ix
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
