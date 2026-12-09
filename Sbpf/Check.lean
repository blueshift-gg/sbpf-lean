import Sbpf.Main

/-!
# `sbpf-check`: run one builtin of the shipped bytecode in the model

```
sbpf-check <builtin> <scenario>   -- <scenario>: inline JSON, a file path, or - (stdin)
sbpf-check --info
cu-bound <builtin> <scenario>     -- the same, plus the spec's CU bound
```

The program and the entries are `Builtins.Generated` (`xtask extract`); the root
`SbpfCheck.lean` passes them in, so that this module does not depend on the generated
files. `sbpf-check` calls the builtin directly: the run starts at `entry builtin` with
call depth 0, so the builtin's own `exit` ends it.

A scenario is a JSON object, or an array of them (one output line each):

```
{ "args": [r1, ..., rk],       -- k ≤ 5; the other registers are 0, except r10
  "cu": n?,                     -- default 1400000
  "regions": [{"vaddr": n, "len": n, "writable": b, "data": hex}]?,  -- besides the stack
  "check": [[addr, len], ...]?, -- memory to report on exit
  "trace": b? }
```

The state is the one the VM gives a program at its entry (note §8.2 item 12), with the
arguments in place of the input pointers: the stack region
`[0x200000000, +64 * 4096)` (writable, zero), `r10 = 0x200000000 + 4096`, no rodata
(the harness has none), and the scenario's regions. The output is `sbpf-run`'s
(`Sbpf/Main.lean`) plus `"builtin"` and `"entry"`.

`--info` prints `{"soSha256": str, "entries": {builtin: slot}, "textSize": n,
"textFnv1a64": n}`, so that callers can check which extraction the executable was built
from. `soSha256` is only a label: the generated file records it, and nothing here checks
it against the text. `textSize` and `textFnv1a64` (FNV-1a 64 over the bytes, from
`0xcbf29ce484222325` with prime `0x100000001b3`) are computed from the text this
executable runs, so `xtask extract --verify` compares the bytes themselves.

## `cu-bound`

`cu-bound` (root `CuBound.lean`) is this same `main` with `Target.bound` filled in from
the builtins' specs (`Spec.cuBound`). Each output line then also has `"bound"`: the
spec's `cuBound` evaluated at the call-entry state of the scenario (its registers,
memory and regions, `pc = entry`, one caller frame; see `entryState`). The run's own CU (`cu` given minus
`cu` left) counts the same instructions as the bound: the builtin's body including its
`exit`, not the caller's `call`. `scripts/cu-bounds.sh` compares the two.

It is a separate executable so that `sbpf-check` (and `make extract-verify`) does not
depend on the proofs: the specs live in the proof files, and a bytecode change that
breaks a proof must not stop the model from running the new bytes.
-/

namespace Sbpf.Check

open Lean (Json)

/-- What `sbpf-check` runs: the generated program and its entries. -/
structure Target where
  program : Program
  entry : String → Option Nat
  builtins : List String
  soSha256 : String
  /-- The spec's CU bound of a builtin (`cu-bound`); none in `sbpf-check`. -/
  bound : String → Option (State → Nat) := fun _ => none

/-- Stack size of the run (`program-test`'s Mollusk stack: 64 frames of 4096 bytes). -/
def stackLen : Nat := stackSize

/-- The compute units of a case without `cu` (`maxComputeUnitLimit`, Mollusk's). -/
def defaultCu : Nat := maxComputeUnitLimit

/-- The `sbpf-run` case of `scenario` for the builtin at `entry`. -/
def toCase (t : Target) (entry : Nat) (sc : Json) : Except String Json := do
  let args ← match sc.getObjVal? "args" with
    | .ok a => do (← a.getArr?).mapM (·.getNat?)
    | .error _ => pure #[]
  if args.size > 5 then throw "at most 5 arguments (r1-r5)"
  let regs : Array Nat := (List.range 11).toArray.map fun k =>
    if k = 10 then mmStackStart.toNat + stackFrameSize
    else if 1 ≤ k && k ≤ args.size then args[k - 1]! else 0
  let cu := ((sc.getObjVal? "cu").toOption.bind (·.getNat?.toOption)).getD defaultCu
  let regions := ((sc.getObjVal? "regions").toOption.bind (·.getArr?.toOption)).getD #[]
  let stack := Json.mkObj [("vaddr", Lean.toJson mmStackStart.toNat),
    ("len", Lean.toJson stackLen), ("writable", Lean.toJson true), ("data", Lean.toJson "")]
  let check := ((sc.getObjVal? "check").toOption.bind (·.getArr?.toOption)).getD #[]
  let trace := ((sc.getObjVal? "trace").toOption.bind (·.getBool?.toOption)).getD false
  return Json.mkObj [("text_id", Lean.toJson "harness"), ("vaddr", Lean.toJson t.program.vaddr.toNat),
    ("entry", Lean.toJson entry), ("cu", Lean.toJson cu), ("regs", Lean.toJson regs),
    ("regions", Json.arr (#[stack] ++ regions)), ("check", Json.arr check),
    ("trace", Lean.toJson trace)]

/-- The call-entry state of a case (`toCase`), at which `cu-bound` evaluates a spec's
`cuBound`: the registers, memory, regions, `pc` and CU of `Run.runCase`'s start, but
with one caller frame and `r10` one frame up (`mmStackStart + 2 · 4096`), as a `call`
from the run's start would leave them. That matches `CallEntry`'s frame and `r10`
conditions, which is how a spec sees the builtin. The run itself starts at depth 0 with
`r10 = mmStackStart + 4096`; the builtins address their stack only relative to `r10`,
so this does not change what they compute or their CU.

It is not checked to be a `CallEntry` state, nor to meet the spec's `pre`: `pre` is a
`Prop` with no decision procedure here, and the regions are the scenario's (heap and
an input region sized to the inputs, if any), not necessarily `v3Regions n` for a
valid `n`. The current bounds read only argument registers; a bound that read other
state would be evaluated at a state its theorem need not cover. -/
def entryState (j : Json) : Except String State := do
  let regVals ← (← (← j.getObjVal? "regs").getArr?).mapM (·.getNat?)
  let inits ← (← (← j.getObjVal? "regions").getArr?).mapM fun r => do
    pure ({ vaddr := ← Run.getNat r "vaddr", len := ← Run.getNat r "len",
            writable := ← (← r.getObjVal? "writable").getBool?,
            data := ← Run.ofHex (← (← r.getObjVal? "data").getStr?) } : Run.RegionInit)
  let r10 := BitVec.ofNat 64 regVals[10]!
  let regs := fun (r : Reg) => if r.val = 10 then r10 + BitVec.ofNat 64 stackFrameSize
    else BitVec.ofNat 64 regVals[r.val]!
  return { regs, pc := ← Run.getNat j "entry",
           mem := Run.initMem inits, cu := ← Run.getNat j "cu",
           frames := [{ retPc := 0, savedRegs := fun _ => 0, savedFp := r10 }],
           regions := inits.toList.map fun r =>
             ({ start := BitVec.ofNat 64 r.vaddr, len := r.len, writable := r.writable } : Region) }

/-- Run one scenario. -/
def runOne (t : Target) (name : String) (entry : Nat) (sc : Json) : Except String Json := do
  let texts : Std.HashMap String ByteArray := ({} : Std.HashMap String ByteArray).insert
    "harness" t.program.text
  let case ← toCase t entry sc
  let (_, out) ← Run.runCase texts case
  let bound ← match t.bound name with
    | some f => do pure [("bound", Lean.toJson (f (← entryState case)))]
    | none => pure []
  return out.mergeObj (Json.mkObj ([("builtin", Lean.toJson name),
    ("entry", Lean.toJson entry)] ++ bound))

/-- FNV-1a 64 of `b` (`--info`'s `textFnv1a64`). -/
def fnv1a64 (b : ByteArray) : UInt64 :=
  b.foldl (fun h x => (h ^^^ x.toUInt64) * Run.fnvPrime) 0xcbf29ce484222325

def info (t : Target) : Json :=
  Json.mkObj [("soSha256", Lean.toJson t.soSha256),
    ("entries", Json.mkObj (t.builtins.filterMap fun n => (t.entry n).map fun e =>
      (n, Lean.toJson e))),
    ("textSize", Lean.toJson t.program.text.size),
    ("textFnv1a64", Lean.toJson (fnv1a64 t.program.text).toNat)]

def usage : String :=
  "usage: sbpf-check <builtin> <scenario-json | file | ->\n       sbpf-check --info"

def main (t : Target) (args : List String) : IO UInt32 := do
  let stdout ← IO.getStdout
  match args with
  | ["--info"] =>
    stdout.putStrLn (info t).compress
    return 0
  | [name, scenario] =>
    let some entry := t.entry name
      | IO.eprintln s!"sbpf-check: unknown builtin {name} (known: {t.builtins})"; return 2
    let text ← if scenario = "-" then (← IO.getStdin).readToEnd
      else if scenario.startsWith "{" || scenario.startsWith "[" then pure scenario
      else IO.FS.readFile scenario
    let scs ← match Json.parse text with
      | .ok (.arr a) => pure a
      | .ok j => pure #[j]
      | .error e => IO.eprintln s!"sbpf-check: bad JSON: {e}"; return 2
    let mut code : UInt32 := 0
    for sc in scs do
      match runOne t name entry sc with
      | .ok out => stdout.putStrLn out.compress
      | .error e =>
        stdout.putStrLn (Json.mkObj [("error", Lean.toJson e)]).compress
        code := 1
    return code
  | _ =>
    IO.eprintln usage
    return 2

end Sbpf.Check
