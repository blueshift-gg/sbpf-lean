import Lean.Data.Json
import Std.Data.HashMap
import Sbpf.Semantics
import Sbpf.Run.Json
import Sbpf.Run.Runtime
import Sbpf.Run.Hash
import Sbpf.Run.Curve
import Sbpf.Run.Cpi
import Sbpf.Run.Input
import Sbpf.Run.Elf

/-!
# `sbpf-run`: the model as a process, for the differential test

Reads one JSON case per line on stdin and prints one JSON outcome per line on stdout.
`sbpf-difftest` (`conformance/src/difftest.rs`) is the client; it runs the same case in
`solana-sbpf` 0.23.0 and compares. A line `{"elf": hex}` instead loads an ELF
(`Sbpf/Run/Elf.lean`, compared by `conformance/src/elf_load.rs`), and a line
`{"constants": true}` prints `{"constants": {name: n, ...}}`, the VM and runtime
constants of `Sbpf/Constants.lean` (`Sbpf.Constants.table`), which
`conformance/src/constants.rs` compares with the real crates'.

Input (all numbers are JSON integers; `hex` strings are lowercase byte strings):

```
{ "text_id": str, "text": hex?,      -- text is cached under text_id; send it once
  "vaddr": n?,                        -- text vaddr, default 0x100000000
  "entry": n, "cu": n, "regs": [r0, ..., r10],
  "regions": [{"vaddr": n, "len": n, "writable": b, "data": hex,  -- data is a
               "host_off": n?,        -- prefix of the region, the rest is zero;
               "account": n?}],       -- host_off: `Region.hostOff`, default 0;
                                      -- account: `Region.account` (handler payload)
  "check": [[addr, len], ...],        -- memory ranges to report on exit
  "trace": b?,                        -- also print the full register trace
  "env": {                            -- `Sbpf.Env`, every field optional
    "program_id": hex32?, "stack_height": n?, "log_limit": n | null?, "heap_size": n?,
    "runtime": {...}?,                -- Sbpf/Run/Runtime.lean
    "hash": {...}?, "curve": {...}?, "cpi": {...}?, "input": {...}? } }  -- Sbpf/Run/<Group>.lean
```

A line with an `input` object instead is an input case (serialization, stores,
deserialization; `Sbpf/Run/Input.lean`).

Output:

```
{ "status": "exit" | "fault" | "fuel", "fault": str?, "cu": n,
  "regs": [r0, ..., r10]?, "return_data": hex?, "return_program": hex?,
  "mem": [[addr, hex], ...]?, "log": [hex, ...],
  "steps": n, "trace_hash": n, "trace": [[pc, r0, ..., r10], ...]?, ... }
```

`cu` is what the runtime would report as remaining: `State.cu` on exit, and
`Sbpf.cuAfterFault` on a fault. `log` is the log collector's messages (UTF-8 bytes, in
hex), on a fault as `Sbpf.logAfterFault` leaves them. `regs`, `return_data`,
`return_program` and `mem` are only printed on exit. `mem` covers the `check` ranges
plus every range the run wrote (8 bytes at each store's address, and each syscall's
`Syscall.writes`), clipped to the regions and merged. The groups' `output` functions
(`Sbpf/Run/<Group>.lean`) may add fields; `curve_misses` (`Sbpf/Run/Curve.lean`) is
printed with every status.

The trace mirrors the VM's `enable_register_tracing` (sbpf/interpreter.rs:197-199):
one entry `[r0..r10, pc]` per step that got past the meter and fetch checks, i.e. per
step whose result is not `cuExceeded` or `executionOverrun`. `trace_hash` folds every
entry's 12 words `w` into `h := (h ^^^ w) * 0x100000001b3` from `0xcbf29ce484222325`.

The run is `Sbpf.step` iterated, which is `Sbpf.run` unrolled so that the loop can
hash the trace. Between steps the loop replaces `regs` by a table of its 11 values (an
extensionally equal function), so that register reads stay O(1) on long runs.
-/

namespace Sbpf.Run

open Lean (Json)

structure RegionInit where
  vaddr : Nat
  len : Nat
  writable : Bool
  data : ByteArray
  hostOff : Nat := 0
  account : Option Nat := none

/-- Initial memory: region data, zero elsewhere. -/
def initMem (rs : Array RegionInit) : Mem := fun a =>
  let a := a.toNat
  match rs.find? (fun r => r.vaddr ≤ a && a < r.vaddr + r.data.size) with
  | some r => BitVec.ofNat 8 (r.data.get! (a - r.vaddr)).toNat
  | none => 0

def faultName : Fault → String
  | .cuExceeded => "cuExceeded"
  | .accessViolation => "accessViolation"
  | .callDepth => "callDepth"
  | .divideByZero => "divideByZero"
  | .invalidInsn => "invalidInsn"
  | .invalidCall => "invalidCall"
  | .syscall => "syscall"
  | .executionOverrun => "executionOverrun"
  | .unmodelled => "unmodelled"

/-- Registers as an O(1) table (extensionally equal). -/
def flatten (s : State) : State :=
  let arr := Array.ofFn (n := 11) s.regs
  { s with regs := fun r => arr[r.val]! }

def fnvPrime : UInt64 := 0x100000001b3

def mix (h : UInt64) (w : Nat) : UInt64 := (h ^^^ w.toUInt64) * fnvPrime

/-- The memory ranges (start, length) step `step p s` may write when it succeeds. -/
def footprint (p : Program) (s : State) : List (Nat × Nat) :=
  match decode p.text s.pc with
  | none => []
  | some (i, _) =>
    match opcCls i.opc with
    | .st | .stx => [((s.reg i.dst + i.offSx).toNat, 8)]
    | .jmp =>
      if i.opc = 0x85 && i.src.val = 0 then
        match syscallOfHash i.imm.toUInt32 with
        | some sc => sc.writes { s with cu := s.cu - 1 }
        | none => []
      else []
    | _ => []

/-- Clip ranges to the regions, sort and merge. -/
def clipMerge (rs : List Region) (ranges : Array (Nat × Nat)) : Array (Nat × Nat) :=
  let clipped := ranges.foldl (fun acc (a, n) =>
    rs.foldl (fun acc r =>
      let lo := max a r.start.toNat
      let hi := min (a + n) (r.start.toNat + r.len)
      if lo < hi then acc.push (lo, hi) else acc) acc) #[]
  let sorted := clipped.qsort (fun x y => x.1 < y.1)
  sorted.foldl (fun (acc : Array (Nat × Nat)) (lo, hi) =>
    match acc.back? with
    | some (lo', hi') => if lo ≤ hi' then acc.pop.push (lo', max hi hi') else acc.push (lo, hi)
    | none => acc.push (lo, hi)) #[]

structure Result where
  step : Step
  pre : State
  steps : Nat
  hash : UInt64
  writes : Array (Nat × Nat)
  trace : Array (List Nat)

/-- Iterate `step` until exit, fault or `fuel` steps. -/
def loop (p : Program) (wantTrace : Bool) : Nat → State → Nat → UInt64 → Array (Nat × Nat) →
    Array (List Nat) → Result
  | 0, s, n, h, ws, tr => ⟨.next s, s, n, h, ws, tr⟩
  | fuel + 1, s, n, h, ws, tr =>
    let r := step p s
    let traced := match r with
      | .fault .cuExceeded | .fault .executionOverrun => false
      | _ => true
    let words := (List.range 11).map (fun k => (s.reg (Fin.ofNat 16 k)).toNat) ++ [s.pc]
    let (n, h, tr) :=
      if traced then (n + 1, words.foldl mix h, if wantTrace then tr.push words else tr)
      else (n, h, tr)
    match r with
    | .next s' =>
      let ws := ws ++ (footprint p s).toArray
      loop p wantTrace fuel (flatten s') n h ws tr
    | .exit _ | .fault _ => ⟨r, s, n, h, ws, tr⟩

/-- The case's `env` object (see the module doc). -/
def parseEnv (j : Json) : Except String Env := do
  let sub := fun (k : String) => (field? j k).getD (Json.mkObj [])
  let logLimit ← match j.getObjVal? "log_limit" with
    | .ok Json.null => pure none
    | .ok v => some <$> v.getNat?
    | .error _ => pure (some logMessagesBytesLimit)
  return { programId := ← bytesD j "program_id" zeroKey,
           stackHeight := ← natD j "stack_height" 1, logLimit,
           heapSize := ← natD j "heap_size" defaultHeapSize,
           runtime := ← Runtime.parseEnv (sub "runtime"),
           hash := ← Hash.parseEnv (sub "hash"), curve := ← Curve.parseEnv (sub "curve"),
           cpi := ← Cpi.parseEnv (sub "cpi"), input := ← Input.parseEnv (sub "input") }

/-- The state a fault left: for `SyscallError`, the syscall's state at the failure
(as `logAfterFault`), else the state before the step. -/
def faultState (p : Program) (s : State) (f : Fault) : State :=
  match f with
  | .syscall =>
    match decode p.text s.pc with
    | some (i, _) =>
      match syscallOfHash i.imm.toUInt32 with
      | some sc => (sc.failState { s with cu := s.cu - 1 }).getD s
      | none => s
    | none => s
  | _ => s

/-- The groups' extra outcome fields on exit. -/
def groupOutput (s : State) : List (String × Lean.Json) :=
  Hash.output s ++ Curve.output s ++ Cpi.output s ++ Input.output s

def runCase (texts : Std.HashMap String ByteArray) (j : Json) :
    Except String (Std.HashMap String ByteArray × Json) := do
  let textId ← (← j.getObjVal? "text_id").getStr?
  let texts ← match j.getObjVal? "text" with
    | .ok t => do pure (texts.insert textId (← ofHex (← t.getStr?)))
    | .error _ => pure texts
  let some text := texts.get? textId | throw s!"unknown text_id {textId}"
  let vaddr := (getNat j "vaddr").toOption.getD mmBytecodeStart.toNat
  let entry ← getNat j "entry"
  let cu ← getNat j "cu"
  let regsJ ← (← j.getObjVal? "regs").getArr?
  if regsJ.size != 11 then throw "regs must have 11 entries"
  let regVals ← regsJ.mapM (·.getNat?)
  let regionsJ ← (← j.getObjVal? "regions").getArr?
  let inits ← regionsJ.mapM fun r => do
    pure ({ vaddr := ← getNat r "vaddr", len := ← getNat r "len",
            writable := ← (← r.getObjVal? "writable").getBool?,
            data := ← ofHex (← (← r.getObjVal? "data").getStr?),
            hostOff := ← natD r "host_off" 0,
            account := ← (field? r "account").mapM (·.getNat?) } : RegionInit)
  let checkJ ← (← j.getObjVal? "check").getArr?
  let checks ← checkJ.mapM fun c => do
    let c ← c.getArr?
    pure ((← c[0]!.getNat?), (← c[1]!.getNat?))
  let wantTrace := ((j.getObjVal? "trace").toOption.bind (·.getBool?.toOption)).getD false
  let p : Program := { text, vaddr := BitVec.ofNat 64 vaddr }
  let regions := inits.toList.map fun r =>
    ({ start := BitVec.ofNat 64 r.vaddr, len := r.len, writable := r.writable,
       hostOff := r.hostOff, account := r.account } : Region)
  let env ← parseEnv ((field? j "env").getD (Json.mkObj []))
  let s0 : State :=
    { regs := fun r => BitVec.ofNat 64 regVals[r.val]!, pc := entry, mem := initMem inits,
      frames := [], cu, regions, env }
  let res := loop p wantTrace (cu + 2) s0 0 0xcbf29ce484222325 #[] #[]
  let J := fun {α} [Lean.ToJson α] (x : α) => Lean.toJson x
  let common : List (String × Json) :=
    [("steps", J res.steps), ("trace_hash", J res.hash.toNat)] ++
    (if wantTrace then [("trace", J (res.trace.map fun w => w.toArray))] else [])
  let logJ := fun (l : Log) => ("log", Json.arr (l.msgs.toArray.map fun m => J (toHex m)))
  let out := match res.step with
    | .exit s =>
      let ranges := clipMerge s.regions (checks ++ res.writes)
      Json.mkObj ([("status", J "exit"), ("cu", J s.cu),
        ("regs", J ((List.range 11).toArray.map fun k => (s.reg (Fin.ofNat 16 k)).toNat)),
        ("return_data", J (toHex s.returnData)),
        ("return_program", J (toHex s.sys.returnProgram)),
        ("mem", Json.arr (ranges.map fun (lo, hi) =>
          Json.arr #[J lo, J (toHex (readBytes s.mem (BitVec.ofNat 64 lo) (hi - lo)))])),
        logJ s.log, Curve.misses s] ++ groupOutput s ++ common)
    | .fault f =>
      Json.mkObj ([("status", J "fault"), ("fault", J (faultName f)),
        ("cu", J (cuAfterFault p res.pre f)), logJ (logAfterFault p res.pre f),
        Curve.misses (faultState p res.pre f)] ++ common)
    | .next s =>
      Json.mkObj ([("status", J "fuel"), ("cu", J s.cu), logJ s.log, Curve.misses s] ++ common)
  return (texts, out)

partial def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let rec go (texts : Std.HashMap String ByteArray) : IO UInt32 := do
    let line ← stdin.getLine
    if line.isEmpty then return 0
    let line := line.trimAsciiEnd.toString
    if line.isEmpty then go texts else
    let res := do
      let j ← Json.parse line
      -- `{"elf": hex}`: the loader mode (`Sbpf/Run/Elf.lean`)
      if (j.getObjVal? "elf").toBool then return (texts, ← Elf.runCase j)
      -- `{"constants": true}`: the constants of `Sbpf/Constants.lean`
      if (j.getObjVal? "constants").toBool then
        return (texts, Json.mkObj [("constants",
          Json.mkObj (Constants.table.map fun (k, (v : Nat)) => (k, Lean.toJson v)))])
      if (j.getObjVal? "input").toBool then return (texts, ← Input.runInput j)
      runCase texts j
    match res with
    | .ok (texts, out) =>
      stdout.putStrLn out.compress
      stdout.flush
      go texts
    | .error e =>
      stdout.putStrLn (Json.mkObj [("error", Lean.toJson e)]).compress
      stdout.flush
      go texts
  go {}

end Sbpf.Run
