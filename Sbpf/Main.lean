import Lean.Data.Json
import Std.Data.HashMap
import Sbpf.Semantics

/-!
# `sbpf-run`: the model as a process, for the differential test

Reads one JSON case per line on stdin and prints one JSON outcome per line on stdout.
`xtask difftest` (`xtask/src/difftest.rs`) is the only client; it runs the same case in
`solana-sbpf` 0.23.0 and compares.

Input (all numbers are JSON integers; `hex` strings are lowercase byte strings):

```
{ "text_id": str, "text": hex?,      -- text is cached under text_id; send it once
  "vaddr": n?,                        -- text vaddr, default 0x100000000
  "entry": n, "cu": n, "regs": [r0, ..., r10],
  "regions": [{"vaddr": n, "len": n, "writable": b, "data": hex}],  -- data is a
                                      -- prefix of the region, the rest is zero
  "check": [[addr, len], ...],        -- memory ranges to report on exit
  "trace": b? }                       -- also print the full register trace
```

Output:

```
{ "status": "exit" | "fault" | "fuel", "fault": str?, "cu": n,
  "regs": [r0, ..., r10]?, "return_data": hex?, "mem": [[addr, hex], ...]?,
  "steps": n, "trace_hash": n, "trace": [[pc, r0, ..., r10], ...]? }
```

`cu` is what the runtime would report as remaining: `State.cu` on exit, and
`Sbpf.cuAfterFault` on a fault. `regs`, `return_data` and `mem` are only printed on
exit. `mem` covers the `check` ranges plus every range the run wrote (8 bytes at each
store's address, the destination of each `sol_mem{cpy,move,set}_` and 8 bytes at a
`sol_memcmp_` result pointer), clipped to the regions and merged.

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

def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def ofHex (s : String) : Except String ByteArray := do
  let cs := s.toList.toArray
  if cs.size % 2 != 0 then throw "odd-length hex"
  let mut out := ByteArray.emptyWithCapacity (cs.size / 2)
  for k in [0:cs.size / 2] do
    match hexDigit cs[2 * k]!, hexDigit cs[2 * k + 1]! with
    | some a, some b => out := out.push (a * 16 + b).toUInt8
    | _, _ => throw "bad hex digit"
  return out

def hexChars : Array Char := "0123456789abcdef".toList.toArray

def toHex (bs : List (BitVec 8)) : String :=
  bs.foldl (fun acc b => (acc.push hexChars[b.toNat / 16]!).push hexChars[b.toNat % 16]!) ""

structure RegionInit where
  vaddr : Nat
  len : Nat
  writable : Bool
  data : ByteArray

/-- Initial memory: region data, zero elsewhere. -/
def initMem (rs : Array RegionInit) : Mem := fun a =>
  let a := a.toNat
  match rs.find? (fun r => r.vaddr ≤ a && a < r.vaddr + r.data.size) with
  | some r => BitVec.ofNat 8 (r.data.get! (a - r.vaddr)).toNat
  | none => 0

def getNat (j : Json) (k : String) : Except String Nat := do
  (← j.getObjVal? k).getNat?

def faultName : Fault → String
  | .cuExceeded => "cuExceeded"
  | .accessViolation => "accessViolation"
  | .callDepth => "callDepth"
  | .divideByZero => "divideByZero"
  | .invalidInsn => "invalidInsn"
  | .invalidCall => "invalidCall"
  | .syscall => "syscall"
  | .executionOverrun => "executionOverrun"

/-- Registers as an O(1) table (extensionally equal). -/
def flatten (s : State) : State :=
  let arr := Array.ofFn (n := 11) s.regs
  { s with regs := fun r => arr[r.val]! }

def fnvPrime : UInt64 := 0x100000001b3

def mix (h : UInt64) (w : Nat) : UInt64 := (h ^^^ w.toUInt64) * fnvPrime

/-- The memory range (start, length) step `step p s` writes when it succeeds. -/
def footprint (p : Program) (s : State) : Option (Nat × Nat) :=
  match decode p.text s.pc with
  | none => none
  | some (i, _) =>
    match opcCls i.opc with
    | .st | .stx => some ((s.reg i.dst + i.offSx).toNat, 8)
    | .jmp =>
      if i.opc = 0x85 && i.src.val = 0 then
        match syscallOfHash i.imm.toUInt32 with
        | some .memcpy | some .memmove | some .memset =>
          some ((s.reg 1).toNat, (s.reg 3).toNat)
        | some .memcmp => some ((s.reg 4).toNat, 8)
        | _ => none
      else none
    | _ => none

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
      let ws := match footprint p s with
        | some w => ws.push w
        | none => ws
      loop p wantTrace fuel (flatten s') n h ws tr
    | .exit _ | .fault _ => ⟨r, s, n, h, ws, tr⟩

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
            data := ← ofHex (← (← r.getObjVal? "data").getStr?) } : RegionInit)
  let checkJ ← (← j.getObjVal? "check").getArr?
  let checks ← checkJ.mapM fun c => do
    let c ← c.getArr?
    pure ((← c[0]!.getNat?), (← c[1]!.getNat?))
  let wantTrace := ((j.getObjVal? "trace").toOption.bind (·.getBool?.toOption)).getD false
  let p : Program := { text, vaddr := BitVec.ofNat 64 vaddr }
  let regions := inits.toList.map fun r =>
    ({ start := BitVec.ofNat 64 r.vaddr, len := r.len, writable := r.writable } : Region)
  let s0 : State :=
    { regs := fun r => BitVec.ofNat 64 regVals[r.val]!, pc := entry, mem := initMem inits,
      frames := [], cu, regions }
  let res := loop p wantTrace (cu + 2) s0 0 0xcbf29ce484222325 #[] #[]
  let J := fun {α} [Lean.ToJson α] (x : α) => Lean.toJson x
  let common : List (String × Json) :=
    [("steps", J res.steps), ("trace_hash", J res.hash.toNat)] ++
    (if wantTrace then [("trace", J (res.trace.map fun w => w.toArray))] else [])
  let out := match res.step with
    | .exit s =>
      let ranges := clipMerge s.regions (checks ++ res.writes)
      Json.mkObj ([("status", J "exit"), ("cu", J s.cu),
        ("regs", J ((List.range 11).toArray.map fun k => (s.reg (Fin.ofNat 16 k)).toNat)),
        ("return_data", J (toHex s.returnData)),
        ("mem", Json.arr (ranges.map fun (lo, hi) =>
          Json.arr #[J lo, J (toHex (readBytes s.mem (BitVec.ofNat 64 lo) (hi - lo)))]))] ++ common)
    | .fault f =>
      Json.mkObj ([("status", J "fault"), ("fault", J (faultName f)),
        ("cu", J (cuAfterFault p res.pre f))] ++ common)
    | .next s => Json.mkObj ([("status", J "fuel"), ("cu", J s.cu)] ++ common)
  return (texts, out)

partial def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let rec go (texts : Std.HashMap String ByteArray) : IO UInt32 := do
    let line ← stdin.getLine
    if line.isEmpty then return 0
    let line := line.trimAsciiEnd.toString
    if line.isEmpty then go texts else
    let res := do runCase texts (← Json.parse line)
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
