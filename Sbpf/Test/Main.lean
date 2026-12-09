import Sbpf.Main
import Sbpf.Test.Semantics

/-!
# `sbpf-run`'s loop agrees with `Sbpf.run`

`Sbpf.Run.loop` (the difftest's driver) iterates `step` and flattens the register
file between steps. These checks run both on the programs of `Sbpf/Test/Semantics.lean`
and compare the outcome: status, fault, every register, pc, CU, frame depth and return
data.
-/

namespace Sbpf.Test

open Sbpf

def summary : Step → String
  | .exit s => s!"exit {(List.range 11).map fun k => (s.reg (Fin.ofNat 16 k)).toNat} pc={s.pc} cu={s.cu} depth={s.frames.length} rd={s.returnData.map (·.toNat)}"
  | .next s => s!"next {(List.range 11).map fun k => (s.reg (Fin.ofNat 16 k)).toNat} pc={s.pc} cu={s.cu} depth={s.frames.length}"
  | .fault f => s!"fault {repr f}"

def agrees (is : List Insn) (cu : Nat) : Bool :=
  let p := prog is
  let viaRun := run p (cu + 1) (st cu)
  let viaLoop := (Run.loop p false (cu + 2) (st cu) 0 0 #[] #[]).step
  summary viaRun == summary viaLoop

def mov (d : Fin 16) (v : Int32) : Insn := I 0xb7 d 0 0 v
def sys (h : UInt32) : Insn := I 0x85 0 0 0 h.toInt32

#guard agrees [I 0xb4 0 0 0 0x7fffffff, I 0x04 0 0 0 1, exitI] 10
#guard agrees [I 0xb7 0 0 0 1, exitI] 1
#guard agrees [lddw 1 0x100000005, I 0x16 1 0 1 5, I 0xb7 0 0 0 7, exitI] 10
#guard agrees [sys 0xedef5aee, exitI] 1000
#guard agrees [sys 0xedef5aee, exitI] 100
#guard agrees [I 0xbf 1 10 0 0, I 0x07 1 0 0 (-16), I 0xbf 2 1 0 0, I 0x07 2 0 0 4,
    mov 3 8, sys 0x434371f8, exitI] 1000
#guard agrees [lddw 9 0x100000020, I 0x8d 9 0 0 0, exitI, mov 0 9, exitI] 10
#guard agrees [I 0x85 0 1 0 (-1)] 1000
-- recursion 5 deep that returns through every frame, and return data
#guard agrees [mov 1 5, I 0x15 1 0 3 0, I 0x07 1 0 0 (-1), I 0x85 0 1 0 (-3), exitI] 100
#guard agrees [I 0xbf 1 10 0 0, I 0x07 1 0 0 (-8), mov 2 8, sys 0xa226d3eb, exitI] 1000
-- an endless loop runs out of CU
#guard agrees [I 0x05 0 0 (-1) 0] 50

end Sbpf.Test
