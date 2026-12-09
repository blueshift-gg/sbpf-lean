import Sbpf.Syscalls

/-!
# Executable semantics of sBPF v3

`step` is `Interpreter::step` of `solana-sbpf` 0.23.0 (sbpf/interpreter.rs:185-410)
for `SBPFVersion::V3` under the Mollusk `Config` (note §1.3), on a program that passed
`Sbpf.verify`. Section numbers refer to the note.

Order of one step (§3.1):

1. **Meter.** If `cu = 0`, fault `cuExceeded`. Otherwise charge 1 CU. In the VM this
   is `if D >= P { fault }; D += 1` with `cu = P - D` (see `Sbpf/State.lean`).
2. **Fetch.** If `8 * pc ≥ text length`, fault `executionOverrun`. Decode the slot;
   opcode 0 (the second slot of an `lddw`, reachable through `call`/`callx`) faults
   `invalidInsn` (`UnsupportedInstruction`, sbpf/interpreter.rs:605).
3. **Execute** the opcode (§3.2-§3.10).
-/

namespace Sbpf

/-- `insn.imm as u64`: the immediate sign-extended to 64 bits (§2.1). -/
def Insn.immSx (i : Insn) : BitVec 64 := i.imm.toBitVec.signExtend 64

/-- `insn.off as i64 as u64`. -/
def Insn.offSx (i : Insn) : BitVec 64 := i.off.toBitVec.signExtend 64

/-- The second operand of an ALU or jump instruction: `reg[src]` for the `X` forms
(source bit 0x08 set), else the sign-extended immediate. -/
def operand (s : State) (i : Insn) : BitVec 64 :=
  if i.opc &&& 0x08 = 0 then i.immSx else s.reg i.src

/-- 64-bit ALU (§3.3) on `d` and operand `x`. `none` is division by zero (only
reachable with the register forms: the verifier rejects a zero immediate). -/
def alu64 (op : Nat) (d x : BitVec 64) : Option (BitVec 64) :=
  match op with
  | 0x0 => some (d + x)
  | 0x1 => some (d - x)
  | 0x2 => some (d * x)
  | 0x3 => if x = 0 then none else some (d / x)
  | 0x4 => some (d ||| x)
  | 0x5 => some (d &&& x)
  | 0x6 => some (d <<< (x.toNat % 64))
  | 0x7 => some (d >>> (x.toNat % 64))
  | 0x8 => some (-d)
  | 0x9 => if x = 0 then none else some (d % x)
  | 0xa => some (d ^^^ x)
  | 0xb => some x
  | 0xc => some (d.sshiftRight (x.toNat % 64))
  | _ => some d

/-- 32-bit ALU (§3.2) on the low halves of `d` and `x`. `add`, `sub` and `mul`
sign-extend their 32-bit result (`sign_extension`, sbpf/interpreter.rs:168-178);
everything else zero-extends. -/
def alu32 (op : Nat) (d x : BitVec 64) : Option (BitVec 64) :=
  let a := d.setWidth 32
  let b := x.setWidth 32
  let z := fun (v : BitVec 32) => v.setWidth 64
  match op with
  | 0x0 => some ((a + b).signExtend 64)
  | 0x1 => some ((a - b).signExtend 64)
  | 0x2 => some ((a * b).signExtend 64)
  | 0x3 => if b = 0 then none else some (z (a / b))
  | 0x4 => some (z (a ||| b))
  | 0x5 => some (z (a &&& b))
  | 0x6 => some (z (a <<< (b.toNat % 32)))
  | 0x7 => some (z (a >>> (b.toNat % 32)))
  | 0x8 => some (z (-a))
  | 0x9 => if b = 0 then none else some (z (a % b))
  | 0xa => some (z (a ^^^ b))
  | 0xb => some (z b)
  | 0xc => some (z (a.sshiftRight (b.toNat % 32)))
  | _ => some d

/-- Byte swap of the low `8 * n` bits. -/
def bswap (n : Nat) (v : BitVec 64) : BitVec 64 :=
  (List.range n).foldl (fun acc k => acc ||| (((v >>> (8 * k)) &&& 0xff) <<< (8 * (n - 1 - k)))) 0

/-- `le` (0xd4) and `be` (0xdc) with width `imm` ∈ {16, 32, 64} (§3.2; the host is
little-endian). Other widths are rejected by the verifier; they leave `d` unchanged
here. -/
def endian (be : Bool) (imm : Int) (d : BitVec 64) : BitVec 64 :=
  let w := if imm = 16 then 2 else if imm = 32 then 4 else 8
  if be then bswap w d else if w = 8 then d else d &&& BitVec.ofNat 64 (2 ^ (8 * w) - 1)

/-- Jump condition `op` (high nibble of the opcode) on `d` and `x` at width `w`
(64, or 32 for JMP32 which compares the low halves; §3.5). -/
def cond {w : Nat} (op : Nat) (d x : BitVec w) : Bool :=
  match op with
  | 0x0 => true
  | 0x1 => d == x
  | 0x2 => x.ult d
  | 0x3 => x.ule d
  | 0x4 => d &&& x != 0
  | 0x5 => d != x
  | 0x6 => x.slt d
  | 0x7 => x.sle d
  | 0xa => d.ult x
  | 0xb => d.ule x
  | 0xc => d.slt x
  | 0xd => d.sle x
  | _ => false

/-- Bytes accessed by a memory instruction: the size bits `opc & 0x18`
(`W`=4, `H`=2, `B`=1, `DW`=8; sbpf/ebpf.rs:85-109). -/
def memWidth (opc : UInt8) : Nat :=
  match (opc &&& 0x18).toNat with
  | 0x00 => 4
  | 0x08 => 2
  | 0x10 => 1
  | _ => 8

/-- `push_frame` (sbpf/interpreter.rs:138-166): save `r6..r9`, `r10` and the return
pc `pc + 1`; the 64th nested frame faults; then `r10 += 4096` (v3: fixed frames, no
gaps). -/
def pushFrame (s : State) : Except Fault State :=
  if s.frames.length + 1 = maxCallDepth then .error .callDepth
  else
    let f : Frame :=
      { retPc := s.pc + 1, savedRegs := fun k => s.regs ⟨6 + k.val, by omega⟩,
        savedFp := s.regs 10 }
    .ok ({ s with frames := f :: s.frames }.setReg 10
      (s.regs 10 + BitVec.ofNat 64 stackFrameSize))

/-- Is slot `t` inside the text (`ebpf::is_pc_in_program`, sbpf/ebpf.rs:626-628)? -/
def inProgram (p : Program) (t : Nat) : Bool := (t + 1) * 8 ≤ p.text.size

/-- Continue at `pc + 1`. -/
def State.advance (s : State) : Step := .next { s with pc := s.pc + 1 }

/-- Lift a fallible state transformer to a step that then advances the pc. -/
def stepWith (r : Except Fault State) : Step :=
  match r with
  | .ok s => s.advance
  | .error f => .fault f

/-- Execute the decoded instruction `i` (with the step's CU already charged). -/
def exec (p : Program) (s : State) (i : Insn) : Step :=
  let opc := i.opc
  let op := (opc >>> 4).toNat
  let dst := i.dst.val
  match opcCls opc with
  | .ld =>
    -- lddw (§3.10): one step, two slots
    .next { s.setReg dst i.imm64.toBitVec with pc := s.pc + 2 }
  | .ldx =>
    stepWith do
      let v ← load s (s.reg i.src + i.offSx) (memWidth opc)
      pure (s.setReg dst v)
  | .st =>
    stepWith do
      let m ← store s (s.reg i.dst + i.offSx) (memWidth opc) i.immSx
      pure { s with mem := m }
  | .stx =>
    stepWith do
      let m ← store s (s.reg i.dst + i.offSx) (memWidth opc) (s.reg i.src)
      pure { s with mem := m }
  | .alu32 =>
    if op = 0xd then s.setReg dst (endian (opc &&& 0x08 != 0) i.imm.toInt (s.reg i.dst)) |>.advance
    else match alu32 op (s.reg i.dst) (operand s i) with
      | some v => (s.setReg dst v).advance
      | none => .fault .divideByZero
  | .alu64 =>
    match alu64 op (s.reg i.dst) (operand s i) with
    | some v => (s.setReg dst v).advance
    | none => .fault .divideByZero
  | .jmp32 =>
    let target := ((s.pc : Int) + 1 + i.off.toInt).toNat
    if cond op ((s.reg i.dst).setWidth 32) ((operand s i).setWidth 32) then
      .next { s with pc := target }
    else s.advance
  | .jmp =>
    match opc.toNat with
    | 0x85 =>
      -- call imm (§3.6, sbpf/interpreter.rs:552-587): a syscall when src = 0 and the
      -- hash is registered; else an internal call when src = 1 and
      -- pc + 1 + imm is in the program; else UnsupportedInstruction.
      match (if i.src.val = 0 then syscallOfHash i.imm.toUInt32 else none) with
      | some sc => stepWith (sc.run s)
      | none =>
        let target : Int := (s.pc : Int) + 1 + i.imm.toInt
        if i.src.val = 1 && 0 ≤ target && inProgram p target.toNat then
          match pushFrame s with
          | .ok s' => .next { s' with pc := target.toNat }
          | .error f => .fault f
        else .fault .invalidInsn
    | 0x8d =>
      -- callx (§3.7, sbpf/interpreter.rs:538-550): target vaddr in reg[dst]; the
      -- frame is pushed before the target is checked.
      let addr := s.reg i.dst
      match pushFrame s with
      | .error f => .fault f
      | .ok s' =>
        let t := ((addr - p.vaddr) / 8).toNat
        if inProgram p t then .next { s' with pc := t } else .fault .invalidCall
    | 0x95 =>
      -- exit (§3.8)
      match s.frames with
      | [] => .exit s
      | f :: rest =>
        let s' : State := { s with frames := rest, pc := f.retPc }
        .next (((((s'.setReg 10 f.savedFp).setReg 6 (f.savedRegs 0)).setReg 7
          (f.savedRegs 1)).setReg 8 (f.savedRegs 2)).setReg 9 (f.savedRegs 3))
    | _ =>
      let target := ((s.pc : Int) + 1 + i.off.toInt).toNat
      if cond op (s.reg i.dst) (operand s i) then .next { s with pc := target }
      else s.advance

/-- One interpreter step (see the module doc). -/
def step (p : Program) (s : State) : Step :=
  if s.cu = 0 then .fault .cuExceeded
  else
    let s := { s with cu := s.cu - 1 }
    if p.text.size ≤ 8 * s.pc then .fault .executionOverrun
    else match decode p.text s.pc with
      | some (i, _) => exec p s i
      | none => .fault .invalidInsn

/-- Run for at most `fuel` steps. Running out of fuel returns `.next` with the state
reached. Since every step that does not fault charges 1 CU, `run p (s.cu + 1) s` never
runs out of fuel. -/
def run (p : Program) : Nat → State → Step
  | 0, s => .next s
  | n + 1, s =>
    match step p s with
    | .next s' => run p n s'
    | r => r

/-- The CU meter the runtime reports after `step p s = .fault f` (note §5.4): a
`SyscallError` keeps the meter at the syscall's failure point (`Syscall.cuAfterFail`,
from the meter after the `call`'s own CU); any other fault depletes the meter
(`deplete_cu_meter_on_vm_failure`, rt/vm.rs:364-384). -/
def cuAfterFault (p : Program) (s : State) (f : Fault) : Nat :=
  match f with
  | .syscall =>
    match decode p.text s.pc with
    | some (i, _) =>
      match syscallOfHash i.imm.toUInt32 with
      | some sc => sc.cuAfterFail { s with cu := s.cu - 1 }
      | none => 0
    | none => 0
  | _ => 0

/-- The log the runtime keeps after `step p s = .fault f`: the log at a syscall's
failure point for `SyscallError` (`Syscall.failState`), else `s`'s (no other fault
logs). -/
def logAfterFault (p : Program) (s : State) (f : Fault) : Log :=
  match f with
  | .syscall =>
    match decode p.text s.pc with
    | some (i, _) =>
      match syscallOfHash i.imm.toUInt32 with
      | some sc => ((sc.failState { s with cu := s.cu - 1 }).map (·.log)).getD s.log
      | none => s.log
    | none => s.log
  | _ => s.log

end Sbpf
