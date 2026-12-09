import Sbpf.Decode
import Sbpf.Env

/-!
# sBPF v3 machine state

The state of the model of `solana-sbpf` 0.23.0 running an sBPF v3 program under the
Mollusk 0.16.0 configuration. The normative reference is
`docs/sbpf-v3-semantics.md` (the "note"); this file
covers §3.8 (frames), §4 (memory map) and §5 (metering).

## Design

* `regs` are `r0..r10`. The interpreter's pc (`reg[11]`) is `pc`, a slot index.
* `mem` is a total byte map over the whole 64-bit address space. Only the bytes inside
  `regions` are ever read or written (every access goes through `Sbpf.translate` in
  `Sbpf/Memory.lean` first); bytes outside the regions are irrelevant.
* `regions` is the VM's region table (`MemoryMapping`, note §4.1): start, length and
  writability. It only changes when a store grows an account's data region
  (`Sbpf.accountGrow`). It lives in the state, not in `Program`,
  because the input region depends on the instruction data.
* `frames` is the call stack of `push_frame` (note §3.8), innermost first. Its length
  is the VM's `call_depth`.
* `cu` is the number of compute units left. The VM keeps two counters
  (`previous_instruction_meter` P and `due_insn_count` D, note §5.2); `cu` is always
  `P - D`, which is all that the observable behaviour depends on: an instruction runs
  iff `P - D ≥ 1` before it, a syscall's wrapper first consumes D so that the meter
  equals `P - D`, and the final `consume(D)` leaves the meter at `P - D`. See
  `Sbpf.step` for the argument at each point.
* `returnData` is the transaction's return data, as set by `sol_set_return_data`
  (note §6.8); its program-id half is `sys.returnProgram`.
* `env` is the runtime environment (program id, sysvars, …; `Sbpf/Env.lean`). It never
  changes during a run.
* `log` is what the transaction's log collector holds, `sys` the rest of the syscalls'
  mutable state (`Sbpf/Env.lean`).
-/

namespace Sbpf

/-- Registers `r0..r10`. -/
abbrev Reg := Fin 11

/-- Byte-addressed memory. -/
abbrev Mem := BitVec 64 → BitVec 8

/-! ## Memory map constants (sbpf/ebpf.rs:38-51) -/

def mmRodataStart : BitVec 64 := 0
def mmBytecodeStart : BitVec 64 := 0x100000000
def mmStackStart : BitVec 64 := 0x200000000
def mmHeapStart : BitVec 64 := 0x300000000
def mmInputStart : BitVec 64 := 0x400000000

/-- `Config::stack_frame_size` (note §1.3). -/
def stackFrameSize : Nat := 4096

/-- `Config::max_call_depth` (note §1.3). -/
def maxCallDepth : Nat := 64

/-- The alignment of the host buffers behind the regions (`ebpf::HOST_ALIGN`,
`AlignedMemory<16>`): every alignment a syscall checks divides it. -/
def hostAlign : Nat := 16

/-- One entry of the VM's region table: `[start, start + len)`, writable or not.
Regions of one state must not overlap and must have distinct starts (the VM's
`MemoryMapping::initialize` rejects overlaps, sbpf/memory_region.rs:524-535).

`hostOff` is the host address of the region's first byte modulo `hostAlign`. Syscalls
that translate a typed pointer check its host alignment (`check_aligned`, rt/memory.rs:
29-43), so this is observable. It is 0 for the stack, the heap and the serialized input
(each its own `AlignedMemory<16>` buffer: rt/mem_pool.rs, rt/serialization.rs) and for
rodata when its file offset is a multiple of 16 (the ELF bytes are an
`AlignedMemory<16>` and v3 rodata is borrowed from them, sbpf/elf.rs:579).

`account` is the region's `access_violation_handler_payload`: `some i` for the directly
mapped data of the transaction account `i` that the program may change (note §4.5). A
store that does not fit such a region runs the access-violation handler, which may grow
it (`Sbpf.accountGrow`, `Sbpf/Memory.lean`); that is the only way a region changes during
a run (outside CPI). -/
structure Region where
  start : BitVec 64
  len : Nat
  writable : Bool
  hostOff : Nat := 0
  account : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- A `CallFrame` (sbpf/vm.rs:241-249): the return pc, the caller's `r6..r9` and its
`r10`. -/
structure Frame where
  retPc : Nat
  savedRegs : Fin 4 → BitVec 64
  savedFp : BitVec 64

structure State where
  regs : Reg → BitVec 64
  pc : Nat
  mem : Mem
  frames : List Frame
  /-- Compute units left (`P - D`, see the module doc). -/
  cu : Nat
  /-- The region table (constant except for account growth, `Sbpf.accountGrow`, and the
  caller's account data regions a CPI replaces, `Sbpf/Syscalls/Cpi.lean`). -/
  regions : List Region := []
  /-- The transaction's return data. -/
  returnData : List (BitVec 8) := []
  /-- The runtime environment (constant). -/
  env : Env := {}
  /-- The log collector. -/
  log : Log := {}
  /-- The rest of the syscalls' mutable state. -/
  sys : SysState := {}

/-- Why a run stopped with an error. One constructor per `EbpfError` variant that a
verified v3 program can raise in the interpreter:

| Fault | `EbpfError` | When |
|---|---|---|
| `cuExceeded` | `ExceededMaxInstructions` | no CU left before an instruction |
| `accessViolation` | `AccessViolation` / `StackAccessViolation` | a load or store outside one region, or a store to a read-only one |
| `callDepth` | `CallDepthExceeded` | the 64th nested `call`/`callx` |
| `divideByZero` | `DivideByZero` | `div`/`mod` by a zero register |
| `invalidInsn` | `UnsupportedInstruction` | executing slot 2 of an `lddw` (opcode 0), or a `call imm` that is neither a known syscall (`src = 0`) nor an in-range internal call (`src = 1`) |
| `invalidCall` | `CallOutsideTextSegment` | a `callx` target outside the text |
| `syscall` | `SyscallError` | any syscall failure (bad memory, overlap, budget, return data too large, `abort`, `sol_panic_`, …) |
| `executionOverrun` | `ExecutionOverrun` | the pc ran off the end of the text |
| `unmodelled` | none | a registered syscall the model does not cover yet (`Sbpf.unmodelled`) |

`unmodelled` is not a VM outcome: the VM would run the syscall. A proof about a run that
exits never meets it, and the differential test reports it as a mismatch. The two kinds the VM shares between causes (`invalidInsn`) are kept shared, so that
faults compare one-to-one with the VM's. -/
inductive Fault
  | cuExceeded
  | accessViolation
  | callDepth
  | divideByZero
  | invalidInsn
  | invalidCall
  | syscall
  | executionOverrun
  | unmodelled
  deriving DecidableEq, Repr, Inhabited

/-- Result of one step. `exit` is `exit` at call depth 0; its state is the state
after the `exit` instruction (its CU charged). -/
inductive Step
  | next (s : State)
  | exit (s : State)
  | fault (f : Fault)

/-- A program: the text segment (as loaded from the ELF's `PF_X` program header,
note §7.1) and its virtual address. -/
structure Program where
  text : ByteArray
  vaddr : BitVec 64 := mmBytecodeStart

/-! ## Register access -/

/-- Read register `x` (a raw 4-bit field). Verified programs only name `r0..r10`
(sbpf/verifier.rs:166-184); anything else reads as 0. -/
def State.reg (s : State) (x : Fin 16) : BitVec 64 :=
  if h : x.val < 11 then s.regs ⟨x.val, h⟩ else 0

/-- Write register `r` (an index `0..10`; any other value is ignored). -/
def State.setReg (s : State) (r : Nat) (v : BitVec 64) : State :=
  { s with regs := fun r' => if r'.val = r then v else s.regs r' }

/-- The ABI's initial register file: everything 0 except `r1`, `r2` and `r10`
(note §8.2 item 12; sbpf/vm.rs:381-387). -/
def initRegs (r1 r2 : BitVec 64) : Reg → BitVec 64 := fun r =>
  match r.val with
  | 1 => r1
  | 2 => r2
  | 10 => mmStackStart + BitVec.ofNat 64 stackFrameSize
  | _ => 0

end Sbpf
