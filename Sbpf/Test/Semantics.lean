import Sbpf.Semantics

/-!
# Tests of the executable semantics

Hand-assembled programs run with `Sbpf.run`. The differential test
(`make difftest`, `conformance/src/difftest.rs`) is the real check against `solana-sbpf`;
these pin a few behaviours of note §3-§6 in the Lean build itself, and every
expected value here was confirmed by that test.
-/

namespace Sbpf.Test

open Sbpf

-- The syscall table is the murmur3 hashes of the names (note §6.1).
#guard Syscall.all.all fun sc => syscallOfHash (syscallHash sc.name) = some sc
#guard syscallHash "sol_log_" = 0x207559bd
#guard syscallHash "abort" = 0xb6fc1a11
#guard syscallOfHash (syscallHash "sol_get_fees_sysvar") = none

def I (opc : UInt8) (dst src : Fin 16) (off : Int16) (imm : Int32) : Insn :=
  { opc, dst, src, off, imm }

def lddw (dst : Fin 16) (v : UInt64) : Insn :=
  { opc := 0x18, dst, src := 0, off := 0, imm := v.toUInt32.toInt32,
    immHi := (v >>> 32).toUInt32.toInt32 }

def exitI : Insn := I 0x95 0 0 0 0

def stackRegion : Region := { start := mmStackStart, len := 2 * 4096, writable := true }

/-- A state at pc 0 with `cu` units, the ABI registers and an 8 KiB stack plus a
16-byte read-only region at 0 (rodata). -/
def st (cu : Nat) : State :=
  { regs := initRegs mmInputStart (mmInputStart + 16), pc := 0, mem := fun _ => 0,
    frames := [], cu,
    regions := [{ start := 0, len := 16, writable := false }, stackRegion] }

def prog (is : List Insn) : Program := { text := assemble is }

inductive Res
  | ok (r0 cu : Nat)
  | err (f : Fault)
  | fuel
  deriving DecidableEq, Repr

/-- r0 and the CU left on exit, or the fault. -/
def result (is : List Insn) (cu : Nat) : Res :=
  match run (prog is) (cu + 1) (st cu) with
  | .exit s => .ok (s.regs 0).toNat s.cu
  | .fault f => .err f
  | .next _ => .fuel

-- add32 sign-extends: 0x7fffffff + 1 = 0xffffffff80000000.
#guard result [I 0xb4 0 0 0 0x7fffffff, I 0x04 0 0 0 1, exitI] 10 = .ok 0xffffffff80000000 7
-- or32 zero-extends.
#guard result [I 0xb7 0 0 0 (-1), I 0x44 0 0 0 0, exitI] 10 = .ok 0xffffffff 7
-- div64 by imm -1 divides by 2^64 - 1.
#guard result [I 0xb7 0 0 0 (-1), I 0x37 0 0 0 (-1), exitI] 10 = .ok 1 7
-- div32 by imm -1 divides by 2^32 - 1.
#guard result [I 0xb7 0 0 0 (-1), I 0x34 0 0 0 (-1), exitI] 10 = .ok 1 7
-- lddw costs one CU.
#guard result [lddw 0 0x1122334455667788, exitI] 2 = .ok 0x1122334455667788 0
-- Exactly enough CUs: the exit runs with 1 left; one fewer faults at the exit.
#guard result [I 0xb7 0 0 0 1, exitI] 2 = .ok 1 0
#guard result [I 0xb7 0 0 0 1, exitI] 1 = .err .cuExceeded
-- JMP32 compares the low halves only.
#guard result [lddw 1 0x100000005, I 0x16 1 0 1 5, I 0xb7 0 0 0 7, exitI] 10 = .ok 0 7
#guard result [lddw 1 0x100000005, I 0x15 1 0 1 5, I 0xb7 0 0 0 7, exitI] 10 = .ok 7 6
-- Division by a zero register.
#guard result [I 0xb7 1 0 0 0, I 0x3f 0 1 0 0, exitI] 10 = .err .divideByZero
-- A load straddling the end of the rodata region faults; one inside does not.
#guard result [I 0xb7 1 0 0 0, I 0x79 0 1 8 0, exitI] 10 = .ok 0 7
#guard result [I 0xb7 1 0 0 0, I 0x79 0 1 12 0, exitI] 10 = .err .accessViolation
-- Stores to read-only memory fault.
#guard result [I 0xb7 1 0 0 0, I 0x7a 1 0 0 0, exitI] 10 = .err .accessViolation
-- sol_remaining_compute_units sees its call's CU and its own 100 charged.
#guard result [I 0x85 0 0 0 (0xedef5aee : UInt32).toInt32, exitI] 1000 = .ok 899 898
-- ... and fails when its charge exceeds the meter (which then reads 0).
#guard result [I 0x85 0 0 0 (0xedef5aee : UInt32).toInt32, exitI] 100 = .err .syscall
#guard cuAfterFault (prog [I 0x85 0 0 0 (0xedef5aee : UInt32).toInt32]) (st 100) .syscall = 0
-- Overlapping sol_memcpy_ fails; sol_memmove_ does not.
#guard result [I 0xbf 1 10 0 0, I 0x07 1 0 0 (-16), I 0xbf 2 1 0 0, I 0x07 2 0 0 4,
    I 0xb7 3 0 0 8, I 0x85 0 0 0 (0x717cc4a3 : UInt32).toInt32, exitI] 1000 = .err .syscall
#guard result [I 0xbf 1 10 0 0, I 0x07 1 0 0 (-16), I 0xbf 2 1 0 0, I 0x07 2 0 0 4,
    I 0xb7 3 0 0 8, I 0x85 0 0 0 (0x434371f8 : UInt32).toInt32, exitI] 1000 = .ok 0 983
-- callx through dst: r9 = text vaddr + 8 * 4 (the `mov r0, 9; exit` function).
#guard result [lddw 9 0x100000020, I 0x8d 9 0 0 0, exitI, I 0xb7 0 0 0 9, exitI] 10 = .ok 9 5
-- An unknown hash and a call with src outside {0, 1} are UnsupportedInstruction.
#guard result [I 0x85 0 0 0 0x1234, exitI] 10 = .err .invalidInsn
#guard result [I 0x85 0 2 0 0, exitI] 10 = .err .invalidInsn
-- Infinite recursion stops at the 64th frame.
#guard result [I 0x85 0 1 0 (-1)] 1000 = .err .callDepth
-- Falling off the end.
#guard result [I 0xb7 0 0 0 1] 10 = .err .executionOverrun

end Sbpf.Test
