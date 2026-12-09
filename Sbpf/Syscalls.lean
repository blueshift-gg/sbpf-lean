import Sbpf.Syscalls.Basic
import Sbpf.Syscalls.Mem
import Sbpf.Syscalls.Log
import Sbpf.Syscalls.Runtime
import Sbpf.Syscalls.Sysvar
import Sbpf.Syscalls.Hash
import Sbpf.Syscalls.Pda
import Sbpf.Syscalls.Curve
import Sbpf.Syscalls.Cpi

/-!
# Syscall dispatch

`Syscall.impl` maps each registered syscall to its model in its group's file
(`Sbpf/Syscalls/<Group>.lean`). This file is the only one that names every group; a
group replaces its `SyscallImpl.unmodelled` stubs in its own file and never needs to
edit this one.

`Syscall.run` is what `Sbpf.step` executes: `s.cu` is the meter after the `call`
instruction's own CU (the syscall wrapper syncs the meter first, sbpf/program.rs:360-379;
note §5.2), and a failure becomes `Fault.syscall` (or `Fault.unmodelled`). The CU the
runtime then reports is the meter in the failure (`Sbpf.cuAfterFault`).
-/

namespace Sbpf

def Syscall.impl : Syscall → SyscallImpl
  | .memcpy => Mem.impl .memcpy
  | .memmove => Mem.impl .memmove
  | .memset => Mem.impl .memset
  | .memcmp => Mem.impl .memcmp
  | .remainingCu => Mem.impl .remainingCu
  | .setReturnData => Mem.impl .setReturnData
  | .log => Log.log
  | .log64 => Log.log64
  | .logPubkey => Log.logPubkey
  | .logComputeUnits => Log.logComputeUnits
  | .logData => Log.logData
  | .abort => Runtime.abort
  | .panic => Runtime.panic
  | .getReturnData => Runtime.getReturnData
  | .getStackHeight => Runtime.getStackHeight
  | .allocFree => Runtime.allocFree
  | .getProcessedSiblingInstruction => Runtime.getProcessedSiblingInstruction
  | .getClockSysvar => Sysvar.getClockSysvar
  | .getEpochScheduleSysvar => Sysvar.getEpochScheduleSysvar
  | .getRentSysvar => Sysvar.getRentSysvar
  | .getLastRestartSlot => Sysvar.getLastRestartSlot
  | .getEpochRewardsSysvar => Sysvar.getEpochRewardsSysvar
  | .getSysvar => Sysvar.getSysvar
  | .getEpochStake => Sysvar.getEpochStake
  | .sha256 => Hash.sha256
  | .keccak256 => Hash.keccak256
  | .blake3 => Hash.blake3
  | .sha512 => Hash.sha512
  | .createProgramAddress => Pda.createProgramAddress
  | .tryFindProgramAddress => Pda.tryFindProgramAddress
  | .secp256k1Recover => Curve.secp256k1Recover
  | .curveValidatePoint => Curve.curveValidatePoint
  | .curveGroupOp => Curve.curveGroupOp
  | .curveMultiscalarMul => Curve.curveMultiscalarMul
  | .curveDecompress => Curve.curveDecompress
  | .curvePairingMap => Curve.curvePairingMap
  | .altBn128GroupOp => Curve.altBn128GroupOp
  | .altBn128Compression => Curve.altBn128Compression
  | .bigModExp => Curve.bigModExp
  | .poseidon => Curve.poseidon
  | .invokeSignedC => Cpi.invokeSignedC
  | .invokeSignedRust => Cpi.invokeSignedRust

/-- The body of syscall `sc`. -/
def Syscall.exec (sc : Syscall) : SysM Unit := sc.impl.exec

/-- What `sc` may write from state `s` (for `sbpf-run`). -/
def Syscall.writes (sc : Syscall) (s : State) : List (Nat × Nat) := sc.impl.writes s

/-- Run syscall `sc` on `s` (see the module doc). -/
def Syscall.run (sc : Syscall) (s : State) : Except Fault State :=
  match sc.exec s with
  | .ok (_, t) => .ok t
  | .error (.fail _) => .error .syscall
  | .error .unmodelled => .error .unmodelled

/-- The state at the point where `sc` failed from `s` with `SyscallError` (`none` if it
did not). -/
def Syscall.failState (sc : Syscall) (s : State) : Option State :=
  match sc.exec s with
  | .error (.fail t) => some t
  | _ => none

/-- The meter after `sc` failed from `s` (0 if it did not fail with `SyscallError`). -/
def Syscall.cuAfterFail (sc : Syscall) (s : State) : Nat :=
  match sc.failState s with
  | some t => t.cu
  | none => 0

/-- A memory syscall's body is `Mem.exec`. -/
theorem Syscall.exec_mem {sc : Syscall} (hm : sc.isMem = true) : sc.exec = Mem.exec sc := by
  cases sc <;> first | rfl | simp [Syscall.isMem] at hm

/-- A memory syscall runs as its cost and body (`Sbpf/Syscalls/Mem.lean`). -/
theorem Syscall.run_of_body {sc : Syscall} {s t : State} (hm : sc.isMem = true)
    (hc : ¬ s.cu < sc.cost s) (hb : sc.body { s with cu := s.cu - sc.cost s } = .ok t) :
    sc.run s = .ok t := by
  have he : sc.exec s = .ok ((), t) := by
    rw [Syscall.exec_mem hm]
    show (if s.cu < sc.cost s then _ else _) = _
    simp only [hc, ↓reduceIte, hb]
  simp only [Syscall.run, he]

end Sbpf
