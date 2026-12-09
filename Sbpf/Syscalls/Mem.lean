import Sbpf.Syscalls.Basic

/-!
# The memory syscalls

The six syscalls our builtins and harness use (note §6.3-§6.8): `sol_memcpy_`,
`sol_memmove_`, `sol_memset_`, `sol_memcmp_`, `sol_remaining_compute_units` and
`sol_set_return_data`. Each charges its whole cost **first**, before any other check, so
it is stated as a cost (`Syscall.cost`) and a body run after the charge
(`Syscall.body`), the form the VC generator (`Sbpf/Vcgen.lean`) and the proofs about
the builtins use; `Mem.impl` turns the pair into a `SyscallImpl`. Both are defined on
all of `Syscall` but are meaningful only for these six (`Syscall.isMem`): the others
charge in stages and are stated in the monad directly.

## Metering

`call` costs its 1 CU like any instruction (charged by `Sbpf.step`). Then the syscall
wrapper (sbpf/program.rs:360-379) syncs the meter, and the body charges its own cost
with `consume_checked` (rt/invoke_context.rs:201-209): if fewer CUs are left than the
cost, the meter drops to 0 and the syscall fails; otherwise the cost is subtracted
(reaching exactly 0 is allowed). Every syscall charges its whole cost **first**,
before any other check. A failed syscall is `SyscallError`, which does not deplete the
meter (note §5.4), so the CUs left after a failed syscall are
`(cu before the call - 1) - cost`, saturating; see `Sbpf.cuAfterFault`.

## Memory

All translations use `MemoryMapping::map` with the rules of `Sbpf.translate`. A
zero-length slice is never translated (rt/memory.rs:63-124). The `isize::MAX` length
check (`InvalidLength`) cannot change an outcome: such a length never fits a region,
and both failures are the same `SyscallError`.

`sol_memcmp_` writes its `i32` through `translate_mut!`, which checks the **host**
alignment of the pointer (`Region.hostAligned`, see `Sbpf/Syscalls/Basic.lean`).

Every destination is first *touched* (`touch_slice_mut` / `translate_mut!`,
`map_with_access_violation_handler`): `sysTouch`, which runs the access-violation handler
when `map` fails, so a destination in an account's growth reserve grows the account
first (`Sbpf.accountGrow`, note §4.5.4). Without account regions it is `sysTranslate`.
-/

namespace Sbpf

/-! ## Costs (rt/execution_budget.rs:205-235) -/

/-- `mem_op_consume` (sys/mem_ops.rs:3-10): `max(10, n / 250)`. -/
def memOpCost (n : Nat) : Nat := max memOpBaseCost (n / cpiBytesPerUnit)

/-- Is `sc` one of the six memory syscalls of this file? -/
def Syscall.isMem : Syscall → Bool
  | .memcpy | .memmove | .memset | .memcmp | .remainingCu | .setReturnData => true
  | _ => false

/-- The CU cost a memory syscall charges first, from its argument registers (0 for the
other syscalls, which are not stated this way). -/
def Syscall.cost (sc : Syscall) (s : State) : Nat :=
  match sc with
  | .memcpy | .memmove | .memset | .memcmp => memOpCost (s.reg 3).toNat
  | .remainingCu => syscallBaseCost
  -- `len / 250 + 100` (sys/lib.rs:1922-1926; `saturating_add` cannot saturate here)
  | .setReturnData => (s.reg 2).toNat / cpiBytesPerUnit + syscallBaseCost
  | _ => 0

/-! ## Bodies -/

/-- `is_nonoverlapping(src, n, dst, n)` (sys/mem_ops.rs:13-24). -/
def nonoverlapping (src dst : BitVec 64) (n : Nat) : Bool :=
  if dst < src then (src - dst).toNat ≥ n else (dst - src).toNat ≥ n

/-- Copy `n` bytes from `src` to `dst` with `memmove` semantics: every destination
byte reads the memory as it was before the copy. -/
def copyMem (m : Mem) (dst src : BitVec 64) (n : Nat) : Mem :=
  fun a =>
    let off := a - dst
    if off.toNat < n then m (src + off) else m a

/-- `n` bytes of value `c` at `dst`. -/
def fillMem (m : Mem) (dst : BitVec 64) (n : Nat) (c : BitVec 8) : Mem :=
  fun a => if (a - dst).toNat < n then c else m a

/-- `translate` as a syscall translation: failures become `Fault.syscall`, and a
zero-length slice is never translated. -/
def sysTranslate (s : State) (store : Bool) (addr : BitVec 64) (n : Nat) : Except Fault Unit :=
  if n = 0 then .ok ()
  else match translate s.regions store addr n with
    | .ok _ => .ok ()
    | .error _ => .error .syscall

/-- `touch_slice_mut` / the touch of `translate_mut!` (sys/lib.rs:631-656) for a store
of `n` bytes at `addr` (`n = 0` is not touched): `map_with_access_violation_handler`,
i.e. `map`, and if that fails the handler, which may grow an account's data region so
that the access fits (`Sbpf.accountGrow`). Failures become `Fault.syscall`. -/
def sysTouch (s : State) (addr : BitVec 64) (n : Nat) : Except Fault State :=
  if n = 0 then .ok s
  else match translate s.regions true addr n with
    | .ok _ => .ok s
    | .error _ =>
      match accountGrow s addr n with
      | some s' => if (translate s'.regions true addr n).toBool then .ok s' else .error .syscall
      | none => .error .syscall

/-- The `memmove` helper shared by `sol_memcpy_` and `sol_memmove_`
(sys/mem_ops.rs:136-158): touch and translate `dst` for store, translate `src` for
load, then `ptr::copy`. With `n = 0` nothing is translated. -/
def memmoveBody (s : State) (dst src : BitVec 64) (n : Nat) : Except Fault State := do
  let s ← sysTouch s dst n
  sysTranslate s true dst n
  sysTranslate s false src n
  pure { s with mem := copyMem s.mem dst src n }

/-- `memcmp` (sys/mem_ops.rs:161-221): `s1[i] - s2[i]` at the first differing index,
else 0. -/
def memcmpResult (m : Mem) (s1 s2 : BitVec 64) (n : Nat) : Int :=
  let rec go : Nat → Nat → Int
    | 0, _ => 0
    | k + 1, i =>
      let a := m (s1 + BitVec.ofNat 64 i)
      let b := m (s2 + BitVec.ofNat 64 i)
      if a = b then go k (i + 1) else (a.toNat : Int) - (b.toNat : Int)
  go n 0

/-- The effect of memory syscall `sc` on `s` **after** its cost has been charged: the
new state with `r0` set, or `Fault.syscall` (for the other syscalls: `Fault.syscall`,
not their semantics). -/
def Syscall.body (sc : Syscall) (s : State) : Except Fault State :=
  let r1 := s.reg 1
  let r2 := s.reg 2
  let r3 := s.reg 3
  let r4 := s.reg 4
  match sc with
  | .memcpy =>
    -- SyscallMemcpy (sys/mem_ops.rs:26-46): overlap check in VM addresses, then memmove
    if nonoverlapping r2 r1 r3.toNat then
      (memmoveBody s r1 r2 r3.toNat).map (·.setReg 0 0)
    else .error .syscall
  | .memmove =>
    -- SyscallMemmove (sys/mem_ops.rs:48-62)
    (memmoveBody s r1 r2 r3.toNat).map (·.setReg 0 0)
  | .memset => do
    -- SyscallMemset (sys/mem_ops.rs:111-134): `translate_mut!` (touch, translate), then
    -- fill with `c as u8`
    let s ← sysTouch s r1 r3.toNat
    sysTranslate s true r1 r3.toNat
    pure ({ s with mem := fillMem s.mem r1 r3.toNat (r2.setWidth 8) }.setReg 0 0)
  | .memcmp => do
    -- SyscallMemcmp (sys/mem_ops.rs:64-109): translate both inputs, compare, then
    -- write the i32 result through `translate_mut!` (touch, then translate with the
    -- alignment check: the same map twice), which needs a writable pointer that is
    -- 4-byte aligned on the host: `Region.hostAligned` (`hostOff` is 0 for the stack,
    -- heap and input buffers).
    sysTranslate s false r1 r3.toNat
    sysTranslate s false r2 r3.toNat
    let res := memcmpResult s.mem r1 r2 r3.toNat
    let s ← sysTouch s r4 4
    match translate s.regions true r4 4 with
    | .error _ => .error .syscall
    | .ok reg =>
      if (reg.hostOff + (r4 - reg.start).toNat) % 4 = 0 then
        pure ({ s with mem := writeLE s.mem r4 4 (BitVec.ofInt 64 res) }.setReg 0 0)
      else .error .syscall
  | .remainingCu =>
    -- SyscallRemainingComputeUnits (sys/lib.rs:2522-2539): the meter after the charge
    .ok (s.setReg 0 (BitVec.ofNat 64 s.cu))
  | .setReturnData =>
    -- SyscallSetReturnData (sys/lib.rs:1912-1959)
    let len := r2.toNat
    if len > maxReturnData then .error .syscall
    -- `set_return_data(program_id, data)` also sets the program-id half
    else if len = 0 then
      .ok ({ s with returnData := [], sys := { s.sys with returnProgram := s.env.programId } }.setReg 0 0)
    else match translate s.regions false r1 len with
      | .error _ => .error .syscall
      | .ok _ =>
        .ok ({ s with returnData := readBytes s.mem r1 len,
                      sys := { s.sys with returnProgram := s.env.programId } }.setReg 0 0)
  | _ => .error .syscall

/-- A memory syscall as a `SyscallImpl`: `consume_checked(cost)`, then the body; a
failure of the body leaves the meter after the charge. -/
def Mem.exec (sc : Syscall) : SysM Unit := fun s =>
  let c := sc.cost s
  if s.cu < c then .error (.fail { s with cu := 0 })
  else match sc.body { s with cu := s.cu - c } with
    | .ok t => .ok ((), t)
    | .error _ => .error (.fail { s with cu := s.cu - c })

/-- The memory a memory syscall writes: the destination of `sol_mem{cpy,move,set}_`
and the `i32` of `sol_memcmp_`. -/
def Mem.writes (sc : Syscall) (s : State) : List (Nat × Nat) :=
  match sc with
  | .memcpy | .memmove | .memset => [((s.reg 1).toNat, (s.reg 3).toNat)]
  | .memcmp => [((s.reg 4).toNat, 4)]
  | _ => []

def Mem.impl (sc : Syscall) : SyscallImpl := { exec := Mem.exec sc, writes := Mem.writes sc }

end Sbpf
