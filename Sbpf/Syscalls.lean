import Sbpf.Memory

/-!
# Syscalls

The six syscalls our builtins and harness use (note §6), as state transformers with
their compute-unit costs. Sources: `solana-syscalls` 4.3.0 (`sys/`) and
`solana-program-runtime` 4.3.0 (`rt/`).

A syscall is reached through `call imm` with `src = 0` and `imm` = the murmur3-32 hash
of its name (note §6.1). `syscallOfHash` is the registry restricted to these six; the
real loader registers about fifty more (sys/lib.rs:362-560), which the model treats as
unknown (`Fault.invalidInsn`). That direction is conservative for proofs about runs
that succeed (exit without a fault): the model faults where the VM would run the
syscall, so no such proof can depend on it. It is **not** sound for claims that a
program faults: a model fault at an unmodelled hash may be a successful syscall in
the VM.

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
-/

namespace Sbpf

/-! ## murmur3-32 (`ebpf::hash_symbol_name`, sbpf/ebpf.rs:697-701) -/

private def rotl32 (x : UInt32) (r : UInt32) : UInt32 := (x <<< r) ||| (x >>> (32 - r))

private def mixK (k : UInt32) : UInt32 := rotl32 (k * 0xcc9e2d51) 15 * 0x1b873593

/-- murmur3_32 with seed 0, as `hash32::Murmur3Hasher` computes it over the bytes of a
symbol name. -/
def murmur3 (bs : List UInt8) : UInt32 :=
  let word := fun (c : List UInt8) =>
    c.foldr (fun b (acc : UInt32) => (acc <<< 8) ||| b.toUInt32) 0
  let rec body (h : UInt32) : List UInt8 → UInt32 × List UInt8
    | a :: b :: c :: d :: rest =>
      body (rotl32 (h ^^^ mixK (word [a, b, c, d])) 13 * 5 + 0xe6546b64) rest
    | tail => (h, tail)
  let (h, tail) := body 0 bs
  let h := if tail.isEmpty then h else h ^^^ mixK (word tail)
  let h := h ^^^ bs.length.toUInt32
  let h := (h ^^^ (h >>> 16)) * 0x85ebca6b
  let h := (h ^^^ (h >>> 13)) * 0xc2b2ae35
  h ^^^ (h >>> 16)

/-- The hash of a syscall name. -/
def syscallHash (name : String) : UInt32 := murmur3 name.toUTF8.toList

/-! ## The modelled syscalls -/

inductive Syscall
  | memcpy | memmove | memset | memcmp | remainingCu | setReturnData
  deriving DecidableEq, Repr, Inhabited

def Syscall.name : Syscall → String
  | .memcpy => "sol_memcpy_"
  | .memmove => "sol_memmove_"
  | .memset => "sol_memset_"
  | .memcmp => "sol_memcmp_"
  | .remainingCu => "sol_remaining_compute_units"
  | .setReturnData => "sol_set_return_data"

def Syscall.all : List Syscall :=
  [.memcpy, .memmove, .memset, .memcmp, .remainingCu, .setReturnData]

/-- The registry restricted to the modelled syscalls: `imm as u32` ↦ syscall. The
literals are the murmur3 hashes of the names (checked below and in
`Sbpf/Test/Semantics.lean`). -/
def syscallOfHash (h : UInt32) : Option Syscall :=
  if h = 0x717cc4a3 then some .memcpy
  else if h = 0x434371f8 then some .memmove
  else if h = 0x3770fb22 then some .memset
  else if h = 0x5fdcde31 then some .memcmp
  else if h = 0xedef5aee then some .remainingCu
  else if h = 0xa226d3eb then some .setReturnData
  else none

/-! ## Costs (rt/execution_budget.rs:205-235) -/

def syscallBaseCost : Nat := 100
def memOpBaseCost : Nat := 10
def cpiBytesPerUnit : Nat := 250
/-- `MAX_RETURN_DATA` (cpi/lib.rs:330). -/
def maxReturnData : Nat := 1024

/-- `mem_op_consume` (sys/mem_ops.rs:3-10): `max(10, n / 250)`. -/
def memOpCost (n : Nat) : Nat := max memOpBaseCost (n / cpiBytesPerUnit)

/-- The CU cost a syscall charges, from its argument registers. -/
def Syscall.cost (sc : Syscall) (s : State) : Nat :=
  match sc with
  | .memcpy | .memmove | .memset | .memcmp => memOpCost (s.reg 3).toNat
  | .remainingCu => syscallBaseCost
  -- `len / 250 + 100` (sys/lib.rs:1922-1926; `saturating_add` cannot saturate here)
  | .setReturnData => (s.reg 2).toNat / cpiBytesPerUnit + syscallBaseCost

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

/-- The `memmove` helper shared by `sol_memcpy_` and `sol_memmove_`
(sys/mem_ops.rs:136-158): touch and translate `dst` for store, translate `src` for
load, then `ptr::copy`. With `n = 0` nothing is translated. -/
def memmoveBody (s : State) (dst src : BitVec 64) (n : Nat) : Except Fault State := do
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

/-- The effect of syscall `sc` on `s` **after** its cost has been charged: the new
state with `r0` set, or `Fault.syscall`. -/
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
    -- SyscallMemset (sys/mem_ops.rs:111-134): fill with `c as u8`
    sysTranslate s true r1 r3.toNat
    pure ({ s with mem := fillMem s.mem r1 r3.toNat (r2.setWidth 8) }.setReg 0 0)
  | .memcmp => do
    -- SyscallMemcmp (sys/mem_ops.rs:64-109): translate both inputs, compare, then
    -- write the i32 result through a `&mut i32` translation, which needs a writable,
    -- 4-byte-aligned host pointer. The rule below, `(r4 - region start) % 4 = 0`,
    -- assumes every writable region's host buffer starts 16-aligned. That holds for
    -- the stack, the heap and a 0-account input region (all `AlignedMemory<16>`:
    -- rt/mem_pool.rs, rt/serialization.rs; the ELF's rodata is read-only anyway).
    -- Account-data regions under direct mapping point at the accounts' own buffers,
    -- whose alignment this model does not know: revisit this before modelling them.
    sysTranslate s false r1 r3.toNat
    sysTranslate s false r2 r3.toNat
    let res := memcmpResult s.mem r1 r2 r3.toNat
    match translate s.regions true r4 4 with
    | .error _ => .error .syscall
    | .ok reg =>
      if (r4 - reg.start).toNat % 4 = 0 then
        pure ({ s with mem := writeLE s.mem r4 4 (BitVec.ofInt 64 res) }.setReg 0 0)
      else .error .syscall
  | .remainingCu =>
    -- SyscallRemainingComputeUnits (sys/lib.rs:2522-2539): the meter after the charge
    .ok (s.setReg 0 (BitVec.ofNat 64 s.cu))
  | .setReturnData =>
    -- SyscallSetReturnData (sys/lib.rs:1912-1959)
    let len := r2.toNat
    if len > maxReturnData then .error .syscall
    else if len = 0 then .ok ({ s with returnData := [] }.setReg 0 0)
    else match translate s.regions false r1 len with
      | .error _ => .error .syscall
      | .ok _ => .ok ({ s with returnData := readBytes s.mem r1 len }.setReg 0 0)

/-- Run syscall `sc` on `s`, where `s.cu` is the meter after the `call` instruction's
own CU: charge the cost with `consume_checked`, then run the body. -/
def Syscall.run (sc : Syscall) (s : State) : Except Fault State :=
  let cost := sc.cost s
  if s.cu < cost then .error .syscall
  else sc.body { s with cu := s.cu - cost }

end Sbpf
