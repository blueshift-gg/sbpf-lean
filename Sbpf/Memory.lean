import Sbpf.State

/-!
# Memory access

Address translation of the `UnalignedMemoryMapping` that v3 uses under Mollusk (note
§4.2) and little-endian loads and stores (note §3.4).

`MemoryMapping::map(access, addr, len)` (sbpf/memory_region.rs:813-835) does:

1. `find_region(addr)`: the region with the greatest start `≤ addr`
   (sbpf/memory_region.rs:540-573; the 4-entry cache only caches this answer);
2. for a store, the region must be writable (its host buffer is mutable);
3. `vm_to_host_buffer(addr, len)` (sbpf/memory_region.rs:374-389, non-gapped path):
   `addr ≥ start` and `addr - start + len ≤ region length`, with `checked_add`.

Otherwise it raises an access violation. So an access must lie entirely in one region;
straddling a region's end faults even if the next region is adjacent. Mollusk's
access-violation handler (txc/transaction.rs:518-536) only acts on regions that carry
an account payload, which this model has none of (0-account inputs, note §4.4).

Alignment is never checked for instruction loads and stores (`read_unaligned`).
-/

namespace Sbpf

/-- The region `find_region` picks for `addr`: the one with the greatest start
`≤ addr`. -/
def findRegion (rs : List Region) (addr : BitVec 64) : Option Region :=
  rs.foldl (fun acc r =>
    if r.start ≤ addr then
      match acc with
      | some b => if b.start ≤ r.start then some r else some b
      | none => some r
    else acc) none

/-- `MemoryMapping::map` for `[addr, addr + n)`: the region holding the access, or an
access violation. `store` requires a writable region. -/
def translate (rs : List Region) (store : Bool) (addr : BitVec 64) (n : Nat) :
    Except Fault Region :=
  match findRegion rs addr with
  | some r =>
    if (!store || r.writable) && (addr - r.start).toNat + n ≤ r.len then .ok r
    else .error .accessViolation
  | none => .error .accessViolation

/-- The `n` bytes at `addr`, lowest address first. -/
def readBytes (m : Mem) (addr : BitVec 64) (n : Nat) : List (BitVec 8) :=
  (List.range n).map fun i => m (addr + BitVec.ofNat 64 i)

/-- The little-endian value of the `n ≤ 8` bytes at `addr`, zero-extended. -/
def readLE (m : Mem) (addr : BitVec 64) (n : Nat) : BitVec 64 :=
  (List.range n).foldr
    (fun i acc => acc ||| ((m (addr + BitVec.ofNat 64 i)).setWidth 64 <<< (8 * i))) 0

/-- `m` with the low `n` bytes of `v` stored little-endian at `addr`. -/
def writeLE (m : Mem) (addr : BitVec 64) (n : Nat) (v : BitVec 64) : Mem :=
  fun a =>
    let off := (a - addr).toNat
    if off < n then (v >>> (8 * off)).setWidth 8 else m a

/-- `m` with `bs` stored at `addr`. -/
def writeBytes (m : Mem) (addr : BitVec 64) (bs : List (BitVec 8)) : Mem :=
  fun a =>
    let off := (a - addr).toNat
    if h : off < bs.length then bs[off] else m a

/-- `MemoryMapping::load::<T>` with `size_of::<T>() = n` (sbpf/memory_region.rs:882-901):
the zero-extended little-endian value, or an access violation. -/
def load (s : State) (addr : BitVec 64) (n : Nat) : Except Fault (BitVec 64) := do
  let _ ← translate s.regions false addr n
  pure (readLE s.mem addr n)

/-- `MemoryMapping::store::<T>` with `size_of::<T>() = n` (sbpf/memory_region.rs:904-925):
the new memory, or an access violation. -/
def store (s : State) (addr : BitVec 64) (n : Nat) (v : BitVec 64) : Except Fault Mem := do
  let _ ← translate s.regions true addr n
  pure (writeLE s.mem addr n v)

end Sbpf
