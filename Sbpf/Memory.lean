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
an account payload (`Region.account`): for those, a store that does not fit may grow
the region first (`accountGrow`, `storeH`, note §4.5.4).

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

/-! ## The access-violation handler (txc/transaction.rs:518-623)

`MemoryMapping::store` and the syscalls' `touch` go through
`map_with_access_violation_handler` (sbpf/memory_region.rs:838-879): when `map` fails,
the region `find_region` picked (if any) is cloned and handed to the transaction
context's handler, with `max_len` = the next region's start minus the region's start
(`u64::MAX` minus it for the last region); if the clone then maps the access it replaces
the region. Loads never change anything (the handler returns at once). Under
`virtual_address_space_adjustments` and `account_data_direct_mapping` (both on), the
handler, for a region with a payload (the account's index in the transaction):

1. returns unless `requested = addr + len - start` (saturating) is at most `max_len`;
2. touches the account; if `requested` exceeds the region, resizes the account data to
   `new_len = min(max_len, MAX_ACCOUNT_DATA_LEN, old_len + remaining)` with zeros, where
   `remaining = max(0, MAX_ACCOUNT_DATA_GROWTH_PER_TRANSACTION - resize_delta)`, and
   adds `new_len - old_len` to `resize_delta`;
3. points the region at the account data (`raw_mut_data_slice`): mutable, of the
   account's length.

A payload region is writable in this model (note §4.5.3), so `map` only fails for it
when the access ends beyond the region (a read-only payload region, which only CPI
could leave behind, is made writable as step 3 does). When the retried access still fails (the
growth limits bind) the run ends with an access violation, and the handler's changes to
the account are unobservable; `accountGrow` therefore only reports growth that makes
the access fit. The account's data length is the region's length throughout.

After step 3 the region's host buffer is the account's `Vec` after `resize` (or after
`Arc::make_mut` unshared it): a heap block from the allocator whenever the data moved
(an empty account's dangling pointer always does), which the system allocators of macOS
and glibc align to 16, or the unmoved buffer, whose offset was already 0 for non-empty
data. So the grown region's `hostOff` is 0 (note §4.5.3). -/

/-- `MAX_ACCOUNT_DATA_LEN` (txc/lib.rs:19): 10 MiB. -/
def maxAccountDataLen : Nat := 10 * 1024 * 1024

/-- `MAX_ACCOUNT_DATA_GROWTH_PER_TRANSACTION` (txc/lib.rs:23): 20 MiB. -/
def maxAccountDataGrowth : Int := 2 * maxAccountDataLen

/-- `max_len` of the handler: the start of the region after `r` (by start address)
minus `r`'s start, or `u64::MAX` minus it for the last region. -/
def handlerMaxLen (rs : List Region) (r : Region) : Nat :=
  let next := rs.foldl (fun acc q =>
    if r.start < q.start && q.start.toNat < acc then q.start.toNat else acc) (2 ^ 64 - 1)
  next - r.start.toNat

/-- `rs` with region `r` (identified by its start) replaced by `r'`. -/
def replaceRegion (rs : List Region) (r r' : Region) : List Region :=
  rs.map fun q => if q.start = r.start then r' else q

/-- The access-violation handler for a store of `n` bytes at `addr` (see the section
doc): the state with the account's region grown so that the access fits, or `none` if
the handler does not make it fit. The new bytes are zero. -/
def accountGrow (s : State) (addr : BitVec 64) (n : Nat) : Option State :=
  match findRegion s.regions addr with
  | none => none
  | some r =>
    match r.account with
    | none => none
    | some _ =>
      let maxLen := handlerMaxLen s.regions r
      let requested := min (addr.toNat + n) (2 ^ 64 - 1) - r.start.toNat
      if requested ≤ maxLen then
        let remaining := (max 0 (maxAccountDataGrowth - s.sys.input.resizeDelta)).toNat
        let newLen := if r.len < requested then
          min (min maxLen maxAccountDataLen) (r.len + remaining) else r.len
        if requested ≤ newLen then
          let r' := { r with len := newLen, writable := true, hostOff := 0 }
          some { s with
            regions := replaceRegion s.regions r r'
            mem := writeBytes s.mem (r.start + BitVec.ofNat 64 r.len)
              (List.replicate (newLen - r.len) 0)
            sys := { s.sys with input :=
              { s.sys.input with resizeDelta := s.sys.input.resizeDelta + (newLen - r.len : Nat) } } }
        else none
      else none

/-- `MemoryMapping::store` with the access-violation handler, as `st`/`stx` run it:
the new state, or an access violation. -/
def storeH (s : State) (addr : BitVec 64) (n : Nat) (v : BitVec 64) : Except Fault State :=
  match store s addr n v with
  | .ok m => .ok { s with mem := m }
  | .error f =>
    match accountGrow s addr n with
    | some s' => (store s' addr n v).map fun m => { s' with mem := m }
    | none => .error f

end Sbpf
