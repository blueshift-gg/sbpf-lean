import Sbpf.Syscalls.Log

/-!
# The runtime syscalls (group A)

`abort`, `sol_panic_`, `sol_get_return_data`, `sol_get_stack_height`, `sol_alloc_free_`
and `sol_get_processed_sibling_instruction` (sys/lib.rs). Note §6.13.
-/

namespace Sbpf.Runtime

/-- `abort()` (sys/lib.rs:717-731): `SyscallError::Abort`, charging nothing. -/
def abort : SyscallImpl where
  exec := sysFail

/-- `sol_panic_(file, len, line, column)` (sys/lib.rs:733-756): charge `len`, translate
the file name as a string (invalid UTF-8: `InvalidString`), then fail with
`SyscallError::Panic` in any case. -/
def panic : SyscallImpl where
  exec := do
    let file ← arg 1
    let len := (← arg 2).toNat
    consume len
    let _ ← translateString file len
    sysFail

/-- `sol_get_return_data(addr, length, program_id_addr)` (sys/lib.rs:1960-2005): charge
100; `length := min(length, return data length)`; if that is not 0, charge
`(length + 32) / 250`, translate `[addr, addr + length)` and the 32-byte program id for
store (`translate_mut!`, which also rejects overlap), copy both. Returns the full length
of the return data. -/
def getReturnData : SyscallImpl where
  exec := do
    let addr ← arg 1
    let length := (← arg 2).toNat
    let pid ← arg 3
    consume syscallBaseCost
    let s ← get
    let rd := s.returnData
    let length := min length rd.length
    if length ≠ 0 then
      consume ((length + 32) / cpiBytesPerUnit)
      translateMut [MutRef.slc addr length 1 1, MutRef.type pid 32 1]
      writeMem addr (rd.take length)
      writeMem pid s.sys.returnProgram
    ret (BitVec.ofNat 64 rd.length)
  writes s :=
    [((s.reg 1).toNat, min (s.reg 2).toNat s.returnData.length), ((s.reg 3).toNat, 32)]

/-- `sol_get_stack_height()` (sys/lib.rs:2107-2122): charge 100, return the stack
height. -/
def getStackHeight : SyscallImpl where
  exec := do
    consume syscallBaseCost
    ret (BitVec.ofNat 64 (← getEnv).stackHeight)

/-- The allocation alignment when `check_aligned`: `BPF_ALIGN_OF_U128`
(sys/lib.rs:774-778). -/
abbrev allocAlign : Nat := bpfAlignOfU128

/-- `sol_alloc_free_(size, free_addr)` (sys/lib.rs:758-791): no charge. With
`Layout::from_size_align(size, 8)` invalid (`size > isize::MAX - 7`) it returns 0; a free
(`free_addr ≠ 0`) returns 0 and does nothing; otherwise the bump allocator
(`BpfAllocator::alloc`, rt/invoke_context.rs:143-160) aligns its position up to 8 and
returns `MM_HEAP_START + position` if `size` more bytes fit in the heap size, else 0. -/
def allocFree : SyscallImpl where
  exec := do
    let size := (← arg 1).toNat
    let free ← arg 2
    if size > isizeMax - (allocAlign - 1) then ret 0
    else if free ≠ 0 then ret 0
    else
      let s ← get
      let pos := s.sys.heapPos
      let pad := (allocAlign - pos % allocAlign) % allocAlign
      if satAdd (satAdd pos pad) size ≤ s.env.heapSize then
        let p := satAdd pos pad
        set { s with sys := { s.sys with heapPos := satAdd p size } }
        ret (BitVec.ofNat 64 (satAdd mmHeapStart.toNat p))
      else ret 0

/-! ## `sol_get_processed_sibling_instruction` -/

/-- The search of sys/lib.rs:2027-2057 over the trace indices `is` (in reverse order),
for the `index`-th earlier sibling at stack height `h` with caller `caller`: entries with
another caller are skipped, a lower stack height ends the search, and the entries at
height `h` are counted from the current instruction's own (reverse index 0). `none` in
the outer option: an index missing from the trace (`CallDepth`). -/
def findSibling (trace : List TraceEntry) (h caller index : Nat) :
    List Nat → Nat → Option (Option TraceEntry)
  | [], _ => some none
  | i :: is, rev =>
    match trace[i]? with
    | none => none
    | some e =>
      if e.caller ≠ caller then findSibling trace h caller index is rev
      else if e.stackHeight < h then some none
      else if e.stackHeight = h then
        if satAdd index 1 = rev then some (some e)
        else findSibling trace h caller index is (rev + 1)
      else findSibling trace h caller index is rev

/-- `AccountMeta` (repr(C): pubkey, is_signer, is_writable; 34 bytes, alignment 1). -/
def accountMetaBytes (a : InstrAccount) : Bytes :=
  a.key ++ [if a.signer then 1 else 0, if a.writable then 1 else 0]

/-- `sol_get_processed_sibling_instruction(index, hdr, program_id, data, accounts)`
(sys/lib.rs:2007-2105): charge 100; search the trace (`findSibling`; at stack height 1
over the top-level instructions `0..next_top_level`, else over the last
`number_of_cpis` entries); none found returns 0. Found: translate the
`ProcessedSiblingInstruction` header at `hdr` (16 bytes, alignment 8) for store; if its
`data_len` and `accounts_len` equal the instruction's, translate the program id (32), the
data (`data_len` bytes), the accounts (`accounts_len` × 34 bytes) and the header again
(`translate_mut!`, overlap rejected) and write the first three; otherwise write the
instruction's lengths into the header. Either way it returns 1. -/
def getProcessedSiblingInstruction : SyscallImpl where
  exec := do
    let index := (← arg 1).toNat
    let hdr ← arg 2
    let pid ← arg 3
    let dataAddr ← arg 4
    let accAddr ← arg 5
    consume syscallBaseCost
    let env ← getEnv
    let rt := env.runtime
    let h := env.stackHeight
    let range :=
      if h = 1 then List.range rt.nextTopLevel
      else List.range' (rt.trace.length - rt.cpis) (rt.trace.length - (rt.trace.length - rt.cpis))
    match findSibling rt.trace h rt.currentCaller index range.reverse 0 with
    | none => sysFail
    | some none => ret 0
    | some (some e) =>
      translateMut [MutRef.type hdr 16 8]
      let dataLen ← readU64 hdr
      let accLen ← readU64 (hdr + 8)
      if dataLen.toNat = e.data.length ∧ accLen.toNat = e.accounts.length then
        translateMut [MutRef.type pid 32 1, MutRef.slc dataAddr dataLen.toNat 1 1,
          MutRef.slc accAddr accLen.toNat accountMetaSize 1, MutRef.type hdr 16 8]
        writeMem pid e.programId
        writeMem dataAddr e.data
        writeMem accAddr (e.accounts.flatMap accountMetaBytes)
      else
        writeMem hdr (leBytes 8 e.data.length ++ leBytes 8 e.accounts.length)
      ret 1
  writes s :=
    let hdr := s.reg 2
    [(hdr.toNat, 16), ((s.reg 3).toNat, 32), ((s.reg 4).toNat, (readLE s.mem hdr 8).toNat),
     ((s.reg 5).toNat, accountMetaSize * (readLE s.mem (hdr + 8) 8).toNat)]

end Sbpf.Runtime
