import Sbpf.Decode
import Sbpf.State

/-!
# Loading a v3 ELF: `Executable::load` and `RequisiteVerifier`

What `solana-sbpf` 0.23.0 does from the bytes of an ELF to a runnable executable, under
the runtime's `Config` (`create_program_runtime_environment` with debugging features
off; note §1.3, §7):

1. `Executable::load` (sbpf/elf.rs:470-485): read the version from `e_flags`, reject a
   version outside `V0..=V3`, and for `V3` (`enable_stricter_elf_headers`) run the
   strict parser `load_with_strict_parser` (sbpf/elf.rs:488-678). `V0..V2` go to the
   lenient parser (relocations, sections, symbols), which this model does not cover:
   `load` returns `LoadError.lenient` for them.
2. `Executable::verify::<RequisiteVerifier>` (sbpf/elf.rs:379-386,
   sbpf/verifier.rs:214-413) on the text bytes (rt/program_cache_entry.rs:207, 216).

`loadElf` is both, with the exact error kind of each rejection (`LoadError`,
`VerifyError`, whose `toString` is the Rust `Debug` text the difftest compares). On
success it gives the `Program` (text bytes and vaddr), the rodata (`Rodata`: the
read-only region at `MM_RODATA_START` with its host alignment, and its bytes) and the
entry pc. `initState` builds the VM's state at the entry from that plus an input.

No function registry: with `enable_symbol_and_section_labels = false` the strict
parser registers nothing (sbpf/elf.rs:598-664), and for v3 a `call imm` with `src = 1`
is PC-relative (`static_syscalls`) and checked only when executed. The verifier checks
no call targets and has no rule about the last instruction (beyond `lddw` not being
last). See the note §7.3.
-/

namespace Sbpf.Elf

/-! ## Little-endian field reads (only inside ranges the parser checked) -/

def rd8 (b : ByteArray) (o : Nat) : Nat := (byteAt b o).toNat
def rd16 (b : ByteArray) (o : Nat) : Nat := rd8 b o + 2 ^ 8 * rd8 b (o + 1)
def rd32 (b : ByteArray) (o : Nat) : Nat := rd16 b o + 2 ^ 16 * rd16 b (o + 2)
def rd64 (b : ByteArray) (o : Nat) : Nat := rd32 b o + 2 ^ 32 * rd32 b (o + 4)

/-! ## Constants (sbpf/elf_parser/consts.rs, sbpf/ebpf.rs) -/

/-- `size_of::<Elf64Ehdr>()`. -/
def ehdrSize : Nat := 64
/-- `size_of::<Elf64Phdr>()`. -/
def phdrSize : Nat := 56
def ptLoad : Nat := 1
def pfX : Nat := 1
def pfR : Nat := 4
def emBpf : Nat := 247
/-- `ebpf::MM_REGION_SIZE`. -/
def mmRegionSize : Nat := 2 ^ 32
def u64Max : Nat := 2 ^ 64 - 1

/-- `u64::saturating_add`. -/
def satAdd (a b : Nat) : Nat := min (a + b) u64Max

/-! ## Errors -/

/-- `VerifierError` (sbpf/verifier.rs:34-100), the variants `RequisiteVerifier` can
raise for v3. Indices are instruction slots. -/
inductive VerifyError
  | programLengthNotMultiple
  | noProgram
  | divisionByZero (pc : Nat)
  | unsupportedLEBEArgument (pc : Nat)
  | lddwCannotBeLast
  | incompleteLDDW (pc : Nat)
  /-- The target as `usize` (a negative target wraps mod 2^64), and the jump's slot. -/
  | jumpOutOfCode (target pc : Nat)
  | jumpToMiddleOfLDDW (target pc : Nat)
  | invalidSourceRegister (pc : Nat)
  | cannotWriteR10 (pc : Nat)
  | invalidDestinationRegister (pc : Nat)
  | unknownOpCode (opc : UInt8) (pc : Nat)
  /-- `imm as u64` (sign-extended), the operand width, the slot. -/
  | shiftWithOverflow (shift bits pc : Nat)
  | invalidRegister (pc : Nat)
  deriving DecidableEq, Repr

/-- Why loading fails. One constructor per `ElfError` the v3 path can raise
(sbpf/elf.rs:130-150 maps the parser's errors), plus the model-only `lenient` and the
verifier's errors. -/
inductive LoadError
  /-- `ElfError::ValueOutOfBounds` (`ElfParserError::OutOfBounds`): fewer than 52
  bytes (no `e_flags`) or fewer than 64 (no file header). -/
  | valueOutOfBounds
  /-- `ElfError::UnsupportedSBPFVersion`: `e_flags` ≥ 4. -/
  | unsupportedSBPFVersion
  /-- `ElfError::FailedToParse("invalid file header")`. -/
  | invalidFileHeader
  /-- `ElfError::InvalidProgramHeader`. -/
  | invalidProgramHeader
  /-- Model-only: `e_flags ∈ {0, 1, 2}` selects the lenient parser, not modelled. -/
  | lenient (version : Nat)
  /-- `EbpfError::VerifierError(e)` from `Executable::verify`. -/
  | verifier (e : VerifyError)
  deriving DecidableEq, Repr

/-- The Rust `Debug` text of the error. -/
def VerifyError.toString : VerifyError → String
  | .programLengthNotMultiple => "ProgramLengthNotMultiple"
  | .noProgram => "NoProgram"
  | .divisionByZero pc => s!"DivisionByZero({pc})"
  | .unsupportedLEBEArgument pc => s!"UnsupportedLEBEArgument({pc})"
  | .lddwCannotBeLast => "LDDWCannotBeLast"
  | .incompleteLDDW pc => s!"IncompleteLDDW({pc})"
  | .jumpOutOfCode t pc => s!"JumpOutOfCode({t}, {pc})"
  | .jumpToMiddleOfLDDW t pc => s!"JumpToMiddleOfLDDW({t}, {pc})"
  | .invalidSourceRegister pc => s!"InvalidSourceRegister({pc})"
  | .cannotWriteR10 pc => s!"CannotWriteR10({pc})"
  | .invalidDestinationRegister pc => s!"InvalidDestinationRegister({pc})"
  | .unknownOpCode opc pc => s!"UnknownOpCode({opc.toNat}, {pc})"
  | .shiftWithOverflow s b pc => s!"ShiftWithOverflow({s}, {b}, {pc})"
  | .invalidRegister pc => s!"InvalidRegister({pc})"

/-- `load: <ElfError Debug>` or `verify: <VerifierError Debug>`, as the difftest's
reference side prints them; `lenient` is model-only. -/
def LoadError.toString : LoadError → String
  | .valueOutOfBounds => "load: ValueOutOfBounds"
  | .unsupportedSBPFVersion => "load: UnsupportedSBPFVersion"
  | .invalidFileHeader => "load: FailedToParse(\"invalid file header\")"
  | .invalidProgramHeader => "load: InvalidProgramHeader"
  | .lenient v => s!"lenient: V{v}"
  | .verifier e => s!"verify: {e.toString}"

instance : ToString VerifyError := ⟨VerifyError.toString⟩
instance : ToString LoadError := ⟨LoadError.toString⟩

/-! ## The strict parser -/

/-- A program header (`Elf64Phdr`, sbpf/elf_parser/types.rs:43-52). -/
structure Phdr where
  type : Nat
  flags : Nat
  offset : Nat
  vaddr : Nat
  paddr : Nat
  filesz : Nat
  memsz : Nat
  deriving DecidableEq, Repr

/-- Program header `k` of the table at offset 64. -/
def phdrAt (b : ByteArray) (k : Nat) : Phdr :=
  let o := ehdrSize + phdrSize * k
  { type := rd32 b o, flags := rd32 b (o + 4), offset := rd64 b (o + 8),
    vaddr := rd64 b (o + 16), paddr := rd64 b (o + 24), filesz := rd64 b (o + 32),
    memsz := rd64 b (o + 40) }

/-- The file-header condition of the strict parser (sbpf/elf.rs:505-528): `e_ident`
(magic, `ELFCLASS64`, `ELFDATA2LSB`, `EV_CURRENT`, `ELFOSABI_NONE`, ABI version 0, zero
padding), `e_machine = EM_BPF`, `e_version = EV_CURRENT`, `e_phoff = 64`,
`e_ehsize = 64`, `e_phentsize = 56`, `e_phnum ≠ 0` and the program-header table in the
file. `e_type`, `e_entry`, `e_shoff`, `e_flags`, `e_shentsize`, `e_shnum` and
`e_shstrndx` are not checked here. -/
def fileHeaderOk (b : ByteArray) : Bool :=
  let phnum := rd16 b 56
  rd8 b 0 == 0x7f && rd8 b 1 == 0x45 && rd8 b 2 == 0x4c && rd8 b 3 == 0x46 &&
  rd8 b 4 == 2 && rd8 b 5 == 1 && rd8 b 6 == 1 && rd8 b 7 == 0 && rd8 b 8 == 0 &&
  (List.range 7).all (fun k => rd8 b (9 + k) == 0) &&
  rd16 b 18 == emBpf && rd32 b 20 == 1 && rd64 b 32 == ehdrSize &&
  rd16 b 52 == ehdrSize && rd16 b 54 == phdrSize && phnum != 0 &&
  ehdrSize + phdrSize * phnum ≤ b.size

/-- The per-header condition (sbpf/elf.rs:546-566) for a header expected to have
`flags` at `vaddr`, starting at file offset `expOff`. -/
def phdrOk (size : Nat) (h : Phdr) (flags vaddr expOff : Nat) : Bool :=
  h.type == ptLoad && h.flags == flags && h.offset == expOff && h.offset < size &&
  h.offset % 8 == 0 && h.vaddr == vaddr && h.paddr == vaddr && h.filesz == h.memsz &&
  h.filesz ≤ size - h.offset && h.filesz % 8 == 0 && h.memsz < mmRegionSize

/-- Check the expected headers in order, threading the expected offset
(`saturating_add` of each `p_filesz`). -/
def checkPhdrs (size : Nat) : List (Phdr × Nat × Nat) → Nat → Bool
  | [], _ => true
  | (h, flags, vaddr) :: rest, expOff =>
    phdrOk size h flags vaddr expOff && checkPhdrs size rest (satAdd expOff h.filesz)

/-- What the strict parser keeps (`Executable` fields, sbpf/elf.rs:666-677). -/
structure Loaded where
  /-- `elf[text_section_range]`. -/
  text : ByteArray
  textOffset : Nat
  /-- `text_section_vaddr` (always `MM_BYTECODE_START` after the checks). -/
  textVaddr : Nat
  /-- `elf[ro_section_range]` (empty without a `PF_R` header). -/
  rodata : ByteArray
  /-- The rodata's file offset: the ELF bytes are copied into an `AlignedMemory<16>`
  and the rodata region borrows from them, so its host address is this modulo 16. -/
  rodataOffset : Nat
  entry : Nat

/-- `load_with_strict_parser` (sbpf/elf.rs:488-678) with the runtime's config
(`enable_symbol_and_section_labels = false`). `parse_file_header`'s and
`slice_from_bytes`' alignment checks cannot fail (the bytes are copied into an
`AlignedMemory<16>`, the table is at offset 64). -/
def parseStrict (b : ByteArray) : Except LoadError Loaded := do
  if b.size < ehdrSize then throw .valueOutOfBounds
  if !fileHeaderOk b then throw .invalidFileHeader
  let phnum := rd16 b 56
  let phEnd := ehdrSize + phdrSize * phnum
  let skipRodata := (phdrAt b 0).flags != pfR
  if !skipRodata && phnum < 2 then throw .invalidFileHeader
  -- `program_header_table.iter().zip(expected)`: the expected headers, as many as
  -- the table has.
  let expected : List (Nat × Nat) :=
    if skipRodata then [(pfX, mmBytecodeStart.toNat)]
    else [(pfR, mmRodataStart.toNat), (pfX, mmBytecodeStart.toNat)]
  let checked := (List.range (min phnum expected.length)).zip expected |>.map
    fun (k, f, v) => (phdrAt b k, f, v)
  if !checkPhdrs b.size checked phEnd then throw .invalidProgramHeader
  let textH := if skipRodata then phdrAt b 0 else phdrAt b 1
  let (roOff, roLen) := if skipRodata then (phEnd, 0)
    else ((phdrAt b 0).offset, (phdrAt b 0).filesz)
  -- the entry: `vm_range().contains(e_entry + 8 - 1)` (saturating) and 8-aligned
  let eEntry := rd64 b 24
  let last := satAdd eEntry 8 - 1
  if !(textH.vaddr ≤ last && last < satAdd textH.vaddr textH.memsz) || eEntry % 8 != 0 then
    throw .invalidFileHeader
  pure { text := b.extract textH.offset (textH.offset + textH.filesz),
         textOffset := textH.offset, textVaddr := textH.vaddr,
         rodata := b.extract roOff (roOff + roLen), rodataOffset := roOff,
         entry := (eEntry - textH.vaddr) / 8 }

/-- `Executable::load` (sbpf/elf.rs:470-485): the version from `e_flags`
(`get_sbpf_version`, sbpf/elf.rs:1279-1295: `OutOfBounds` below 52 bytes), the
runtime's `enabled_sbpf_versions = V0..=V3`, then the strict parser for v3. -/
def load (b : ByteArray) : Except LoadError Loaded := do
  if b.size < 52 then throw .valueOutOfBounds
  let flags := rd32 b 48
  if flags > 3 then throw .unsupportedSBPFVersion
  if flags < 3 then throw (.lenient flags)
  parseStrict b

/-! ## The verifier with its error kinds -/

/-- `check_jmp_offset` (sbpf/verifier.rs:142-164). -/
def jumpCheck (text : ByteArray) (pc : Nat) (i : Insn) : Except VerifyError Unit :=
  let t : Int := (pc : Int) + 1 + i.off.toInt
  let tu := (t % 2 ^ 64).toNat
  if 0 ≤ t && t < (slotCount text : Int) then
    if (rawSlot text t.toNat).opc != 0 then .ok () else .error (.jumpToMiddleOfLDDW tu pc)
  else .error (.jumpOutOfCode tu pc)

/-- The verifier's big `match` for the instruction `i` at slot `pc`
(sbpf/verifier.rs:231-407 with the v3 predicates of note §1.2). -/
def insnCheck (text : ByteArray) (pc : Nat) (i : Insn) : Except VerifyError Unit :=
  let imm := i.imm.toInt
  let shift := fun (bits : Nat) =>
    if 0 ≤ imm && imm < bits then .ok () else .error (.shiftWithOverflow (imm % 2 ^ 64).toNat bits pc)
  if !isValidOpcode i.opc then .error (.unknownOpCode i.opc pc)
  else if isWide i.opc then
    -- check_load_dw (sbpf/verifier.rs:129-140)
    if (pc + 1) * 8 < text.size then
      if (rawSlot text (pc + 1)).opc == 0 then .ok () else .error (.incompleteLDDW pc)
    else .error .lddwCannotBeLast
  else if isJump i.opc then jumpCheck text pc i
  else match i.opc.toNat with
    | 0x34 | 0x94 | 0x37 | 0x97 => if imm != 0 then .ok () else .error (.divisionByZero pc)
    | 0x64 | 0x74 | 0xc4 => shift 32
    | 0x67 | 0x77 | 0xc7 => shift 64
    | 0xd4 | 0xdc =>
      if imm == 16 || imm == 32 || imm == 64 then .ok () else .error (.unsupportedLEBEArgument pc)
    -- check_callx_register: v3 takes the register from `dst`
    | 0x8d => if i.dst.val ≤ 9 then .ok () else .error (.invalidRegister pc)
    | _ => .ok ()

/-- `check_registers` (sbpf/verifier.rs:166-184) for v3 (no manual stack-frame bump). -/
def regsCheck (pc : Nat) (i : Insn) : Except VerifyError Unit :=
  if 10 < i.src.val then .error (.invalidSourceRegister pc)
  else if i.dst.val ≤ 9 || (i.dst.val == 10 && isStore i.opc) then .ok ()
  else if i.dst.val == 10 then .error (.cannotWriteR10 pc)
  else .error (.invalidDestinationRegister pc)

/-- The verifier loop from slot `pc` with `fuel` steps (as `Sbpf.verifyLoop`). The final
`insn_ptr != len / 8` check (`JumpOutOfCode(ptr, ptr)`) cannot fire after a complete
`lddw` check, but is kept. -/
def verifyLoopE (text : ByteArray) : (fuel pc : Nat) → Except VerifyError Unit
  | 0, pc => .error (.jumpOutOfCode pc pc)
  | fuel + 1, pc =>
    if pc < slotCount text then
      let i := rawSlot text pc
      match insnCheck text pc i with
      | .error e => .error e
      | .ok () =>
        -- `lddw` advances `insn_ptr` before `check_registers`, so its register errors
        -- name the second slot (sbpf/verifier.rs:232-235, 410)
        match regsCheck (if isWide i.opc then pc + 1 else pc) i with
        | .error e => .error e
        | .ok () => verifyLoopE text fuel (pc + i.slots)
    else if pc == slotCount text then .ok () else .error (.jumpOutOfCode pc pc)

/-- `RequisiteVerifier::verify` for v3 with its error (sbpf/verifier.rs:214-413). -/
def verifyE (text : ByteArray) : Except VerifyError Unit :=
  if text.size % 8 != 0 then .error .programLengthNotMultiple
  else if text.size == 0 then .error .noProgram
  else verifyLoopE text (slotCount text + 1) 0

/-! ### `verifyE` accepts exactly what `Sbpf.verify` accepts -/

theorem jumpCheck_ok (text : ByteArray) (pc : Nat) (i : Insn) :
    (jumpCheck text pc i).toBool = jumpOk text pc i := by
  unfold jumpCheck jumpOk
  by_cases h0 : 0 ≤ (pc : Int) + 1 + i.off.toInt <;>
    by_cases h1 : (pc : Int) + 1 + i.off.toInt < (slotCount text : Int) <;>
    simp only [h0, h1, decide_true, decide_false, Bool.true_and, Bool.and_false,
      Bool.false_and, Bool.and_true, ↓reduceIte, Except.toBool] <;>
    by_cases h2 : (rawSlot text ((pc : Int) + 1 + i.off.toInt).toNat).opc = 0 <;> simp_all

theorem insnCheck_ok (text : ByteArray) (pc : Nat) (i : Insn) :
    (insnCheck text pc i).toBool = insnOk text pc i := by
  unfold insnCheck insnOk
  simp only
  split
  · rfl
  split
  · split
    · split <;> simp_all [Except.toBool]
    · simp_all [Except.toBool]; omega
  split
  · exact jumpCheck_ok text pc i
  split <;> (try split) <;> simp_all [Except.toBool]

theorem regsCheck_ok (pc : Nat) (i : Insn) : (regsCheck pc i).toBool = regsOk i := by
  unfold regsCheck regsOk
  by_cases hs : 10 < i.src.val
  · simp [hs, Except.toBool]; omega
  · have : i.src.val ≤ 10 := by omega
    simp only [hs, ite_false, this, decide_true, Bool.true_and]
    split
    · simp_all [Except.toBool]
    · split <;> simp_all [Except.toBool]

theorem verifyLoopE_ok (text : ByteArray) (fuel pc : Nat) :
    (verifyLoopE text fuel pc).toBool = verifyLoop text fuel pc := by
  induction fuel generalizing pc with
  | zero => rfl
  | succ fuel ih =>
    unfold verifyLoopE verifyLoop
    split
    · dsimp only
      have hi := insnCheck_ok text pc (rawSlot text pc)
      have hr := regsCheck_ok (if isWide (rawSlot text pc).opc then pc + 1 else pc)
        (rawSlot text pc)
      cases hc : insnCheck text pc (rawSlot text pc) with
      | error e =>
        rw [hc] at hi
        simp [Except.toBool] at hi
        rw [hi]; rfl
      | ok u =>
        rw [hc] at hi
        simp [Except.toBool] at hi
        cases hr2 : regsCheck (if isWide (rawSlot text pc).opc then pc + 1 else pc)
            (rawSlot text pc) with
        | error e =>
          rw [hr2] at hr
          simp [Except.toBool] at hr
          rw [hi, hr]; rfl
        | ok u2 =>
          rw [hr2] at hr
          simp [Except.toBool] at hr
          rw [hi, hr, ← ih]; rfl
    · split <;> simp_all [Except.toBool]

/-- The verifier with error kinds accepts exactly the programs `Sbpf.verify` accepts
(the precondition the semantics assumes). -/
theorem verifyE_ok (text : ByteArray) : (verifyE text).toBool = verify text := by
  unfold verifyE verify
  by_cases h8 : text.size % 8 = 0
  · by_cases h0 : text.size = 0
    · simp [h0, Except.toBool]
    · simp [h8, h0, verifyLoopE_ok]
  · simp [h8, Except.toBool]

/-! ## `loadElf` -/

/-- The read-only data: its region (`MM_RODATA_START`, read-only, host offset) and its
bytes. -/
structure Rodata where
  region : Region
  bytes : ByteArray

def Loaded.program (l : Loaded) : Program :=
  { text := l.text, vaddr := BitVec.ofNat 64 l.textVaddr }

/-- `get_ro_region` (sbpf/elf.rs:1298-1308): `MemoryRegion::new(&elf[range],
MM_RODATA_START)`, read-only. -/
def Loaded.rodataRegion (l : Loaded) : Rodata :=
  { region := { start := mmRodataStart, len := l.rodata.size, writable := false,
                hostOff := l.rodataOffset % hostAlign },
    bytes := l.rodata }

end Sbpf.Elf

namespace Sbpf

open Elf in
/-- From ELF bytes to a runnable executable: `Executable::load` then
`RequisiteVerifier` (rt/program_cache_entry.rs:207-216). The program, the rodata and
the entry pc, or the first error. -/
def loadElf (b : ByteArray) : Except LoadError (Program × Rodata × Nat) := do
  let l ← load b
  match verifyE l.text with
  | .error e => throw (.verifier e)
  | .ok () => pure (l.program, l.rodataRegion, l.entry)

/-- The stack region: `stack_frame_size · max_call_depth` bytes at `MM_STACK_START`,
writable, no gaps in v3 (rt/vm.rs:86-101, sbpf/vm.rs:149-151). -/
def stackRegion : Region :=
  { start := mmStackStart, len := stackFrameSize * maxCallDepth, writable := true }

/-- The heap region: `heap_size` bytes at `MM_HEAP_START` (rt/vm.rs:102). -/
def heapRegion (heapSize : Nat) : Region :=
  { start := mmHeapStart, len := heapSize, writable := true }

/-- The bytes of `chunks` (start, bytes) at their addresses, zero elsewhere. -/
def memOfChunks (chunks : List (BitVec 64 × ByteArray)) : Mem := fun a =>
  match chunks.find? (fun (s, d) => s ≤ a && (a - s).toNat < d.size) with
  | some (s, d) => (byteAt d (a - s).toNat).toBitVec
  | none => 0

/-- The VM's state at the program's entry (rt/vm.rs:60-101, 312-317; sbpf/vm.rs:
373-387): regions rodata, stack, heap (`env.heapSize`, zero) and the input regions
(`input`: each region with its initial bytes, the rest zero); `r1 = MM_INPUT_START`,
`r2 = r2` (the instruction data's address), `r10` at the top of the first frame, the
rest 0; `pc` the entry; `cu` compute units. -/
def initState (exe : Program × Elf.Rodata × Nat) (input : List (Region × ByteArray))
    (cu : Nat) (env : Env := {}) (r2 : BitVec 64 := 0) : State :=
  let (_, ro, entry) := exe
  { regs := initRegs mmInputStart r2, pc := entry,
    mem := memOfChunks ((mmRodataStart, ro.bytes) :: input.map fun (r, d) => (r.start, d)),
    frames := [], cu,
    regions := [ro.region, stackRegion, heapRegion env.heapSize] ++ input.map (·.1),
    env }

end Sbpf
