import Sbpf.Isa

/-!
# sBPF v3 decoder and verifier

`decode text pc` decodes the instruction at slot `pc` (byte offset `8 * pc`) of the
text section. It returns the instruction and its slot count (2 for `lddw`, else 1), or
`none` when the slot is out of range, its opcode is not in the v3 set (note §2.4), or
it is an `lddw` whose second slot is out of range.

`decode` checks **only** the opcode. Register numbers, `r10` writes, immediates
(division by zero, shift ranges, `le`/`be` widths), jump targets and the `lddw` second
slot's `opc == 0` are verifier rules: they are mirrored by `verify` below, which
follows `RequisiteVerifier::verify` (sbpf/verifier.rs:214-413) for v3.
-/

namespace Sbpf

/-- Byte `i` of `text`, or `0` past the end (total; `decode` never reads past the end). -/
def byteAt (text : ByteArray) (i : Nat) : UInt8 :=
  if h : i < text.size then text[i] else 0

/-- Number of whole slots in `text`. -/
def slotCount (text : ByteArray) : Nat := text.size / 8

/-- The raw fields of slot `pc`, with no checks (`get_insn_unchecked`,
sbpf/ebpf.rs:675-684). `immHi` is `0`. -/
def rawSlot (text : ByteArray) (pc : Nat) : Insn :=
  let b := fun k => byteAt text (8 * pc + k)
  let b1 := b 1
  let off : UInt16 := (b 2).toUInt16 ||| ((b 3).toUInt16 <<< 8)
  let imm : UInt32 :=
    (b 4).toUInt32 ||| ((b 5).toUInt32 <<< 8) ||| ((b 6).toUInt32 <<< 16) |||
      ((b 7).toUInt32 <<< 24)
  { opc := b 0
    dst := Fin.ofNat 16 b1.toNat
    src := Fin.ofNat 16 (b1.toNat / 16)
    off := off.toInt16
    imm := imm.toInt32 }

/-- Decode the instruction at slot `pc`: the instruction and its slot count. See the
module doc for what is (not) checked. For `lddw`, `immHi` is the `imm` of slot
`pc + 1`. -/
def decode (text : ByteArray) (pc : Nat) : Option (Insn × Nat) :=
  if 8 * pc + 8 ≤ text.size then
    let i := rawSlot text pc
    if !isValidOpcode i.opc then none
    else if isWide i.opc then
      if 8 * (pc + 1) + 8 ≤ text.size then
        some ({ i with immHi := (rawSlot text (pc + 1)).imm }, 2)
      else none
    else some (i, 1)
  else none

/-! ## Encoding (for tests and hand-assembled programs) -/

/-- The 8 bytes of one slot holding `opc`, `dst`, `src`, `off`, `imm` (`immHi` is not
encoded; see `Insn.toBytes`). -/
def encodeSlot (opc : UInt8) (dst src : Fin 16) (off : Int16) (imm : Int32) : ByteArray :=
  let o := off.toUInt16
  let m := imm.toUInt32
  ⟨#[opc, (dst.val + 16 * src.val).toUInt8,
     o.toUInt8, (o >>> 8).toUInt8,
     m.toUInt8, (m >>> 8).toUInt8, (m >>> 16).toUInt8, (m >>> 24).toUInt8]⟩

/-- Bytes of an instruction: one slot, or for `lddw` two slots where the second has
`opc = 0`, registers 0, `off = 0` and `imm = immHi` (the layout LLVM emits). -/
def Insn.toBytes (i : Insn) : ByteArray :=
  let s := encodeSlot i.opc i.dst i.src i.off i.imm
  if i.isWide then s ++ encodeSlot 0 0 0 0 i.immHi else s

/-- Concatenate instructions into a text section. -/
def assemble (is : List Insn) : ByteArray :=
  is.foldl (fun acc i => acc ++ i.toBytes) ByteArray.empty

/-! ## Verifier (v3 `RequisiteVerifier`)

Register rules (sbpf/verifier.rs:166-184), checked on every instruction that the loop
visits (not on the second slot of `lddw`):
* `src ≤ 10`;
* `dst ≤ 9`, or `dst = 10` for store opcodes only (v3 has no manual stack-frame bump,
  so `add64 r10, imm` is rejected too).

Per-opcode rules (sbpf/verifier.rs:231-407): `lddw` is not last and its second slot
has `opc = 0`; `div`/`mod` by immediate have `imm ≠ 0`; immediate shifts have
`imm ∈ [0, 32)` or `[0, 64)`; `le`/`be` have `imm ∈ {16, 32, 64}`; jumps target a slot
`pc + 1 + off` inside the program whose `opc ≠ 0`; `callx` has `dst ≤ 9`. The program
length must be a non-zero multiple of 8 (sbpf/verifier.rs:94-102). -/

/-- Register check (`check_registers`, sbpf/verifier.rs:166-184) for v3. -/
def regsOk (i : Insn) : Bool :=
  i.src.val ≤ 10 && (i.dst.val ≤ 9 || (i.dst.val == 10 && isStore i.opc))

/-- Jump-target check (`check_jmp_offset`, sbpf/verifier.rs:142-164). -/
def jumpOk (text : ByteArray) (pc : Nat) (i : Insn) : Bool :=
  let t : Int := (pc : Int) + 1 + i.off.toInt
  0 ≤ t && t < (slotCount text : Int) && (rawSlot text t.toNat).opc != 0

/-- Opcode-specific checks for the instruction `i` at slot `pc` (everything in the
verifier's big `match` except the register check). `false` for unknown opcodes. -/
def insnOk (text : ByteArray) (pc : Nat) (i : Insn) : Bool :=
  let imm := i.imm.toInt
  if !isValidOpcode i.opc then false
  else if isWide i.opc then
    -- check_load_dw: not last, and the second slot has opc 0
    (pc + 1) * 8 < text.size && (rawSlot text (pc + 1)).opc == 0
  else if isJump i.opc then jumpOk text pc i
  else match i.opc.toNat with
    | 0x34 | 0x94 | 0x37 | 0x97 => imm != 0
    | 0x64 | 0x74 | 0xc4 => 0 ≤ imm && imm < 32
    | 0x67 | 0x77 | 0xc7 => 0 ≤ imm && imm < 64
    | 0xd4 | 0xdc => imm == 16 || imm == 32 || imm == 64
    | 0x8d => i.dst.val ≤ 9
    | _ => true

/-- The verifier loop from slot `pc`, with `fuel` steps left (each step advances at
least one slot, so `slotCount text + 1` fuel suffices). -/
def verifyLoop (text : ByteArray) : (fuel pc : Nat) → Bool
  | 0, _ => false
  | fuel + 1, pc =>
    if pc < slotCount text then
      let i := rawSlot text pc
      insnOk text pc i && regsOk i && verifyLoop text fuel (pc + i.slots)
    else pc == slotCount text

/-- `RequisiteVerifier::verify` for sBPF v3 (sbpf/verifier.rs:214-413). The semantics
may assume that the text it runs passed this check. -/
def verify (text : ByteArray) : Bool :=
  text.size % 8 == 0 && text.size != 0 && verifyLoop text (slotCount text + 1) 0

end Sbpf
