import Sbpf.Decode

/-!
# Decoder tests

* `spec`: the v3 opcode set copied independently from note §2.4 (113 opcodes), checked
  against `mnemonic` over all 256 byte values.
* One decode example per opcode in `spec`, with every field checked.
* Hand-assembled byte slots (not produced by `encodeSlot`) for field extraction and
  sign extension.
* `lddw` (two slots), out-of-range and invalid-opcode cases.
* Real slots copied from `llvm-objdump -d` of
  `program-test/target/bpfel-unknown-none/release/libprogram_test.so`.
* `verify`: one accepted program and one rejection per verifier rule.
-/

namespace Sbpf.Test

open Sbpf

/-! ## The opcode set (note §2.4) -/

/-- note §2.4, transcribed row by row. -/
def spec : List (Nat × String) := [
  (0x18, "lddw"),
  (0x61, "ldxw"), (0x69, "ldxh"), (0x71, "ldxb"), (0x79, "ldxdw"),
  (0x62, "stw"), (0x6a, "sth"), (0x72, "stb"), (0x7a, "stdw"),
  (0x63, "stxw"), (0x6b, "stxh"), (0x73, "stxb"), (0x7b, "stxdw"),
  (0x04, "add32_imm"), (0x0c, "add32_reg"),
  (0x14, "sub32_imm"), (0x1c, "sub32_reg"),
  (0x24, "mul32_imm"), (0x2c, "mul32_reg"),
  (0x34, "div32_imm"), (0x3c, "div32_reg"),
  (0x44, "or32_imm"), (0x4c, "or32_reg"),
  (0x54, "and32_imm"), (0x5c, "and32_reg"),
  (0x64, "lsh32_imm"), (0x6c, "lsh32_reg"),
  (0x74, "rsh32_imm"), (0x7c, "rsh32_reg"),
  (0x84, "neg32"),
  (0x94, "mod32_imm"), (0x9c, "mod32_reg"),
  (0xa4, "xor32_imm"), (0xac, "xor32_reg"),
  (0xb4, "mov32_imm"), (0xbc, "mov32_reg"),
  (0xc4, "arsh32_imm"), (0xcc, "arsh32_reg"),
  (0xd4, "le"), (0xdc, "be"),
  (0x07, "add64_imm"), (0x0f, "add64_reg"),
  (0x17, "sub64_imm"), (0x1f, "sub64_reg"),
  (0x27, "mul64_imm"), (0x2f, "mul64_reg"),
  (0x37, "div64_imm"), (0x3f, "div64_reg"),
  (0x47, "or64_imm"), (0x4f, "or64_reg"),
  (0x57, "and64_imm"), (0x5f, "and64_reg"),
  (0x67, "lsh64_imm"), (0x6f, "lsh64_reg"),
  (0x77, "rsh64_imm"), (0x7f, "rsh64_reg"),
  (0x87, "neg64"),
  (0x97, "mod64_imm"), (0x9f, "mod64_reg"),
  (0xa7, "xor64_imm"), (0xaf, "xor64_reg"),
  (0xb7, "mov64_imm"), (0xbf, "mov64_reg"),
  (0xc7, "arsh64_imm"), (0xcf, "arsh64_reg"),
  (0x16, "jeq32_imm"), (0x1e, "jeq32_reg"),
  (0x26, "jgt32_imm"), (0x2e, "jgt32_reg"),
  (0x36, "jge32_imm"), (0x3e, "jge32_reg"),
  (0x46, "jset32_imm"), (0x4e, "jset32_reg"),
  (0x56, "jne32_imm"), (0x5e, "jne32_reg"),
  (0x66, "jsgt32_imm"), (0x6e, "jsgt32_reg"),
  (0x76, "jsge32_imm"), (0x7e, "jsge32_reg"),
  (0xa6, "jlt32_imm"), (0xae, "jlt32_reg"),
  (0xb6, "jle32_imm"), (0xbe, "jle32_reg"),
  (0xc6, "jslt32_imm"), (0xce, "jslt32_reg"),
  (0xd6, "jsle32_imm"), (0xde, "jsle32_reg"),
  (0x05, "ja"),
  (0x15, "jeq_imm"), (0x1d, "jeq_reg"),
  (0x25, "jgt_imm"), (0x2d, "jgt_reg"),
  (0x35, "jge_imm"), (0x3d, "jge_reg"),
  (0x45, "jset_imm"), (0x4d, "jset_reg"),
  (0x55, "jne_imm"), (0x5d, "jne_reg"),
  (0x65, "jsgt_imm"), (0x6d, "jsgt_reg"),
  (0x75, "jsge_imm"), (0x7d, "jsge_reg"),
  (0xa5, "jlt_imm"), (0xad, "jlt_reg"),
  (0xb5, "jle_imm"), (0xbd, "jle_reg"),
  (0xc5, "jslt_imm"), (0xcd, "jslt_reg"),
  (0xd5, "jsle_imm"), (0xdd, "jsle_reg"),
  (0x85, "call"), (0x8d, "callx"), (0x95, "exit")]

#guard spec.length == 113
#guard (spec.map (·.1)).eraseDups.length == 113
-- Every byte: valid iff listed in §2.4, with the listed mnemonic.
#guard (List.range 256).all fun n =>
  mnemonic n.toUInt8 == (spec.find? (·.1 == n)).map (·.2)
#guard ((List.range 256).filter fun n => isValidOpcode n.toUInt8).length == 113
-- Class counts (low 3 bits): LD 1, LDX 4, ST 4, STX 4, ALU32 27, JMP 26, JMP32 22, ALU64 25.
#guard [Cls.ld, .ldx, .st, .stx, .alu32, .jmp, .jmp32, .alu64].map
    (fun c => (spec.filter fun p => opcCls p.1.toUInt8 == c).length)
  == [1, 4, 4, 4, 27, 26, 22, 25]
-- Opcodes the note calls invalid in v3: JMP32 `ja` (0x06), `hor64` (0xf7), 0x0d; v2
-- PQR opcodes with no v3 meaning (0x86, 0x8e, 0x96, 0x9e, 0xe6, 0xf6, 0xfe); v2 memory
-- opcodes that are not also classic v3 opcodes (ld4b reg 0x8c, st4b reg 0x8f); and a
-- few never-valid bytes.
#guard [0x00, 0x06, 0x0d, 0xf7, 0x86, 0x8e, 0x96, 0x9e, 0xe6, 0xf6, 0xfe, 0x8c, 0x8f,
        0xe7, 0xd7, 0x60, 0x68, 0xff].all fun n => !isValidOpcode n.toUInt8

/-! ## One decode example per opcode, every field checked -/

/-- A test instruction for `opc` with distinct, mostly negative field values derived
from `opc`, so each opcode exercises different nibbles and signs. -/
def sample (opc : Nat) : Insn :=
  { opc := opc.toUInt8
    dst := Fin.ofNat 16 (opc % 11)
    src := Fin.ofNat 16 (opc / 16 + opc)
    off := (Int16.ofInt (-(opc : Int) * 97))
    imm := (Int32.ofInt (-(opc : Int) * 1000003))
    immHi := if opc == 0x18 then Int32.ofInt (opc * 7919 - 2^31) else 0 }

/-- Opcodes whose sample does not decode back to itself (expected: none). -/
def perOpcodeFailures : List Nat :=
  spec.filterMap fun (opc, _) =>
    let i := sample opc
    if decode i.toBytes 0 == some (i, i.slots) then none else some opc

#guard perOpcodeFailures == []
-- The samples really vary the fields (sign of off/imm, nibble values).
#guard (spec.map fun p => (sample p.1).dst).eraseDups.length == 11
#guard (spec.map fun p => (sample p.1).src).eraseDups.length == 16
#guard (sample 0x95).off.toInt < 0 && (sample 0x95).imm.toInt < 0
-- Same, decoding at a non-zero slot after a filler `exit`.
#guard spec.all fun (opc, _) =>
  let i := sample opc
  decode (encodeSlot 0x95 0 0 0 0 ++ i.toBytes) 1 == some (i, i.slots)

/-! ## Hand-assembled slots (bytes written out, not produced by `encodeSlot`) -/

def bytes (l : List Nat) : ByteArray := ⟨(l.map Nat.toUInt8).toArray⟩

-- ldxdw r3, [r2+8]: dst low nibble, src high nibble.
#guard decode (bytes [0x79, 0x23, 0x08, 0x00, 0, 0, 0, 0]) 0 ==
  some ({ opc := 0x79, dst := 3, src := 2, off := 8, imm := 0 }, 1)
-- off = 0xfff4 = -12, both nibbles set: r15/r10 encoding still decodes (verifier rejects).
#guard decode (bytes [0x61, 0xaf, 0xf4, 0xff, 0, 0, 0, 0]) 0 ==
  some ({ opc := 0x61, dst := 15, src := 10, off := -12, imm := 0 }, 1)
-- imm little-endian and sign: 0x80000000 = -2^31; 0x7fffffff = 2^31 - 1.
#guard decode (bytes [0xb4, 0x01, 0, 0, 0x00, 0x00, 0x00, 0x80]) 0 ==
  some ({ opc := 0xb4, dst := 1, src := 0, off := 0, imm := -2147483648 }, 1)
#guard decode (bytes [0xb7, 0x01, 0, 0, 0xff, 0xff, 0xff, 0x7f]) 0 ==
  some ({ opc := 0xb7, dst := 1, src := 0, off := 0, imm := 2147483647 }, 1)
-- off extremes: 0x8000 = -32768, 0x7fff = 32767; imm bytes in distinct positions.
#guard decode (bytes [0x05, 0x00, 0x00, 0x80, 0x01, 0x02, 0x03, 0x04]) 0 ==
  some ({ opc := 0x05, dst := 0, src := 0, off := -32768, imm := 0x04030201 }, 1)
#guard decode (bytes [0x05, 0x00, 0xff, 0x7f, 0, 0, 0, 0]) 0 ==
  some ({ opc := 0x05, dst := 0, src := 0, off := 32767, imm := 0 }, 1)

-- Kernel-checked examples (by `decide`).
example : decode (bytes [0x95, 0, 0, 0, 0, 0, 0, 0]) 0 =
    some ({ opc := 0x95, dst := 0, src := 0, off := 0, imm := 0 }, 1) := by decide
example : decode (bytes [0x06, 0, 0, 0, 0, 0, 0, 0]) 0 = none := by decide
example : (decode (bytes [0x1d, 0x34, 0xc9, 0xff, 0, 0, 0, 0]) 0).map (·.1.off) = some (-55) := by
  decide

-- Classes and widths.
#guard (Insn.cls { opc := 0x79, dst := 0, src := 0, off := 0, imm := 0 }) == .ldx
#guard (Insn.cls { opc := 0x16, dst := 0, src := 0, off := 0, imm := 0 }) == .jmp32
#guard (Insn.cls { opc := 0x85, dst := 0, src := 0, off := 0, imm := 0 }) == .jmp
#guard (Insn.cls { opc := 0xdc, dst := 0, src := 0, off := 0, imm := 0 }) == .alu32
#guard (List.range 256).all fun n => isWide n.toUInt8 == (n == 0x18)

/-! ## `lddw` -/

-- lddw r1, 0x1122334455667788: slot 2 has opc 0 and carries the high half.
def lddwText : ByteArray :=
  bytes [0x18, 0x01, 0, 0, 0x88, 0x77, 0x66, 0x55,
         0x00, 0x00, 0, 0, 0x44, 0x33, 0x22, 0x11]

#guard decode lddwText 0 ==
  some ({ opc := 0x18, dst := 1, src := 0, off := 0, imm := 0x55667788, immHi := 0x11223344 }, 2)
#guard (decode lddwText 0).map (·.1.imm64) == some 0x1122334455667788
-- Negative low half must not sign-extend into the high half (zext of imm as u32).
#guard ({ opc := 0x18, dst := 1, src := 0, off := 0, imm := -1, immHi := 0 } : Insn).imm64
  == 0x00000000ffffffff
#guard ({ opc := 0x18, dst := 1, src := 0, off := 0, imm := 0, immHi := -1 } : Insn).imm64
  == 0xffffffff00000000
-- The second slot itself (opc 0) is not an instruction.
#guard decode lddwText 1 == none
-- lddw as the last slot: no second half.
#guard decode (lddwText.extract 0 8) 0 == none
-- Second slot's other fields are ignored by decode (the verifier checks opc 0).
#guard (decode (bytes [0x18, 0x01, 0, 0, 1, 0, 0, 0, 0x95, 0xff, 0xff, 0xff, 2, 0, 0, 0]) 0).map
    (·.1.imm64) == some 0x0000000200000001

/-! ## Out of range and invalid opcodes -/

#guard decode ByteArray.empty 0 == none
#guard decode (bytes [0x95, 0, 0, 0, 0, 0, 0, 0]) 1 == none
-- A partial trailing slot is not decoded.
#guard decode (bytes [0x95, 0, 0, 0, 0, 0, 0, 0, 0x95, 0, 0, 0]) 1 == none
-- Every byte outside §2.4 decodes to none (143 bytes), with any other fields.
#guard ((List.range 256).filter fun n => (spec.find? (·.1 == n)).isNone).length == 143
#guard (List.range 256).all fun n =>
  (spec.find? (·.1 == n)).isSome ||
    decode (bytes [n, 0x21, 0x10, 0x00, 1, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0]) 0 == none

/-! ## Real bytes from our `.so`

Copied from `llvm-objdump -d program-test/target/bpfel-unknown-none/release/libprogram_test.so`
(the address column is objdump's slot index). The binary has no JMP32 instructions
(objdump opcode histogram: no class-6 opcode occurs), so none is included. -/

-- 536870966: 18 03 00 00 ff ff ff ff 00 00 00 00 ff ff ff 7f   r3 = 0x7fffffffffffffff ll
#guard (decode (bytes [0x18, 0x03, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff,
                       0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0x7f]) 0).map
    (fun (i, n) => (i.opc, i.dst, i.imm64, n)) == some (0x18, 3, 0x7fffffffffffffff, 2)
-- 536870969: 18 03 00 00 00 00 00 00 00 00 00 00 00 00 f0 7f   r3 = 0x7ff0000000000000 ll
#guard (decode (bytes [0x18, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
                       0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xf0, 0x7f]) 0).map
    (fun (i, n) => (i.dst, i.imm64, n)) == some (3, 0x7ff0000000000000, 2)
-- 536870946: 85 00 00 00 ee 5a ef ed   call -0x1210a512   (syscall: src 0, imm = hash)
#guard decode (bytes [0x85, 0x00, 0x00, 0x00, 0xee, 0x5a, 0xef, 0xed]) 0 ==
  some ({ opc := 0x85, dst := 0, src := 0, off := 0, imm := -0x1210a512 }, 1)
-- 536870954: 85 10 00 00 b3 4a 00 00   call 0x4ab3   (internal call: src 1)
#guard decode (bytes [0x85, 0x10, 0x00, 0x00, 0xb3, 0x4a, 0x00, 0x00]) 0 ==
  some ({ opc := 0x85, dst := 0, src := 1, off := 0, imm := 0x4ab3 }, 1)
-- 536871095: 8d 09 00 00 00 00 00 00   callx r0   (objdump prints the src nibble, 0; under the V3 rule the target is dst = 9)
#guard decode (bytes [0x8d, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]) 0 ==
  some ({ opc := 0x8d, dst := 9, src := 0, off := 0, imm := 0 }, 1)
-- 536870915: 2d 35 44 00 00 00 00 00   if r5 > r3 goto +0x44
#guard decode (bytes [0x2d, 0x35, 0x44, 0x00, 0x00, 0x00, 0x00, 0x00]) 0 ==
  some ({ opc := 0x2d, dst := 5, src := 3, off := 0x44, imm := 0 }, 1)
-- 536871947: 1d 34 c9 ff 00 00 00 00   if r4 == r3 goto -0x37
#guard decode (bytes [0x1d, 0x34, 0xc9, 0xff, 0x00, 0x00, 0x00, 0x00]) 0 ==
  some ({ opc := 0x1d, dst := 4, src := 3, off := -0x37, imm := 0 }, 1)
-- 536870972: 05 00 0b 00 00 00 00 00   goto +0xb
#guard decode (bytes [0x05, 0x00, 0x0b, 0x00, 0x00, 0x00, 0x00, 0x00]) 0 ==
  some ({ opc := 0x05, dst := 0, src := 0, off := 0xb, imm := 0 }, 1)
-- 536870922: 07 06 00 00 f8 ff ff ff   r6 += -0x8
#guard decode (bytes [0x07, 0x06, 0x00, 0x00, 0xf8, 0xff, 0xff, 0xff]) 0 ==
  some ({ opc := 0x07, dst := 6, src := 0, off := 0, imm := -8 }, 1)
-- 536870913: 79 23 08 00 00 00 00 00   r3 = *(u64 *)(r2 + 0x8)
#guard decode (bytes [0x79, 0x23, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00]) 0 ==
  some ({ opc := 0x79, dst := 3, src := 2, off := 8, imm := 0 }, 1)
-- 536871458: 61 a3 f4 ff 00 00 00 00   w3 = *(u32 *)(r10 - 0xc)
#guard decode (bytes [0x61, 0xa3, 0xf4, 0xff, 0x00, 0x00, 0x00, 0x00]) 0 ==
  some ({ opc := 0x61, dst := 3, src := 10, off := -0xc, imm := 0 }, 1)
-- 536873285: 73 8a 00 ff 00 00 00 00   *(u8 *)(r10 - 0x100) = w8
#guard decode (bytes [0x73, 0x8a, 0x00, 0xff, 0x00, 0x00, 0x00, 0x00]) 0 ==
  some ({ opc := 0x73, dst := 10, src := 8, off := -0x100, imm := 0 }, 1)
-- 536884648: dc 03 00 00 40 00 00 00   r3 = be64 r3
#guard decode (bytes [0xdc, 0x03, 0x00, 0x00, 0x40, 0x00, 0x00, 0x00]) 0 ==
  some ({ opc := 0xdc, dst := 3, src := 0, off := 0, imm := 64 }, 1)
-- 536871460: c7 03 00 00 20 00 00 00   r3 s>>= 0x20
#guard decode (bytes [0xc7, 0x03, 0x00, 0x00, 0x20, 0x00, 0x00, 0x00]) 0 ==
  some ({ opc := 0xc7, dst := 3, src := 0, off := 0, imm := 0x20 }, 1)
-- 536870984: 95 00 00 00 00 00 00 00   exit
#guard decode (bytes [0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]) 0 ==
  some ({ opc := 0x95, dst := 0, src := 0, off := 0, imm := 0 }, 1)
-- The 12 slots 536870912..536870923 (start of the text), decoded as a sequence.
def textStart : ByteArray := bytes [
  0xb7, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,   -- r0 = 0x0
  0x79, 0x23, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00,   -- r3 = *(u64 *)(r2 + 0x8)
  0xb7, 0x05, 0x00, 0x00, 0x08, 0x00, 0x00, 0x00,   -- r5 = 0x8
  0x2d, 0x35, 0x44, 0x00, 0x00, 0x00, 0x00, 0x00,   -- if r5 > r3 goto +0x44
  0x79, 0x24, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,   -- r4 = *(u64 *)(r2 + 0x0)
  0x79, 0x47, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,   -- r7 = *(u64 *)(r4 + 0x0)
  0xbf, 0x46, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,   -- r6 = r4
  0x07, 0x06, 0x00, 0x00, 0x08, 0x00, 0x00, 0x00,   -- r6 += 0x8
  0x7b, 0x62, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,   -- *(u64 *)(r2 + 0x0) = r6
  0xbf, 0x36, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,   -- r6 = r3
  0x07, 0x06, 0x00, 0x00, 0xf8, 0xff, 0xff, 0xff,   -- r6 += -0x8
  0x7b, 0x62, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00]   -- *(u64 *)(r2 + 0x8) = r6
#guard (List.range 12).map (fun pc => (decode textStart pc).map fun (i, _) =>
    (i.opc.toNat, i.dst.val, i.src.val, i.off.toInt, i.imm.toInt)) ==
  [some (0xb7, 0, 0, 0, 0), some (0x79, 3, 2, 8, 0), some (0xb7, 5, 0, 0, 8),
   some (0x2d, 5, 3, 0x44, 0), some (0x79, 4, 2, 0, 0), some (0x79, 7, 4, 0, 0),
   some (0xbf, 6, 4, 0, 0), some (0x07, 6, 0, 0, 8), some (0x7b, 2, 6, 0, 0),
   some (0xbf, 6, 3, 0, 0), some (0x07, 6, 0, 0, -8), some (0x7b, 2, 6, 8, 0)]

/-! ## `verify` -/

def mk (opc : Nat) (dst src : Fin 16) (off : Int16 := 0) (imm : Int32 := 0)
    (immHi : Int32 := 0) : Insn :=
  { opc := opc.toUInt8, dst, src, off, imm, immHi }

def exit : Insn := mk 0x95 0 0

-- Accepted: every opcode with legal operands (jumps to the final exit), one program.
def legalOperands (opc : Nat) : Insn :=
  let imm : Int32 := match opc with
    | 0x34 | 0x94 | 0x37 | 0x97 => 3
    | 0x64 | 0x74 | 0xc4 | 0x67 | 0x77 | 0xc7 => 5
    | 0xd4 | 0xdc => 32
    | _ => 7
  mk opc 1 2 0 imm 9

-- Jumps have off 0, so they target the following slot (never a 2nd lddw slot, since
-- the jump itself is not an lddw).
def allOpcodes : List Insn := (spec.map fun p => legalOperands p.1) ++ [exit]
#guard verify (assemble allOpcodes)
#guard verify (assemble [exit])
#guard verify textStart == false   -- ends in the middle (jump +0x44 out of code)

-- Program shape.
#guard verify ByteArray.empty == false
#guard verify (assemble [exit] ++ bytes [0, 0, 0, 0]) == false
-- Unknown opcode.
#guard verify (assemble [mk 0x06 0 0, exit]) == false
#guard verify (assemble [mk 0xf7 1 0, exit]) == false
-- lddw: not last; second slot opc 0; jump into its second slot.
#guard verify (exit.toBytes ++ encodeSlot 0x18 1 0 0 1) == false   -- lddw as last slot
#guard verify (assemble [mk 0x18 1 0 0 1 2, exit])
#guard verify (encodeSlot 0x18 1 0 0 1 ++ encodeSlot 0x95 0 0 0 2 ++ exit.toBytes) == false
#guard verify (assemble [mk 0x05 0 0 1, mk 0x18 1 0 0 1 2, exit]) == false
#guard verify (assemble [mk 0x05 0 0 2, mk 0x18 1 0 0 1 2, exit])
-- Registers: src ≤ 10, dst ≤ 9, r10 only as a store's dst.
#guard verify (assemble [mk 0xbf 1 10, exit])
#guard verify (assemble [mk 0xbf 1 11, exit]) == false
#guard verify (assemble [mk 0xbf 10 1, exit]) == false
#guard verify (assemble [mk 0x07 10 0 0 64, exit]) == false   -- no manual frame bump in v3
#guard verify (assemble [mk 0x15 10 0 0 0, exit]) == false    -- jeq r10, ... too
#guard verify (assemble [mk 0xbf 11 1, exit]) == false
#guard verify (assemble [mk 0x7b 10 1 (-8), exit])
#guard verify (assemble [mk 0x7a 10 0 (-8) 5, exit])
#guard verify (assemble [mk 0x79 10 1, exit]) == false        -- loads are not stores
#guard verify (assemble [mk 0x95 0 11]) == false               -- checked on exit too
-- Division / modulo by immediate zero.
#guard [0x34, 0x94, 0x37, 0x97].all fun o => verify (assemble [mk o 1 0 0 0, exit]) == false
#guard [0x3c, 0x9c, 0x3f, 0x9f].all fun o => verify (assemble [mk o 1 2 0 0, exit])
-- Shift ranges.
#guard [0x64, 0x74, 0xc4].all fun o =>
  verify (assemble [mk o 1 0 0 31, exit]) && !verify (assemble [mk o 1 0 0 32, exit]) &&
    !verify (assemble [mk o 1 0 0 (-1), exit])
#guard [0x67, 0x77, 0xc7].all fun o =>
  verify (assemble [mk o 1 0 0 63, exit]) && !verify (assemble [mk o 1 0 0 64, exit]) &&
    !verify (assemble [mk o 1 0 0 (-1), exit])
-- le / be widths.
#guard [0xd4, 0xdc].all fun o =>
  [16, 32, 64].all (fun w => verify (assemble [mk o 1 0 0 w, exit])) &&
    [0, 8, 48, 128].all (fun w => !verify (assemble [mk o 1 0 0 w, exit]))
-- Jump targets: in range, including backwards; not past the end, not before 0.
#guard verify (assemble [mk 0x05 0 0 0, exit])
#guard verify (assemble [exit, mk 0x05 0 0 (-2)])
#guard verify (assemble [mk 0x05 0 0 1, exit]) == false
#guard verify (assemble [mk 0x05 0 0 (-2), exit]) == false
#guard verify (assemble [mk 0x16 1 0 1, exit]) == false        -- jmp32 checked too
#guard verify (assemble [mk 0x16 1 0 0 5, exit])
-- call imm is unchecked; callx needs dst ≤ 9.
#guard verify (assemble [mk 0x85 0 1 0 12345, exit])
#guard verify (assemble [mk 0x8d 9 0, exit])
#guard verify (assemble [mk 0x8d 10 0, exit]) == false

end Sbpf.Test
