/-!
# sBPF v3 instruction set

The instruction format and the opcode set of sBPF v3 as run by `solana-sbpf` 0.23.0.
The normative reference is
`docs/sbpf-v3-semantics.md` (the "note"); §2 there is
the spec for this file, and it cites `sbpf/ebpf.rs` and `sbpf/verifier.rs`.

## Representation

`Insn` is the raw image of one 8-byte slot (note §2.1, sbpf/ebpf.rs:675-684):

```
byte 0      opc
byte 1      dst = low nibble, src = high nibble
bytes 2..3  off  (i16, little-endian)
bytes 4..7  imm  (i32, little-endian)
```

`imm` is kept as the 32-bit value. The VM sign-extends it to `i64` at fetch; each
opcode's semantics (`Sbpf/Semantics.lean`) decides whether it then uses it as `u32`, `i32` or the
sign-extended `u64`.

## `lddw` (the only wide instruction)

`lddw` (0x18) spans two slots. **Choice:** `Insn` carries the second slot's `imm` in a
separate field `immHi : Int32` (default `0`, and always `0` for one-slot
instructions), and `Insn.imm64` combines the halves exactly like
`augment_lddw_unchecked` (sbpf/ebpf.rs:687-690):
`imm64 = zext(imm as u32) | (immHi as u32 as u64) << 32`. Keeping both halves keeps
`Insn` a faithful image of the bytes (other fields of the second slot are ignored by
the VM and are not stored).

## Register validity

`dst : Fin 16` and `src : Fin 16` are the raw nibbles. The decoder does **not** check
that they are ≤ 10, nor that `r10` is only written by stores, nor `callx`'s register
range. Those are verifier rules (sbpf/verifier.rs:166-184, 214-229), mirrored by
`Sbpf.verify` in `Sbpf/Decode.lean`. The semantics (`Sbpf/Semantics.lean`) may assume a program that
passed `verify`.
-/

namespace Sbpf

/-- One decoded instruction. See the module doc for the field meanings and for
`immHi` (`lddw` only). -/
structure Insn where
  opc : UInt8
  dst : Fin 16
  src : Fin 16
  off : Int16
  imm : Int32
  /-- `imm` of the second slot of `lddw`; `0` for every other instruction. -/
  immHi : Int32 := 0
  deriving DecidableEq, Repr, Inhabited

/-- Opcode class: the low 3 bits of `opc` (note §2.3, sbpf/ebpf.rs:58-74). In v3,
class 6 is JMP32 (it is PQR only in v2). -/
inductive Cls where
  | ld | ldx | st | stx | alu32 | jmp | jmp32 | alu64
  deriving DecidableEq, Repr, Inhabited

/-- Class of an opcode byte. -/
def opcCls (opc : UInt8) : Cls :=
  match (opc &&& 7).toNat with
  | 0 => .ld
  | 1 => .ldx
  | 2 => .st
  | 3 => .stx
  | 4 => .alu32
  | 5 => .jmp
  | 6 => .jmp32
  | _ => .alu64

/-- Class of an instruction. -/
def Insn.cls (i : Insn) : Cls := opcCls i.opc

/-- Does this opcode occupy two slots? Only `lddw` (0x18) does in v3. -/
def isWide (opc : UInt8) : Bool := opc == 0x18

/-- Does this instruction occupy two slots? -/
def Insn.isWide (i : Insn) : Bool := Sbpf.isWide i.opc

/-- Number of slots the instruction occupies (1, or 2 for `lddw`). -/
def Insn.slots (i : Insn) : Nat := if i.isWide then 2 else 1

/-- The 64-bit immediate of `lddw`: `zext(imm as u32) | (immHi as u32 as u64) << 32`
(sbpf/ebpf.rs:687-690). -/
def Insn.imm64 (i : Insn) : UInt64 :=
  i.imm.toUInt32.toUInt64 ||| (i.immHi.toUInt32.toUInt64 <<< 32)

/-- The mnemonic of every opcode the v3 verifier accepts (note §2.4,
sbpf/verifier.rs:231-407), `none` for every other byte. The `_imm`/`_reg` suffix is the
source bit (0x08). This table **is** the v3 opcode set: `isValidOpcode` and `decode`
use it. 113 opcodes. -/
def mnemonic (opc : UInt8) : Option String :=
  match opc.toNat with
  -- LD (class 0)
  | 0x18 => some "lddw"
  -- LDX (class 1)
  | 0x61 => some "ldxw"
  | 0x69 => some "ldxh"
  | 0x71 => some "ldxb"
  | 0x79 => some "ldxdw"
  -- ST (class 2)
  | 0x62 => some "stw"
  | 0x6a => some "sth"
  | 0x72 => some "stb"
  | 0x7a => some "stdw"
  -- STX (class 3)
  | 0x63 => some "stxw"
  | 0x6b => some "stxh"
  | 0x73 => some "stxb"
  | 0x7b => some "stxdw"
  -- ALU32 (class 4)
  | 0x04 => some "add32_imm"
  | 0x0c => some "add32_reg"
  | 0x14 => some "sub32_imm"
  | 0x1c => some "sub32_reg"
  | 0x24 => some "mul32_imm"
  | 0x2c => some "mul32_reg"
  | 0x34 => some "div32_imm"
  | 0x3c => some "div32_reg"
  | 0x44 => some "or32_imm"
  | 0x4c => some "or32_reg"
  | 0x54 => some "and32_imm"
  | 0x5c => some "and32_reg"
  | 0x64 => some "lsh32_imm"
  | 0x6c => some "lsh32_reg"
  | 0x74 => some "rsh32_imm"
  | 0x7c => some "rsh32_reg"
  | 0x84 => some "neg32"
  | 0x94 => some "mod32_imm"
  | 0x9c => some "mod32_reg"
  | 0xa4 => some "xor32_imm"
  | 0xac => some "xor32_reg"
  | 0xb4 => some "mov32_imm"
  | 0xbc => some "mov32_reg"
  | 0xc4 => some "arsh32_imm"
  | 0xcc => some "arsh32_reg"
  | 0xd4 => some "le"
  | 0xdc => some "be"
  -- ALU64 (class 7)
  | 0x07 => some "add64_imm"
  | 0x0f => some "add64_reg"
  | 0x17 => some "sub64_imm"
  | 0x1f => some "sub64_reg"
  | 0x27 => some "mul64_imm"
  | 0x2f => some "mul64_reg"
  | 0x37 => some "div64_imm"
  | 0x3f => some "div64_reg"
  | 0x47 => some "or64_imm"
  | 0x4f => some "or64_reg"
  | 0x57 => some "and64_imm"
  | 0x5f => some "and64_reg"
  | 0x67 => some "lsh64_imm"
  | 0x6f => some "lsh64_reg"
  | 0x77 => some "rsh64_imm"
  | 0x7f => some "rsh64_reg"
  | 0x87 => some "neg64"
  | 0x97 => some "mod64_imm"
  | 0x9f => some "mod64_reg"
  | 0xa7 => some "xor64_imm"
  | 0xaf => some "xor64_reg"
  | 0xb7 => some "mov64_imm"
  | 0xbf => some "mov64_reg"
  | 0xc7 => some "arsh64_imm"
  | 0xcf => some "arsh64_reg"
  -- JMP32 (class 6)
  | 0x16 => some "jeq32_imm"
  | 0x1e => some "jeq32_reg"
  | 0x26 => some "jgt32_imm"
  | 0x2e => some "jgt32_reg"
  | 0x36 => some "jge32_imm"
  | 0x3e => some "jge32_reg"
  | 0x46 => some "jset32_imm"
  | 0x4e => some "jset32_reg"
  | 0x56 => some "jne32_imm"
  | 0x5e => some "jne32_reg"
  | 0x66 => some "jsgt32_imm"
  | 0x6e => some "jsgt32_reg"
  | 0x76 => some "jsge32_imm"
  | 0x7e => some "jsge32_reg"
  | 0xa6 => some "jlt32_imm"
  | 0xae => some "jlt32_reg"
  | 0xb6 => some "jle32_imm"
  | 0xbe => some "jle32_reg"
  | 0xc6 => some "jslt32_imm"
  | 0xce => some "jslt32_reg"
  | 0xd6 => some "jsle32_imm"
  | 0xde => some "jsle32_reg"
  -- JMP (class 5)
  | 0x05 => some "ja"
  | 0x15 => some "jeq_imm"
  | 0x1d => some "jeq_reg"
  | 0x25 => some "jgt_imm"
  | 0x2d => some "jgt_reg"
  | 0x35 => some "jge_imm"
  | 0x3d => some "jge_reg"
  | 0x45 => some "jset_imm"
  | 0x4d => some "jset_reg"
  | 0x55 => some "jne_imm"
  | 0x5d => some "jne_reg"
  | 0x65 => some "jsgt_imm"
  | 0x6d => some "jsgt_reg"
  | 0x75 => some "jsge_imm"
  | 0x7d => some "jsge_reg"
  | 0xa5 => some "jlt_imm"
  | 0xad => some "jlt_reg"
  | 0xb5 => some "jle_imm"
  | 0xbd => some "jle_reg"
  | 0xc5 => some "jslt_imm"
  | 0xcd => some "jslt_reg"
  | 0xd5 => some "jsle_imm"
  | 0xdd => some "jsle_reg"
  | 0x85 => some "call"
  | 0x8d => some "callx"
  | 0x95 => some "exit"
  | _ => none

/-- Is `opc` in the v3 opcode set (note §2.4)? -/
def isValidOpcode (opc : UInt8) : Bool := (mnemonic opc).isSome

/-- Store opcodes (`st*`, `stx*`): the only ones that may name `r10` as `dst`
(sbpf/verifier.rs:166-184). -/
def isStore (opc : UInt8) : Bool :=
  let c := opcCls opc
  isValidOpcode opc && (c == .st || c == .stx)

/-- Conditional and unconditional jumps (class 5 except `call`/`callx`/`exit`, and all
of class 6). These get the verifier's jump-target check. -/
def isJump (opc : UInt8) : Bool :=
  isValidOpcode opc &&
    (opcCls opc == .jmp32 || (opcCls opc == .jmp && opc != 0x85 && opc != 0x8d && opc != 0x95))

end Sbpf
