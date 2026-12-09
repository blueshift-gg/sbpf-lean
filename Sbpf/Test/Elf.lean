import Sbpf.Elf
import Sbpf.Test.Semantics

/-!
# The v3 loader and verifier on hand-built ELFs

`mk` builds what `conformance/src/elf.rs` builds (a 64-byte header with `e_flags = 3`,
an optional `PF_R` header at vaddr 0, the `PF_X` header at `0x1_0000_0000`, the
segments back to back); the checks pin each rejection's error kind and the accepted
layout. The differential test (`conformance/src/elf_load.rs`) compares the same loader
against `Executable::load` + `RequisiteVerifier` on generated and mutated ELFs.
-/

namespace Sbpf.Test.ElfT

open Sbpf Sbpf.Elf Sbpf.Test

def le (n : Nat) (w : Nat) : List UInt8 := (List.range w).map fun k => (n / 2 ^ (8 * k)).toUInt8

def phdr (flags off vaddr size : Nat) : List UInt8 :=
  le 1 4 ++ le flags 4 ++ le off 8 ++ le vaddr 8 ++ le vaddr 8 ++ le size 8 ++ le size 8 ++ le 0 8

/-- An ELF with `text`, `rodata` and the entry at slot `entry`. -/
def mk (text rodata : ByteArray) (entry : Nat) : ByteArray :=
  let phnum := if rodata.size == 0 then 1 else 2
  let start := 64 + 56 * phnum
  let hdr : List UInt8 :=
    [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] ++ le 3 2 ++ le 247 2 ++
    le 1 4 ++ le (0x100000000 + 8 * entry) 8 ++ le 64 8 ++ le 0 8 ++ le 3 4 ++ le 64 2 ++
    le 56 2 ++ le phnum 2 ++ le 0 6
  let phs := (if rodata.size == 0 then [] else phdr 4 start 0 rodata.size) ++
    phdr 1 (start + rodata.size) 0x100000000 text.size
  ⟨(hdr ++ phs).toArray⟩ ++ rodata ++ text

/-- Overwrite `n` bytes at `o` with `v`. -/
def poke (b : ByteArray) (o n v : Nat) : ByteArray :=
  (List.range n).foldl (fun b k => b.set! (o + k) (v / 2 ^ (8 * k)).toUInt8) b

def err (b : ByteArray) : String :=
  match loadElf b with
  | .ok _ => "ok"
  | .error e => e.toString

def mov0 : Insn := I 0xb7 0 0 0 7
def prog2 : ByteArray := assemble [mov0, exitI]
def ro16 : ByteArray := ⟨#[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]⟩

-- accepted: text, vaddr, rodata and its host offset, entry
#guard match loadElf (mk prog2 .empty 1) with
  | .ok (p, ro, e) => p.text.toList == prog2.toList && p.vaddr == 0x100000000 &&
      ro.bytes.size == 0 && ro.region.start == 0 && e == 1
  | .error _ => false
#guard match loadElf (mk prog2 ro16 0) with
  | .ok (p, ro, e) => p.text.toList == prog2.toList && ro.bytes.toList == ro16.toList &&
      ro.region.hostOff == 176 % 16 && !ro.region.writable && e == 0
  | .error _ => false

-- version and size
#guard err (ByteArray.mk (Array.replicate 51 0)) == "load: ValueOutOfBounds"
#guard err (poke (ByteArray.mk (Array.replicate 52 0)) 48 4 3) == "load: ValueOutOfBounds"
#guard err (poke (mk prog2 .empty 0) 48 4 4) == "load: UnsupportedSBPFVersion"
#guard err (poke (mk prog2 .empty 0) 48 4 0) == "lenient: V0"
-- file header
#guard err (poke (mk prog2 .empty 0) 7 1 3) == "load: FailedToParse(\"invalid file header\")"
#guard err (poke (mk prog2 .empty 0) 18 2 0) == "load: FailedToParse(\"invalid file header\")"
#guard err (poke (mk prog2 .empty 0) 56 2 2) == "load: FailedToParse(\"invalid file header\")"
-- e_type, e_shoff, e_shnum are not checked
#guard err (poke (poke (mk prog2 .empty 0) 16 2 7) 40 8 12345) == "ok"
-- a PF_R first header needs a second one
#guard err (poke (mk prog2 .empty 0) 68 4 4) == "load: FailedToParse(\"invalid file header\")"
-- program headers
#guard err (poke (mk prog2 .empty 0) 64 4 2) == "load: InvalidProgramHeader"
#guard err (poke (mk prog2 .empty 0) 72 8 128) == "load: InvalidProgramHeader"
#guard err (poke (mk prog2 .empty 0) 104 8 24) == "load: InvalidProgramHeader"
-- entry: in the segment and aligned
#guard err (mk prog2 .empty 2) == "load: FailedToParse(\"invalid file header\")"
#guard err (poke (mk prog2 .empty 0) 24 8 0x100000004) == "load: FailedToParse(\"invalid file header\")"
-- verifier
#guard err (mk (assemble [exitI, I 0xb7 10 0 0 1]) .empty 0) == "verify: CannotWriteR10(1)"
#guard err (mk (assemble [I 0x05 0 0 5 0]) .empty 0) == "verify: JumpOutOfCode(6, 0)"
#guard err (mk (assemble [I 0x05 0 0 (-2) 0]) .empty 0) == "verify: JumpOutOfCode(18446744073709551615, 0)"
#guard err (mk (assemble [I 0x05 0 0 1 0, lddw 1 5, exitI]) .empty 0) == "verify: JumpToMiddleOfLDDW(2, 0)"
#guard err (mk (exitI.toBytes ++ encodeSlot 0x18 1 0 0 0) .empty 0) == "verify: LDDWCannotBeLast"
#guard err (mk (encodeSlot 0x18 1 0 0 0 ++ exitI.toBytes) .empty 0) == "verify: IncompleteLDDW(0)"
#guard err (mk (assemble [I 0x67 1 0 0 (-1)]) .empty 0) == "verify: ShiftWithOverflow(18446744073709551615, 64, 0)"
#guard err (mk (assemble [I 0x37 1 0 0 0]) .empty 0) == "verify: DivisionByZero(0)"
#guard err (mk (assemble [I 0xd4 1 0 0 8]) .empty 0) == "verify: UnsupportedLEBEArgument(0)"
#guard err (mk (assemble [I 0x8d 10 0 0 0]) .empty 0) == "verify: InvalidRegister(0)"
#guard err (mk (assemble [I 0xbf 1 11 0 0]) .empty 0) == "verify: InvalidSourceRegister(0)"
#guard err (mk (assemble [I 0xbf 11 1 0 0]) .empty 0) == "verify: InvalidDestinationRegister(0)"
#guard err (mk (assemble [I 0x06 1 1 0 0]) .empty 0) == "verify: UnknownOpCode(6, 0)"
-- an lddw's register errors name its second slot
#guard err (mk (assemble [exitI, lddw 11 5, exitI]) .empty 0) == "verify: InvalidDestinationRegister(2)"
-- no call-target check and no last-instruction rule
#guard err (mk (assemble [I 0x85 0 1 0 1000, mov0]) .empty 0) == "ok"

-- the initial state runs: `r0 = 7` from the loaded ELF
#guard match loadElf (mk prog2 ro16 0) with
  | .ok exe =>
    let s := initState exe [] 100
    match run exe.1 10 s with
    | .exit s' => s'.regs 0 == 7 && s'.cu == 98
    | _ => false
  | .error _ => false

end Sbpf.Test.ElfT
