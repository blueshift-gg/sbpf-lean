import Sbpf.Chunks
import Sbpf.Triple

/-!
# Text views and the static control-flow graph

Two things the VC generator (`Sbpf/Vcgen.lean`) needs from the bytes of a program,
neither of which is part of its soundness argument.

## Text views: decoding one slot without normalizing the text

The VC generator asks for the instruction at a handful of slots of a text that may be
170 KB long (`Builtins.Generated.text`). Normalizing that `ByteArray` in the kernel is
out of the question, so every decode fact is proved from a `TextView`: the size of the
text and a function giving byte `i`, both cheap for the kernel, with proofs that they
agree with the `ByteArray`. `TextView.decode_eq` rewrites `decode text pc` to
`decodeV size byte pc`, which reads only the bytes of slots `pc` and `pc + 1`; the
decode simproc (`Sbpf/Vcgen.lean`) evaluates that in the kernel with `decide`.

* `TextView.ofChunks`: the chunked texts of `Sbpf/Chunks.lean` (what `xtask extract`
  generates): byte `i` is a shift and a `%` of one `Nat` chunk (GMP in the kernel).
* `TextView.default`: any text, through `byteAt` itself. Fine for the small
  hand-assembled programs of the tests.

## The static CFG

`succs` is the intra-procedural successor relation of one instruction (a call
continues at the next slot, `exit` has none), and `loopHeaders` lists the targets of
the back edges of a depth-first search from a function's entry. These are the cut
points that need an invariant and a variant (`Annot`). The VC generator does not trust
this analysis: a loop header without an annotation just makes the generator unroll
the loop until its fuel runs out, which yields an unprovable (`False`) obligation. So
`loopHeaders` is a helper to find what to annotate (`#eval`), not a proof
obligation.
-/

namespace Sbpf

/-! ## Decoding through a byte function -/

/-- `byteAt` for a text given by its size and a byte function. -/
def byteV (size : Nat) (byte : Nat → UInt8) (i : Nat) : UInt8 :=
  if i < size then byte i else 0

/-- `rawSlot` with the bytes given by a function (the same body). -/
def rawSlotV (byte : Nat → UInt8) (pc : Nat) : Insn :=
  let b := fun k => byte (8 * pc + k)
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

/-- `decode` with the text given by its size and a byte function (the same body). -/
def decodeV (size : Nat) (byte : Nat → UInt8) (pc : Nat) : Option (Insn × Nat) :=
  let b := byteV size byte
  if 8 * pc + 8 ≤ size then
    let i := rawSlotV b pc
    if !isValidOpcode i.opc then none
    else if isWide i.opc then
      if 8 * (pc + 1) + 8 ≤ size then
        some ({ i with immHi := (rawSlotV b (pc + 1)).imm }, 2)
      else none
    else some (i, 1)
  else none

theorem rawSlot_eq_rawSlotV (text : ByteArray) (pc : Nat) :
    rawSlot text pc = rawSlotV (byteAt text) pc := rfl

/-- A kernel-friendly description of a text: its size and its bytes. -/
class TextView (text : ByteArray) where
  size : Nat
  byte : Nat → UInt8
  size_eq : text.size = size
  byte_eq : ∀ i, i < size → byteAt text i = byte i

theorem TextView.byteAt_eq (text : ByteArray) [v : TextView text] :
    byteAt text = byteV v.size v.byte := by
  funext i
  unfold byteV
  by_cases h : i < v.size
  · rw [ite_eq_left h, v.byte_eq i h]
  · rw [ite_eq_right h]
    unfold byteAt
    rw [dite_eq_right (by rw [v.size_eq]; exact h)]

theorem TextView.decode_eq (text : ByteArray) [v : TextView text] (pc : Nat) :
    decode text pc = decodeV v.size v.byte pc := by
  unfold decode decodeV
  simp only [rawSlot_eq_rawSlotV, TextView.byteAt_eq, v.size_eq]

/-- Any text, read through `byteAt` (the kernel then normalizes the text: only for
small texts). -/
instance (priority := low) TextView.default (text : ByteArray) : TextView text :=
  ⟨text.size, byteAt text, rfl, fun _ _ => rfl⟩

/-- A chunked text (`Sbpf/Chunks.lean`). -/
instance TextView.ofChunks (cs : Array Nat) (c size : Nat) : TextView (ofChunks cs c size) where
  size := size
  byte i := natByte (cs.getD (i / c) 0) (i % c)
  size_eq := size_ofChunks cs c size
  byte_eq i h := by rw [byteAt_ofChunks, ite_eq_left h]

/-! ## Kernel-friendly hand-assembled programs

`assemble` builds a `ByteArray` with `ByteArray.append`, which the kernel can only
evaluate very slowly (it reaches every decode fact of a test through
`TextView.default`). `Program.ofInsns` encodes the same bytes into a single `Nat`
chunk instead, so decode facts go through `TextView.ofChunks`. -/

/-- The bytes of one slot, as `encodeSlot` lays them out. -/
def slotBytes (opc : UInt8) (dst src : Fin 16) (off : Int16) (imm : Int32) : List UInt8 :=
  let o := off.toUInt16
  let m := imm.toUInt32
  [opc, (dst.val + 16 * src.val).toUInt8, o.toUInt8, (o >>> 8).toUInt8,
   m.toUInt8, (m >>> 8).toUInt8, (m >>> 16).toUInt8, (m >>> 24).toUInt8]

/-- The bytes of an instruction, as `Insn.toBytes` lays them out. -/
def Insn.byteList (i : Insn) : List UInt8 :=
  let s := slotBytes i.opc i.dst i.src i.off i.imm
  if i.isWide then s ++ slotBytes 0 0 0 0 i.immHi else s

/-- The little-endian `Nat` of a byte list. -/
def bytesNat : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * bytesNat bs

/-- The program whose text is the instructions `is` (the bytes of `assemble is`), as one
`Nat` chunk. -/
def Program.ofInsns (is : List Insn) : Program :=
  let bs := is.flatMap Insn.byteList
  { text := ofChunks #[bytesNat bs] bs.length bs.length }

/-! ## Static successors -/

/-- The intra-procedural successors of the instruction `i` (of `k` slots) at slot
`pc`: both targets of a conditional jump, the next slot after a call or syscall,
nothing after `exit`. -/
def succs (pc : Nat) (i : Insn) (k : Nat) : List Nat :=
  let jt := ((pc : Int) + 1 + i.off.toInt).toNat
  match opcCls i.opc with
  | .jmp =>
    if i.opc = 0x95 then []
    else if i.opc = 0x85 || i.opc = 0x8d then [pc + 1]
    else if i.opc = 0x05 then [jt]
    else [pc + 1, jt]
  | .jmp32 => [pc + 1, jt]
  | _ => [pc + k]

/-- Depth-first search from `pc`: the slots visited (`seen`) and the targets of back
edges (edges to a slot on the current DFS stack). Runs only under `#eval`. -/
partial def dfs (text : ByteArray) (stack : List Nat) (pc : Nat)
    (acc : List Nat × List Nat) : List Nat × List Nat :=
  let (seen, heads) := acc
  if stack.contains pc then (seen, if heads.contains pc then heads else pc :: heads)
  else if seen.contains pc then acc
  else
    match decode text pc with
    | none => (pc :: seen, heads)
    | some (i, k) =>
      (succs pc i k).foldl (fun acc t => dfs text (pc :: stack) t acc) (pc :: seen, heads)

/-- The slots of the function at `entry` (as far as a DFS reaches without entering
calls). -/
def funSlots (p : Program) (entry : Nat) : List Nat :=
  ((dfs p.text [] entry ([], [])).1).reverse

/-- The loop headers of the function at `entry`: the targets of back edges. Each one
needs a cut point (`Annot.cuts`) with an invariant and a variant. -/
def loopHeaders (p : Program) (entry : Nat) : List Nat :=
  (dfs p.text [] entry ([], [])).2.reverse

end Sbpf
