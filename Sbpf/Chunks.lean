import Sbpf.Decode

/-!
# Large byte strings as chunked `Nat` literals

`xtask extract` writes the ~170 KB text of the harness `.so` into
`Builtins/Generated/Program.lean`. A `ByteArray` literal (`⟨#[0x18, …]⟩`) of that size
is slow to elaborate, and the kernel can only reach byte `i` of it by walking `i` list
cells. One `Nat` literal of the whole text is kernel-friendly (GMP shifts) but parsing
a 344 000-digit literal is quadratic (about 40 s). So the text is an array of `Nat`
chunks of `c` bytes each, little-endian, and `ofChunks` turns them into the
`ByteArray` the model runs.

`byteAt_ofChunks` gives byte `i` directly in terms of one chunk, so a proof that
needs the instruction at some slot rewrites with it and evaluates a shift and a `%` of
one small `Nat` literal, never the whole `ByteArray`.
-/

namespace Sbpf

/-- Byte `j` of `n` (little-endian). -/
def natByte (n j : Nat) : UInt8 := ((n >>> (8 * j)) % 256).toUInt8

/-- The `size` bytes whose byte `i` is byte `i % c` of chunk `i / c` (missing chunks
read as `0`). -/
def ofChunks (cs : Array Nat) (c size : Nat) : ByteArray :=
  ⟨Array.ofFn (n := size) fun i => natByte (cs.getD (i.val / c) 0) (i.val % c)⟩

theorem size_ofChunks (cs : Array Nat) (c size : Nat) : (ofChunks cs c size).size = size := by
  simp [ofChunks, ByteArray.size]

theorem byteAt_ofChunks (cs : Array Nat) (c size i : Nat) :
    byteAt (ofChunks cs c size) i =
      if i < size then natByte (cs.getD (i / c) 0) (i % c) else 0 := by
  unfold byteAt
  by_cases h : i < size
  · have h' : i < (ofChunks cs c size).size := by rw [size_ofChunks]; exact h
    simp only [h, h', ↓reduceDIte, ↓reduceIte]
    simp [ofChunks, ByteArray.getElem_eq_getElem_data]
  · have h' : ¬ i < (ofChunks cs c size).size := by rw [size_ofChunks]; exact h
    simp only [h, h', ↓reduceDIte, ↓reduceIte]

end Sbpf
