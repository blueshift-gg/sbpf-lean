import Sbpf.VcgenTac

/-!
# Tests of the VC generator

(a) a straight-line program with an empty `Annot`; (b) a counting loop with an
invariant and a variant; (c) no vacuity: a wrong post for (a) and a wrong invariant
for (b) make `vcgen_tac` fail; (d) a call to a separately verified callee through
`Annot.calls`; (e) a 26-instruction snippet of compiled code; (f) a syscall (`sol_memset_`).
-/

namespace Sbpf.Test.Vcgen

open Sbpf

/-! ## (a) Straight line -/

/-- `r0 = r1; r0 += r2; r0 <<= 1; exit`. -/
def sl : Program :=
  Program.ofInsns
      [{ opc := 0xbf, dst := 0, src := 1, off := 0, imm := 0 },
       { opc := 0x0f, dst := 0, src := 2, off := 0, imm := 0 },
       { opc := 0x67, dst := 0, src := 0, off := 0, imm := 1 },
       { opc := 0x95, dst := 0, src := 0, off := 0, imm := 0 }]

def slSpec : Spec where
  pre _ := True
  post s s' := s'.regs 0 = (s.regs 1 + s.regs 2) <<< 1
  writes _ _ := False
  cuBound _ := 4

theorem sl_ok : Satisfies sl 0 slSpec := by
  vcgen_tac [slSpec]

/-! ## (b) A counting loop -/

/-- `r0 = 0; while r0 < r1 { r0 += 1 }; exit`:
```
0: r0 = 0
1: if r0 >= r1 goto 4
2: r0 += 1
3: goto 1
4: exit
```
-/
def cnt : Program :=
  Program.ofInsns
      [{ opc := 0xb7, dst := 0, src := 0, off := 0, imm := 0 },
       { opc := 0x3d, dst := 0, src := 1, off := 2, imm := 0 },
       { opc := 0x07, dst := 0, src := 0, off := 0, imm := 1 },
       { opc := 0x05, dst := 0, src := 0, off := -3, imm := 0 },
       { opc := 0x95, dst := 0, src := 0, off := 0, imm := 0 }]

/-- Returns `r1`, in `3 r1 + 3` CUs. -/
def cntSpec : Spec where
  pre _ := True
  post s s' := s'.regs 0 = s.regs 1
  writes _ _ := False
  cuBound s := 3 * (s.regs 1).toNat + 3

/-- The loop header 1: `r0 ≤ r1`, `r1` unchanged. The variant: 3 CUs per iteration
left, plus 2 for the final test and the `exit`. -/
def cntAnnot : Annot cnt where
  cuts := [1]
  inv | 1 => some fun s0 s => s.regs 1 = s0.regs 1 ∧ s.regs 0 ≤ s.regs 1
      | _ => none
  variant | 1 => some fun _ s => 3 * (s.regs 1 - s.regs 0).toNat + 2
          | _ => none

theorem cnt_ok : Satisfies cnt 0 cntSpec := by
  vcgen_tac (a := cntAnnot) [cntSpec, cntAnnot]

/-! ## (c) No vacuity

The same programs with a wrong post, a too-small CU bound, a wrong invariant and a
wrong variant: `vcgen_tac` must fail on each. -/

/-- (a) with `<<< 2` instead of `<<< 1`. -/
def slWrongPost : Spec := { slSpec with post := fun s s' => s'.regs 0 = (s.regs 1 + s.regs 2) <<< 2 }

/-- (a) with 3 CUs for 4 instructions. -/
def slWrongCu : Spec := { slSpec with cuBound := fun _ => 3 }

example : True := by
  fail_if_success
    have _h : Satisfies sl 0 slWrongPost := by
      vcgen_tac [slWrongPost, slSpec]
  fail_if_success
    have _h : Satisfies sl 0 slWrongCu := by
      vcgen_tac [slWrongCu, slSpec]
  trivial

/-- (b) with an invariant that forgets `r1 = s0.r1`: the post at the `exit` no longer
follows. -/
def cntWrongInv : Annot cnt :=
  { cntAnnot with
    inv := fun | 1 => some (fun _ s => s.regs 0 ≤ s.regs 1) | _ => none }

/-- (b) with a variant that pays 2 CUs per iteration instead of 3. -/
def cntWrongVar : Annot cnt :=
  { cntAnnot with
    variant := fun | 1 => some (fun _ s => 2 * (s.regs 1 - s.regs 0).toNat + 2) | _ => none }

/-- (b) with the cut point's variant forgotten: `vcgen_tac` stops at the
`CutsAnnotated` check with a message naming it. -/
def cntNoVar : Annot cnt := { cntAnnot with variant := fun _ => none }

example : True := by
  fail_if_success
    have _h : Satisfies cnt 0 cntSpec := by
      vcgen_tac (a := cntNoVar) [cntSpec, cntNoVar, cntAnnot]
  trivial

/-- (b) without the loop annotation: the loop is unrolled until the fuel runs out. -/
def cntNoCut : Annot cnt := { fuel := 40 }

example : True := by
  fail_if_success
    have _h : Satisfies cnt 0 cntSpec := by
      vcgen_tac (a := cntWrongInv) [cntSpec, cntWrongInv, cntAnnot]
  fail_if_success
    have _h : Satisfies cnt 0 cntSpec := by
      vcgen_tac (a := cntWrongVar) [cntSpec, cntWrongVar, cntAnnot]
  fail_if_success
    have _h : Satisfies cnt 0 cntSpec := by
      vcgen_tac (a := cntNoCut) [cntSpec, cntNoCut]
  trivial

/-! ## (d) A call through a summary

```
0: call +2      -- the callee at 3
1: r0 += 1
2: exit
3: r0 = 5       -- callee: r0 = r1 + 5
4: r0 += r1
5: exit
```
The callee is verified on its own; the caller's proof uses only its spec. -/

def two : Program :=
  Program.ofInsns
      [{ opc := 0x85, dst := 0, src := 1, off := 0, imm := 2 },
       { opc := 0x07, dst := 0, src := 0, off := 0, imm := 1 },
       { opc := 0x95, dst := 0, src := 0, off := 0, imm := 0 },
       { opc := 0xb7, dst := 0, src := 0, off := 0, imm := 5 },
       { opc := 0x0f, dst := 0, src := 1, off := 0, imm := 0 },
       { opc := 0x95, dst := 0, src := 0, off := 0, imm := 0 }]

def add5Spec : Spec where
  pre _ := True
  post s s' := s'.regs 0 = s.regs 1 + 5
  writes _ _ := False
  cuBound _ := 3

theorem callee_ok : Satisfies two 3 add5Spec := by
  vcgen_tac [add5Spec]

/-- The caller: room for one more frame, and an `r10` that does not wrap. -/
def callerSpec : Spec where
  pre s := s.frames.length + 1 < maxCallDepth ∧ (s.regs 10).toNat + stackFrameSize < 2 ^ 64
  post s s' := s'.regs 0 = s.regs 1 + 6
  writes _ _ := False
  cuBound _ := 6

def callerAnnot : Annot two where
  calls | 0 => some ⟨3, add5Spec, callee_ok⟩
        | _ => none

theorem caller_ok : Satisfies two 0 callerSpec := by
  vcgen_tac (a := callerAnnot) [callerSpec, callerAnnot, add5Spec]

/-- A real call entry (one frame, `r10` at its base, the v3 regions) with 6 CUs. -/
def entry1 : State :=
  { regs := fun r => if r.val = 10 then mmStackStart + BitVec.ofNat 64 (2 * stackFrameSize) else 0,
    pc := 0, mem := fun _ => 0,
    frames := [{ retPc := 0, savedRegs := fun _ => 0, savedFp := mmStackStart + 4096 }], cu := 6,
    regions := v3Regions 48 }

/-- The caller with the non-vacuity checks, through `vcgen_verified'`. -/
theorem caller_verified : Verified two 0 callerSpec :=
  vcgen_verified' (a := callerAnnot) (by vcgen_discharge [callerSpec, callerAnnot, add5Spec])
    ⟨entry1, ⟨by simp [entry1], by simp [entry1, maxCallDepth], rfl, 48, by simp [ValidInputLen], rfl⟩,
      rfl, by unfold callerSpec; decide, by decide⟩
    (fun _ _ => rfl)

/-! ## (e) A snippet of compiled code

26 instructions of LLVM output, taken from the harness wrapper of a float comparison
in solana-compiler-builtins (after its `sol_remaining_compute_units` call): it decodes
how the comparison came out and, on success, stores the CU delta in a stack slot. Two
`lddw`, two 8-byte loads and an 8-byte store to the stack, and six branches. One
instruction is changed: the `sol_set_return_data` syscall at local 23 is replaced by
`ja +0`, because a function that sets return data is outside the ABI `Satisfies`
proves (`AbiOk` keeps the return data).

```
 0: r1 = r0                       14: r3 = *(u64 *)(r10 - 40)
 1: r2 = *(u64 *)(r10 - 16)       15: r0 = 0
 2: r9 &= 255                     16: if r2 != r3 goto 25
 3: if r9 == 0 goto 14            17: r6 -= r1
 4: r0 = 0                        18: r6 += -102
 5: if r9 == 2 goto 17            19: *(u64 *)(r10 - 8) = r6
 6: if r9 != 1 goto 25            20: r1 = r10
 7: r3 = 0x7fffffffffffffff ll    21: r1 += -8
 9: r2 &= r3                      22: r2 = 8
10: r3 = 0x7ff0000000000000 ll    23: ja +0   (was: call sol_set_return_data)
12: if r2 > r3 goto 17            24: r0 = 1
13: goto 25                       25: exit
```
-/

/-- The 26 slots, little-endian, as one chunk (208 bytes). -/
def snip : Program :=
  { text := ofChunks #[0x9500000001000000b7000000000000000500000008000002b7fffffff800000107000000000000a1bf00000000fff86a7bffffff9a00000607000000000000161f000000000008325d00000000000000b700000000ffd8a37900000000000b0005000000000004322d7ff00000000000000000000000000318000000000000325f7fffffff00000000ffffffff00000318000000010012095500000002000b091500000000000000b700000000000a0915000000ff0000095700000000fff0a27900000000000001bf] 208 208 }

/-- The stack slots at `r10 - 16` and `r10 - 40`, and the selector in `r9`. -/
def snipOk (s : State) : Prop :=
  let a := readLE s.mem (s.regs 10 + BitVec.ofInt 64 (-16)) 8
  let b := readLE s.mem (s.regs 10 + BitVec.ofInt 64 (-40)) 8
  let sel := s.regs 9 &&& 255
  (sel = 0 ∧ a = b) ∨ sel = 2 ∨
    (sel = 1 ∧ 0x7ff0000000000000#64 < (a &&& 0x7fffffffffffffff#64))

/-- Returns 1 iff `snipOk`, and then stores `r6 - r0 - 102` at `r10 - 8`. Uses the
v3 region table and a frame pointer inside the stack. At most 20 CUs. -/
def snipSpec : Spec where
  pre s := (∃ n, s.regions = v3Regions n) ∧
    0x200000000 + 64 ≤ (s.regs 10).toNat ∧ (s.regs 10).toNat ≤ 0x200000000 + 0x40000
  post s s' :=
    (snipOk s → s'.regs 0 = 1 ∧
      readLE s'.mem (s.regs 10 + BitVec.ofInt 64 (-8)) 8 = s.regs 6 - s.regs 0 - 102) ∧
    (¬ snipOk s → s'.regs 0 = 0)
  writes _ _ := False
  cuBound _ := 20

theorem snip_ok : Satisfies snip 0 snipSpec := by
  vcgen_tac [snipSpec, snipOk]

/-- No vacuity for (e): an off-by-one stored value, the success cases swapped for the
`sel = 1` test, and a CU bound one short of the longest path. -/
def snipWrongMem : Spec :=
  { snipSpec with
    post := fun s s' => snipOk s → readLE s'.mem (s.regs 10 + BitVec.ofInt 64 (-8)) 8 =
      s.regs 6 - s.regs 0 - 101 }

def snipOkWrong (s : State) : Prop :=
  let a := readLE s.mem (s.regs 10 + BitVec.ofInt 64 (-16)) 8
  let sel := s.regs 9 &&& 255
  sel = 1 ∧ (a &&& 0x7fffffffffffffff#64) ≤ 0x7ff0000000000000#64

def snipWrongCase : Spec :=
  { snipSpec with post := fun s s' => snipOkWrong s → s'.regs 0 = 1 }

def snipWrongCu : Spec := { snipSpec with cuBound := fun _ => 19 }

example : True := by
  fail_if_success
    have _h : Satisfies snip 0 snipWrongMem := by
      vcgen_tac [snipWrongMem, snipSpec, snipOk]
  fail_if_success
    have _h : Satisfies snip 0 snipWrongCase := by
      vcgen_tac [snipWrongCase, snipSpec, snipOkWrong]
  fail_if_success
    have _h : Satisfies snip 0 snipWrongCu := by
      vcgen_tac [snipWrongCu, snipSpec, snipOk]
  trivial

/-- A real call entry for (e): one frame, `r10` at its base, the v3 regions. -/
def entry2 : State := { entry1 with cu := 20 }

theorem snip_verified : Verified snip 0 snipSpec :=
  ⟨snip_ok,
   ⟨entry2, ⟨by simp [entry2, entry1], by simp [entry2, entry1, maxCallDepth], rfl, 48,
      by simp [ValidInputLen], rfl⟩, rfl,
    ⟨⟨48, rfl⟩, by decide, by decide⟩, by decide⟩,
   fun _ _ => rfl⟩

/-! ## (f) A syscall

```
0: r1 = r10
1: r1 += -8
2: r2 = 0x2a
3: r3 = 8
4: call sol_memset_      -- 8 bytes of 0x2a at r10 - 8 (cost 10)
5: r0 = *(u64 *)(r10 - 8)
6: exit
```
-/

def ms : Program :=
  Program.ofInsns
      [{ opc := 0xbf, dst := 1, src := 10, off := 0, imm := 0 },
       { opc := 0x07, dst := 1, src := 0, off := 0, imm := -8 },
       { opc := 0xb7, dst := 2, src := 0, off := 0, imm := 0x2a },
       { opc := 0xb7, dst := 3, src := 0, off := 0, imm := 8 },
       { opc := 0x85, dst := 0, src := 0, off := 0, imm := 0x3770fb22 },
       { opc := 0x79, dst := 0, src := 10, off := -8, imm := 0 },
       { opc := 0x95, dst := 0, src := 0, off := 0, imm := 0 }]

def msSpec : Spec where
  pre s := (∃ n, s.regions = v3Regions n) ∧
    0x200000000 + 64 ≤ (s.regs 10).toNat ∧ (s.regs 10).toNat ≤ 0x200000000 + 0x40000
  post _ s' := s'.regs 0 = 0x2a2a2a2a2a2a2a2a
  writes _ _ := False
  cuBound _ := 17

theorem ms_ok : Satisfies ms 0 msSpec := by
  vcgen_tac [msSpec]

/-- (f) with the wrong fill value, and with the syscall's 10 CUs left out. -/
def msWrong : Spec := { msSpec with post := fun _ s' => s'.regs 0 = 0x2a2a2a2a2a2a2a2b }
def msWrongCu : Spec := { msSpec with cuBound := fun _ => 16 }

example : True := by
  fail_if_success
    have _h : Satisfies ms 0 msWrong := by vcgen_tac [msWrong, msSpec]
  fail_if_success
    have _h : Satisfies ms 0 msWrongCu := by vcgen_tac [msWrongCu, msSpec]
  trivial

/-! ## The test programs are the bytes `assemble` gives -/

#guard (sl.text.toList == (assemble
      [{ opc := 0xbf, dst := 0, src := 1, off := 0, imm := 0 },
       { opc := 0x0f, dst := 0, src := 2, off := 0, imm := 0 },
       { opc := 0x67, dst := 0, src := 0, off := 0, imm := 1 },
       { opc := 0x95, dst := 0, src := 0, off := 0, imm := 0 }]).toList)
#guard (cnt.text.toList == (assemble
      [{ opc := 0xb7, dst := 0, src := 0, off := 0, imm := 0 },
       { opc := 0x3d, dst := 0, src := 1, off := 2, imm := 0 },
       { opc := 0x07, dst := 0, src := 0, off := 0, imm := 1 },
       { opc := 0x05, dst := 0, src := 0, off := -3, imm := 0 },
       { opc := 0x95, dst := 0, src := 0, off := 0, imm := 0 }]).toList)
#guard Sbpf.verify cnt.text && Sbpf.verify sl.text && Sbpf.verify two.text && Sbpf.verify ms.text
#guard Sbpf.verify snip.text

-- `snip` is the listing of (e), with `ja +0` at local 23.
#guard (snip.text.toList == (assemble
      [{ opc := 0xbf, dst := 1, src := 0, off := 0, imm := 0 },
       { opc := 0x79, dst := 2, src := 10, off := -16, imm := 0 },
       { opc := 0x57, dst := 9, src := 0, off := 0, imm := 255 },
       { opc := 0x15, dst := 9, src := 0, off := 10, imm := 0 },
       { opc := 0xb7, dst := 0, src := 0, off := 0, imm := 0 },
       { opc := 0x15, dst := 9, src := 0, off := 11, imm := 2 },
       { opc := 0x55, dst := 9, src := 0, off := 18, imm := 1 },
       { opc := 0x18, dst := 3, src := 0, off := 0, imm := -1, immHi := 0x7fffffff },
       { opc := 0x5f, dst := 2, src := 3, off := 0, imm := 0 },
       { opc := 0x18, dst := 3, src := 0, off := 0, imm := 0, immHi := 0x7ff00000 },
       { opc := 0x2d, dst := 2, src := 3, off := 4, imm := 0 },
       { opc := 0x05, dst := 0, src := 0, off := 11, imm := 0 },
       { opc := 0x79, dst := 3, src := 10, off := -40, imm := 0 },
       { opc := 0xb7, dst := 0, src := 0, off := 0, imm := 0 },
       { opc := 0x5d, dst := 2, src := 3, off := 8, imm := 0 },
       { opc := 0x1f, dst := 6, src := 1, off := 0, imm := 0 },
       { opc := 0x07, dst := 6, src := 0, off := 0, imm := -102 },
       { opc := 0x7b, dst := 10, src := 6, off := -8, imm := 0 },
       { opc := 0xbf, dst := 1, src := 10, off := 0, imm := 0 },
       { opc := 0x07, dst := 1, src := 0, off := 0, imm := -8 },
       { opc := 0xb7, dst := 2, src := 0, off := 0, imm := 8 },
       { opc := 0x05, dst := 0, src := 0, off := 0, imm := 0 },
       { opc := 0xb7, dst := 0, src := 0, off := 0, imm := 1 },
       { opc := 0x95, dst := 0, src := 0, off := 0, imm := 0 }]).toList)
#guard snip.text.size = 26 * 8

/-! ## Entry slots by name

`reduceClosedGetD` turns a closed `o.getD d` into its literal, so the entry slot can
come from a name table such as `entries` below (or one generated from an ELF's symbols). -/

def entries : String → Option Nat
  | "add5" => some 3
  | _ => none

theorem callee_by_name : Satisfies two ((entries "add5").getD 0) add5Spec := by
  vcgen_tac [add5Spec]

/-! ## A multiplication, without `bv_decide`

`mov32 r2, 5; r0 *= r2; exit`: the post closes with `omega`-free `simp` alone. -/

def mul5 : Program :=
  Program.ofInsns
      [{ opc := 0xb4, dst := 2, src := 0, off := 0, imm := 5 },
       { opc := 0x2f, dst := 0, src := 2, off := 0, imm := 0 },
       { opc := 0x95, dst := 0, src := 0, off := 0, imm := 0 }]

def mul5Spec : Spec where
  pre _ := True
  post s s' := s'.regs 0 = s.regs 0 * 5
  writes _ _ := False
  cuBound _ := 3

theorem mul5_ok : Satisfies mul5 0 mul5Spec := by
  vcgen_tac [mul5Spec]

/-! ## No non-kernel axioms

Every theorem `vcgen_tac` proved above uses only `propext`, `Classical.choice` and
`Quot.sound` (in particular no `bv_decide` certificate axiom). -/

open Lean in
#eval show CoreM Unit from do
  for n in [``sl_ok, ``cnt_ok, ``callee_ok, ``caller_ok, ``caller_verified, ``snip_ok,
      ``snip_verified, ``ms_ok, ``callee_by_name, ``mul5_ok] do
    for ax in ← collectAxioms n do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{n} depends on {ax}; only propext, Classical.choice and Quot.sound are allowed"

end Sbpf.Test.Vcgen
