import Sbpf.VcgenTac

/-!
# Obligations as separate theorems

`vcgen_tac` and `vcgen_unfold` prove all of a function's obligations (`vcs`) in one
theorem, and Lean keeps what each path's proof allocates until that theorem ends: about
5 GB for `memcmp`. Here each obligation is a theorem of its own, so the memory of one is
freed before the next, and the heaviest can go in modules of their own.

* `EntryVC p entry sp a` and `CutVC p entry sp a j` are the elements of `vcs` (the entry,
  and the cut point `j`); `vcgen_sound_split` proves `Satisfies` from them, with the cut
  points' theorems as one anonymous-constructor conjunction (`AllOf`).
* `CutVCIf … Q` is `CutVC` for the cut states where `Q` holds, and `CutVC.of_cases`
  joins the two halves of a case split, for an obligation too large for one theorem.
* `vc_run [lemmas]` unfolds one of them and executes its paths: the goal it leaves is the
  one `vcgen_unfold [lemmas]` leaves for that obligation.
-/

namespace Sbpf

/-- The entry obligation of `vcs p entry sp a`. -/
def EntryVC (p : Program) (entry : Nat) (sp : Spec) (a : Annot p) : Prop :=
  ∀ s0 : State, sp.pre s0 → s0.pc = entry →
    wpStep p sp a s0 (sp.cuBound s0) a.fuel { s0 with pc := entry } 0

/-- The obligation of `vcs p entry sp a` for the cut point `j`. -/
def CutVC (p : Program) (entry : Nat) (sp : Spec) (a : Annot p) (j : Nat) : Prop :=
  ∀ s0 : State, sp.pre s0 → s0.pc = entry → ∀ s : State,
    a.invAt j s0 (cutState s0 s j) →
    wpStep p sp a s0 (a.varAt j s0 (cutState s0 s j)) a.fuel (cutState s0 s j) 0

/-- `CutVC` for the states `s` (at the cut point) with `Q s0 s`. -/
def CutVCIf (p : Program) (entry : Nat) (sp : Spec) (a : Annot p) (j : Nat)
    (Q : State → State → Prop) : Prop :=
  ∀ s0 : State, sp.pre s0 → s0.pc = entry → ∀ s : State,
    a.invAt j s0 (cutState s0 s j) → Q s0 s →
    wpStep p sp a s0 (a.varAt j s0 (cutState s0 s j)) a.fuel (cutState s0 s j) 0

theorem CutVC.of_cases {p : Program} {entry : Nat} {sp : Spec} {a : Annot p} {j : Nat}
    (Q : State → State → Prop) (h : CutVCIf p entry sp a j Q)
    (h' : CutVCIf p entry sp a j fun s0 s => ¬ Q s0 s) : CutVC p entry sp a j :=
  fun s0 hpre hpc s hinv => (Classical.em (Q s0 s)).elim (h s0 hpre hpc s hinv) (h' s0 hpre hpc s hinv)

/-- `P` on every element of the list, as a right-nested conjunction (no `True` at the
end), so that `⟨h₁, …, hₙ⟩` proves it. -/
def AllOf (P : Nat → Prop) : List Nat → Prop
  | [] => True
  | [j] => P j
  | j :: l => P j ∧ AllOf P l

theorem AllOf.mem {P : Nat → Prop} : ∀ {l : List Nat}, AllOf P l → ∀ j ∈ l, P j
  | [], _, _, hj => by simp at hj
  | [k], h, j, hj => by simp only [List.mem_singleton] at hj; subst hj; exact h
  | k :: k' :: l, h, j, hj => by
    rcases List.mem_cons.mp hj with rfl | hj
    · exact h.1
    · exact AllOf.mem h.2 j hj

/-- `vcgen_sound` from the obligations proved one by one. Pass the theorems as `@thm`:
elaborating a plain `thm` against the expected type can exceed `maxRecDepth`. -/
theorem vcgen_sound_split {p : Program} {entry : Nat} {sp : Spec} {a : Annot p}
    (hann : CutsAnnotated a) (he : EntryVC p entry sp a)
    (hc : AllOf (CutVC p entry sp a) a.cuts) : Satisfies p entry sp := by
  apply vcgen_sound
  intro φ hφ
  simp only [vcs, List.mem_cons, List.mem_map] at hφ
  rcases hφ with rfl | rfl | ⟨j, hj, rfl⟩
  · exact hann
  · exact he
  · exact hc.mem j hj

end Sbpf

/-- Unfold `EntryVC`/`CutVC`/`CutVCIf` (and `lemmas`), introduce the hypotheses and execute
the paths with the `simp` of `vcgen_obligations`. An erasure `-lemma` acts on that `simp`
(it is passed to the `simp only` that unfolds only if `lemma` is one of its own). -/
syntax (name := vcRun) "vc_run" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

macro_rules
  | `(tactic| vc_run $[[$args,*]]?) => do
    let args := args.map (·.getElems) |>.getD #[]
    let onlyArgs := Sbpf.SimpOnly.onlyArgs (·.raw)
      #[`Sbpf.EntryVC, `Sbpf.CutVC, `Sbpf.CutVCIf, `Sbpf.reduceClosedGetD] args
    `(tactic| (
      set_option linter.unusedSimpArgs false in
      simp only [Sbpf.EntryVC, Sbpf.CutVC, Sbpf.CutVCIf, Sbpf.reduceClosedGetD, $onlyArgs,*]
      intros
      set_option linter.unusedSimpArgs false in
      set_option maxRecDepth 100000 in
      simp (config := { maxSteps := 4000000 }) [
        Sbpf.reduceFinValLit, Sbpf.reduceInt32ToUInt32, Sbpf.reduceClosedGetD, Sbpf.wpStep_succ, Sbpf.wpBody, Sbpf.wpSys,
        Sbpf.syscallOfHash, Sbpf.Syscall.cost, Sbpf.sysPre, Sbpf.sysPost, Sbpf.memOpCost,
        Sbpf.memOpBaseCost, Sbpf.cpiBytesPerUnit, Sbpf.syscallBaseCost, Sbpf.SysWrites,
        Sbpf.nonoverlapping, Sbpf.wpNext, Sbpf.wpCall, Sbpf.wpInsn,
        Sbpf.reduceDecode, Sbpf.Annot.invAt, Sbpf.Annot.varAt,
        Sbpf.cutState, Sbpf.contState, Sbpf.retState, Sbpf.enterState, Sbpf.callFrame,
        Sbpf.State.setReg_regsOf, Sbpf.regsOf_0, Sbpf.regsOf_1, Sbpf.regsOf_2, Sbpf.regsOf_3, Sbpf.regsOf_4, Sbpf.regsOf_5, Sbpf.regsOf_6, Sbpf.regsOf_7, Sbpf.regsOf_8, Sbpf.regsOf_9, Sbpf.regsOf_10,
        Sbpf.State.reg_0, Sbpf.State.reg_1, Sbpf.State.reg_2, Sbpf.State.reg_3, Sbpf.State.reg_4, Sbpf.State.reg_5, Sbpf.State.reg_6, Sbpf.State.reg_7, Sbpf.State.reg_8, Sbpf.State.reg_9, Sbpf.State.reg_10, Sbpf.State.reg_11, Sbpf.State.reg_12, Sbpf.State.reg_13, Sbpf.State.reg_14, Sbpf.State.reg_15,
        Sbpf.Footprint, Sbpf.opcCls, Sbpf.memWidth, Sbpf.alu64, Sbpf.alu32, Sbpf.operand,
        Sbpf.cond, Sbpf.Insn.immSx, Sbpf.Insn.offSx, Sbpf.Insn.imm64, Sbpf.endian,
        BitVec.ule_iff_le, BitVec.ult_iff_lt, Sbpf.ule_eq_false_iff, Sbpf.ult_eq_false_iff,
        Sbpf.maxCallDepth, Sbpf.stackFrameSize, Sbpf.stackScratch, Sbpf.stackEnd,
        Sbpf.mmStackStart, Sbpf.accOk_v3Regions, Sbpf.readLE_writeLE_self8,
        Sbpf.readLE_writeLE_self4, Sbpf.readLE_writeLE_self2, Sbpf.readLE_writeLE_self1,
        Sbpf.readLE_writeLE_offsets, Sbpf.readLE_writeLE_offsets_left,
        Sbpf.readLE_writeLE_offsets_right, Sbpf.readLE_fillMem_self, Sbpf.readLE_const, Sbpf.and_mask32, Sbpf.and_mask16, Sbpf.and_mask8, List.range_succ, -BitVec.toNat_add, -BitVec.toNat_sub,
        -BitVec.toNat_mul, Sbpf.toNat_add', Sbpf.toNat_sub', Sbpf.toNat_mul', $args,*] at *))
