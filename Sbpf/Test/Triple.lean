import Sbpf.Triple

/-!
# Baseline for `Satisfies`

A 3-instruction function proved against its spec by unfolding the semantics, and a
check that `Satisfies` is not vacuous: the same function provably fails a wrong
postcondition and a too-small CU bound.
-/

namespace Sbpf.Test.Triple

open Sbpf

/-- `r0 = 5; r0 += r1; exit`. -/
def add5 : Program :=
  { text := assemble
      [{ opc := 0xb7, dst := 0, src := 0, off := 0, imm := 5 },
       { opc := 0x0f, dst := 0, src := 1, off := 0, imm := 0 },
       { opc := 0x95, dst := 0, src := 0, off := 0, imm := 0 }] }

theorem add5_dec0 : decode add5.text 0 = some ({ opc := 0xb7, dst := 0, src := 0, off := 0, imm := 5 }, 1) := by
  decide
theorem add5_dec1 : decode add5.text 1 = some ({ opc := 0x0f, dst := 0, src := 1, off := 0, imm := 0 }, 1) := by
  decide
theorem add5_dec2 : decode add5.text 2 = some ({ opc := 0x95, dst := 0, src := 0, off := 0, imm := 0 }, 1) := by
  decide
theorem add5_size : add5.text.size = 24 := by decide

/-- The spec of `add5`: returns `r1 + 5`, writes no memory, uses 3 CUs. -/
def add5Spec : Spec where
  pre _ := True
  post s s' := s'.regs 0 = s.regs 1 + 5
  writes _ _ := False
  cuBound _ := 3

def movR0 : Insn := { opc := 0xb7, dst := 0, src := 0, off := 0, imm := 5 }
def addR0R1 : Insn := { opc := 0x0f, dst := 0, src := 1, off := 0, imm := 0 }
def exitI : Insn := { opc := 0x95, dst := 0, src := 0, off := 0, imm := 0 }

/-- The run of the `add5` body placed at slot `e` of any program, from any called state
with 3 CUs: three steps, the last one the `exit` that pops the frame. -/
theorem add5_body_run {p : Program} {e : Nat}
    (h0 : decode p.text e = some (movR0, 1)) (h1 : decode p.text (e + 1) = some (addR0R1, 1))
    (h2 : decode p.text (e + 2) = some (exitI, 1))
    (s : State) (hpc : s.pc = e) {f : Frame} {F : List Frame}
    (hF : s.frames = f :: F) (hcu : 3 ≤ s.cu) :
    ∃ s', runRet p 3 s = .exit s' ∧ s'.regs 0 = s.regs 1 + 5 ∧ AbiOk (fun _ => False) s s' ∧
      s'.cu = s.cu - 3 := by
  have c0 : s.cu ≠ 0 := by omega
  have c1 : s.cu - 1 ≠ 0 := by omega
  have c2 : s.cu - 1 - 1 ≠ 0 := by omega
  have z0 := decode_some_size h0
  have z1 := decode_some_size h1
  have z2 := decode_some_size h2
  have h2' : decode p.text (e + 1 + 1) = some (exitI, 1) := h2
  simp [runRet, runDepth, step, hpc, hF, h0, h1, h2', z0, z1, z2, exec, opcCls,
    c0, c1, c2, alu64, operand, State.reg, State.setReg, State.advance, Insn.immSx, AbiOk,
    movR0, addR0R1, exitI]
  refine ⟨BitVec.add_comm _ _, ⟨fun k => ?_, rfl⟩, by omega⟩
  match k with
  | 0 | 1 | 2 | 3 => rfl

theorem add5_run (s : State) (hpc : s.pc = 0) {f : Frame} {F : List Frame}
    (hF : s.frames = f :: F) (hcu : 3 ≤ s.cu) :
    ∃ s', runRet add5 3 s = .exit s' ∧ s'.regs 0 = s.regs 1 + 5 ∧ AbiOk (fun _ => False) s s' ∧
      s'.cu = s.cu - 3 :=
  add5_body_run add5_dec0 add5_dec1 add5_dec2 s hpc hF hcu

/-- Baseline: `add5` meets its spec. -/
theorem add5_satisfies : Satisfies add5 0 add5Spec := by
  intro s _ hpc hfr hcu
  obtain ⟨f, F, hF⟩ := List.exists_cons_of_ne_nil hfr
  obtain ⟨s', hrun, hr0, hok, hcu'⟩ := add5_run s hpc hF hcu
  exact ⟨3, s', hrun, hr0, hok, by simp [add5Spec]; omega⟩

/-! ## Non-vacuity -/

/-- A wrong postcondition (`r1 + 6`) for `add5`. -/
def add6Spec : Spec := { add5Spec with post := fun s s' => s'.regs 0 = s.regs 1 + 6 }

/-- A called state: `pc = 0`, one frame (`r10` at its base), the v3 regions with a
48-byte input, 3 CUs, everything else zero. -/
def called : State :=
  { regs := fun r => if r.val = 10 then mmStackStart + BitVec.ofNat 64 (2 * stackFrameSize) else 0,
    pc := 0, mem := fun _ => 0,
    frames := [{ retPc := 0, savedRegs := fun _ => 0, savedFp := mmStackStart + 4096 }], cu := 3,
    regions := v3Regions 48 }

theorem called_entry : CallEntry add5 called :=
  ⟨by simp [called], by simp [called, maxCallDepth], rfl,
    48, by simp [ValidInputLen], rfl⟩

theorem add5_not_add6 : ¬ Satisfies add5 0 add6Spec := by
  intro h
  obtain ⟨n, s', hrun, hpost, -⟩ := h called trivial rfl (by simp [called]) (by simp [add6Spec, add5Spec, called])
  obtain ⟨t, hrun', ht, -⟩ := add5_run called rfl rfl (by simp [called])
  have := runDepth_det hrun trivial hrun' trivial
  simp only [Step.exit.injEq] at this
  subst this
  simp [add6Spec, ht, called] at hpost

/-- A too-small CU bound (2) for `add5`. -/
def add5Cu2Spec : Spec := { add5Spec with cuBound := fun _ => 2 }

theorem add5_not_cu2 : ¬ Satisfies add5 0 add5Cu2Spec := by
  intro h
  let s : State := { called with cu := 1000 }
  obtain ⟨n, s', hrun, -, -, hb⟩ := h s trivial rfl (by simp [s, called]) (by simp [add5Cu2Spec, s])
  obtain ⟨t, hrun', -, -, ht⟩ := add5_run s rfl rfl (by simp [s])
  have := runDepth_det hrun trivial hrun' trivial
  simp only [Step.exit.injEq] at this
  subst this
  simp [add5Cu2Spec, ht, s] at hb

/-- The baseline with the non-vacuity checks. -/
theorem add5_verified : Verified add5 0 add5Spec where
  sat := add5_satisfies
  feasible := ⟨called, called_entry, rfl, trivial, by simp [add5Spec, called]⟩
  cuIndep := fun _ _ => rfl

/-! ### Why `Verified` and not bare `Satisfies`

`loop = [ja -1]` never returns, yet it "satisfies" `post := False` under a bound that
reads the meter, since then no state meets `Satisfies`'s hypotheses. `Verified`
rejects that spec (`CuIndep` fails), and also a spec whose `pre` caps the meter below
a constant bound (`Feasible` fails). -/

def loop : Program := { text := assemble [{ opc := 0x05, dst := 0, src := 0, off := -1, imm := 0 }] }

def loopVacSpec : Spec where
  pre _ := True
  post _ _ := False
  writes _ _ := False
  cuBound s := s.cu + 1

theorem loop_vac : Satisfies loop 0 loopVacSpec := by
  intro s _ _ _ hcu
  simp only [loopVacSpec] at hcu
  omega

theorem loop_vac_not_verified : ¬ Verified loop 0 loopVacSpec := by
  intro h
  have := h.cuIndep called 0
  simp [loopVacSpec, called] at this

def loopCappedSpec : Spec where
  pre s := s.cu < 5
  post _ _ := False
  writes _ _ := False
  cuBound _ := 5

theorem loop_capped_vac : Satisfies loop 0 loopCappedSpec := by
  intro s hpre _ _ hcu
  simp [loopCappedSpec] at hpre hcu
  omega

theorem loop_capped_not_verified : ¬ Verified loop 0 loopCappedSpec := by
  intro h
  obtain ⟨s, -, -, hpre, hcu⟩ := h.feasible
  simp [loopCappedSpec] at hpre hcu
  omega

/-- A `pre` that excludes the entry pc: `Satisfies` holds trivially, `Verified` does
not (`Feasible` asks for a state at `pc = entry`). -/
def add5OffEntrySpec : Spec := { add5Spec with pre := fun s => s.pc ≠ 0, post := fun _ _ => False }

theorem add5_off_entry_vac : Satisfies add5 0 add5OffEntrySpec := by
  intro s hpre hpc
  exact absurd hpc hpre

theorem add5_off_entry_not_verified : ¬ Verified add5 0 add5OffEntrySpec := by
  intro h
  obtain ⟨s, -, hpc, hpre, -⟩ := h.feasible
  exact hpre hpc

/-! ## Composition

`twoFn` is a caller at slot 0 (`call +1; exit`) and the `add5` body at slot 2. The
callee is proved once by unfolding; the caller is proved with `Satisfies.call`,
without unfolding the callee. -/

def callI : Insn := { opc := 0x85, dst := 0, src := 1, off := 0, imm := 1 }

def twoFn : Program := { text := assemble [callI, exitI, movR0, addR0R1, exitI] }

theorem twoFn_dec0 : decode twoFn.text 0 = some (callI, 1) := by decide
theorem twoFn_dec1 : decode twoFn.text 1 = some (exitI, 1) := by decide
theorem twoFn_dec2 : decode twoFn.text 2 = some (movR0, 1) := by decide
theorem twoFn_dec3 : decode twoFn.text 3 = some (addR0R1, 1) := by decide
theorem twoFn_dec4 : decode twoFn.text 4 = some (exitI, 1) := by decide

theorem twoFn_callee : Satisfies twoFn 2 add5Spec := by
  intro s _ hpc hfr hcu
  obtain ⟨f, F, hF⟩ := List.exists_cons_of_ne_nil hfr
  obtain ⟨s', hrun, hr0, hok, hcu'⟩ :=
    add5_body_run twoFn_dec2 twoFn_dec3 twoFn_dec4 s hpc hF hcu
  exact ⟨3, s', hrun, hr0, hok, by simp [add5Spec]; omega⟩

/-- The caller's spec: the same result, 5 CUs (`call`, the callee's 3, `exit`), and
a frame pointer that leaves room for the callee's frame. -/
def callerSpec : Spec where
  pre s := (s.regs 10).toNat + stackFrameSize < 2 ^ 64 ∧ s.frames.length + 1 < maxCallDepth
  post s s' := s'.regs 0 = s.regs 1 + 5
  writes _ _ := False
  cuBound _ := 5

theorem twoFn_caller : Satisfies twoFn 0 callerSpec := by
  intro c ⟨hfp, hdepth⟩ hpc hfr hcu
  simp only [callerSpec] at hcu
  obtain ⟨f, F, hF⟩ := List.exists_cons_of_ne_nil hfr
  -- The call.
  have hcall : step twoFn c = .next (enterState c 2) := by
    have := step_call (p := twoFn) (c := c) (by omega) (hpc ▸ twoFn_dec0) rfl rfl
      (by simp [callI, hpc]) (by simp [callI, hpc]; decide) (by omega)
    simpa [callI, hpc] using this
  -- The callee, through its summary.
  obtain ⟨n, s', hpost, hok, hb, hf', hpc', -, -, hcont⟩ :=
    twoFn_callee.call (d' := c.frames.length) hcall rfl rfl trivial
      (by simp [add5Spec]; omega) (Nat.le_refl _)
  simp only [add5Spec] at hpost hb
  have h1 : ((enterState c 2).regs 1) = c.regs 1 := rfl
  -- The caller's `exit`.
  have hs'cu : s'.cu ≠ 0 := by simp at hb; omega
  obtain ⟨t, hexit, ht0, htf, htpc, htr, ht10, htm, htcu, htrg, htrd⟩ :
      ∃ t, runDepth twoFn c.frames.length 1 s' = .exit t ∧ t.regs 0 = s'.regs 0 ∧
        t.frames = F ∧ t.pc = f.retPc ∧
        (∀ k : Fin 4, t.regs ⟨6 + k.val, by omega⟩ = f.savedRegs k) ∧ t.regs 10 = f.savedFp ∧
        t.mem = s'.mem ∧ t.cu = s'.cu - 1 ∧ t.regions = s'.regions ∧
        t.returnData = s'.returnData := by
    have z := decode_some_size twoFn_dec1
    simp [runDepth, step, hs'cu, hpc', hpc, twoFn_dec1, hf', hF, exec, opcCls, exitI, State.setReg, z]
    refine ⟨fun k => ?_, rfl⟩
    match k with
    | 0 | 1 | 2 | 3 => rfl
  have hrun := hcont 1 (.exit t) trivial hexit
  obtain ⟨g, hg, -, -, -, hmem, hrg, hrd⟩ := hok
  refine ⟨n + 1, t, hrun, ?_, ⟨f, ?_, htpc, htr, ht10, ?_, ?_, ?_⟩, ?_⟩
  · simp [callerSpec, ht0, hpost, h1]
  · rw [hF, htf]
  · intro a _ hsc
    rw [htm]
    have := hmem a id (fun h => hsc (stackScratch_enter hfp h))
    exact this
  · rw [htrg, hrg]; rfl
  · rw [htrd, hrd]; rfl
  · simp only [callerSpec]
    have : (enterState c 2).cu = c.cu - 1 := rfl
    omega

end Sbpf.Test.Triple
