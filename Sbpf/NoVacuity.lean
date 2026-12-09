import Sbpf.Triple
import Sbpf.Cfg

/-!
# Semantic no-vacuity checks

A `Satisfies` proof only means something if the spec could have failed. A no-vacuity
check is a theorem of the form `¬ Satisfies p entry wrongSpec`, proved from the
semantics (not from a tactic failing): `wrongSpec` is the proved spec with a perturbed
post (the result plus one, a wrong byte) or a CU bound one below a cost the bytecode
really reaches.

All of them go through `Satisfies.refute`. Given a proof of `Satisfies p entry sp`, a
concrete entry state `s` that meets both specs' hypotheses, and a proof that no return
state meets `sp`'s conclusion and `sp'`'s at once, `sp'` fails: the run from `s` is
deterministic (`runDepth_det`), so both specs would describe the same return state.

For the "bound minus one" checks, `sp` is an exact-cost spec: its post states the CUs
the run uses (`s'.cu + cost s = s.cu`). Those are proved like the shipped specs (by
`vcgen_tac`, which tracks the meter exactly along each path).

A spec whose `pre` admits an input on which the bytecode faults is refuted by
`Satisfies.refute_fault`: `Satisfies` promises a return, and the run is deterministic.
The fault is shown by running the bytecode in the kernel (`decide +kernel`). Run
directly, `runRet` would make the kernel build the whole text (`Program.text`, a
`ByteArray` of the full `.so` text) to decode one slot; `runDepthV` is the same loop
with the text read through a `TextView` (`Sbpf/Cfg.lean`), which reads only the bytes
of the slots executed, and `runDepth_eq_runDepthV` proves the two equal.
-/

namespace Sbpf

/-- Refute `sp'` with a run that `sp` describes: from an entry state `s` that meets
both specs' hypotheses, `sp`'s conclusion about the (unique) return state contradicts
`sp'`'s. -/
theorem Satisfies.refute {p : Program} {entry : Nat} {sp sp' : Spec}
    (h : Satisfies p entry sp) (s : State) (hpre : sp.pre s) (hpre' : sp'.pre s)
    (hpc : s.pc = entry) (hfr : s.frames ≠ []) (hcu : sp.cuBound s ≤ s.cu)
    (hcu' : sp'.cuBound s ≤ s.cu)
    (hc : ∀ s', sp.post s s' → s.cu - s'.cu ≤ sp.cuBound s →
      sp'.post s s' → s.cu - s'.cu ≤ sp'.cuBound s → False) :
    ¬ Satisfies p entry sp' := by
  intro h'
  obtain ⟨n, s1, hr1, hp1, -, hb1⟩ := h s hpre hpc hfr hcu
  obtain ⟨m, s2, hr2, hp2, -, hb2⟩ := h' s hpre' hpc hfr hcu'
  have := runDepth_det hr1 trivial hr2 trivial
  simp only [Step.exit.injEq] at this
  subst this
  exact hc s1 hp1 hb1 hp2 hb2

/-- A wrong post: no return state meets both posts. -/
theorem Satisfies.refute_post {p : Program} {entry : Nat} {sp : Spec}
    {post' : State → State → Prop} (h : Satisfies p entry sp) (s : State) (hpre : sp.pre s)
    (hpc : s.pc = entry) (hfr : s.frames ≠ []) (hcu : sp.cuBound s ≤ s.cu)
    (hc : ∀ s', sp.post s s' → post' s s' → False) :
    ¬ Satisfies p entry { sp with post := post' } :=
  h.refute s hpre hpre hpc hfr hcu hcu fun s' hp _ hp' _ => hc s' hp hp'

/-- A CU bound below the cost: `hex` says the run from `s` uses exactly `c` CUs. -/
theorem Satisfies.refute_cu {p : Program} {entry : Nat} {sp sx : Spec} {c : Nat}
    {bound' : State → Nat} (hex : Satisfies p entry sx) (s : State) (hpre : sp.pre s)
    (hpx : sx.pre s) (hpc : s.pc = entry) (hfr : s.frames ≠ []) (hcu : sx.cuBound s ≤ s.cu)
    (hcu' : bound' s ≤ s.cu) (hpost : ∀ s', sx.post s s' → s'.cu + c = s.cu)
    (hlt : bound' s < c) :
    ¬ Satisfies p entry { sp with cuBound := bound' } :=
  hex.refute s hpx hpre hpc hfr hcu hcu' fun s' hp _ _ hb => by
    have := hpost s' hp
    simp only at hb
    omega

/-- `step` with the text read through a view (`size`, `byte`) instead of `p.text`. -/
def stepV (p : Program) (size : Nat) (byte : Nat → UInt8) (s : State) : Step :=
  if s.cu = 0 then .fault .cuExceeded
  else
    let s := { s with cu := s.cu - 1 }
    if size ≤ 8 * s.pc then .fault .executionOverrun
    else match decodeV size byte s.pc with
      | some (i, _) => exec p s i
      | none => .fault .invalidInsn

/-- `runDepth` with `stepV`. -/
def runDepthV (p : Program) (size : Nat) (byte : Nat → UInt8) (d : Nat) : Nat → State → Step
  | 0, s => .next s
  | n + 1, s =>
    match stepV p size byte s with
    | .next s' => if s'.frames.length < d then .exit s' else runDepthV p size byte d n s'
    | r => r

theorem step_eq_stepV (p : Program) [v : TextView p.text] (s : State) :
    step p s = stepV p v.size v.byte s := by
  simp only [step, stepV, TextView.decode_eq, v.size_eq]
  rfl

theorem runDepth_eq_runDepthV (p : Program) [v : TextView p.text] (d n : Nat) (s : State) :
    runDepth p d n s = runDepthV p v.size v.byte d n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [runDepth, runDepthV, step_eq_stepV]
    split <;> simp_all

/-- A fault (decidable, unlike equality of `Step`s). -/
def Step.isFault : Step → Bool
  | .fault _ => true
  | _ => false

/-- A spec whose hypotheses admit a run that faults is false: `Satisfies` would give the
same run a return. -/
theorem Satisfies.refute_fault {p : Program} {entry : Nat} {sp : Spec} (s : State)
    (hpre : sp.pre s) (hpc : s.pc = entry) (hfr : s.frames ≠ []) (hcu : sp.cuBound s ≤ s.cu)
    {n : Nat} (hf : (runRet p n s).isFault = true) :
    ¬ Satisfies p entry sp := by
  intro h
  obtain ⟨m, s', hr, -⟩ := h s hpre hpc hfr hcu
  cases hrf : runRet p n s with
  | fault f =>
    have := runDepth_det hrf trivial hr trivial
    cases this
  | _ => simp [hrf, Step.isFault] at hf

end Sbpf
