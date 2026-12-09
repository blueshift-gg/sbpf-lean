import Sbpf.Abi

/-!
# Specs and Hoare-style triples

`Satisfies p entry sp`: the function of `p` that starts at slot `entry` meets the spec
`sp` whenever it is called. Later proofs (the VC generator of `Sbpf/Vcgen.lean` and
the builtin proofs) target this definition.

## Running a function until it returns

`Sbpf.run` stops only at the `exit` of the root frame (depth 0). A function entered
by `call`/`callx` returns with an `exit` at its own depth, which pops its frame and
lets the caller continue; `run` does not stop there.

`runDepth p d` is `run` that also stops, with `.exit s'`, as soon as a step reaches a
state `s'` whose frame depth is below `d`. `runRet p n s` is `runDepth` with `d` the
depth of `s`: it stops right after the `exit` of the function `s` is executing, at
the caller's next instruction, with the callee's frame popped (so `r6..r9`, `r10`
restored and the `exit`'s CU charged). Nested calls of the function run through,
since they stay at depth `≥ d`. No existing semantics is changed: `runDepth p 0` is
`run p` (`runDepth_zero`), and the differential test still covers `run`.

## The triple

```
Satisfies p entry sp :=
  ∀ s, sp.pre s → s.pc = entry → s.frames ≠ [] → sp.cuBound s ≤ s.cu →
    ∃ n s', runRet p n s = .exit s' ∧ sp.post s s' ∧
      AbiOk (sp.writes s) s s' ∧ s.cu - s'.cu ≤ sp.cuBound s
```

Compared with the plan's sketch it has two extra hypotheses:

* `s.frames ≠ []`: the function was called (it has its own frame). `AbiOk` needs the
  frame, and every builtin runs inside one.
* `sp.cuBound s ≤ s.cu`: the meter holds at least the bound. Without it no spec could
  be met, since a run with too few CUs faults (`cuExceeded`). With it, the bound is
  both what the function may use and what it needs, so specs do not repeat it in
  `pre`, and callers discharge it at the call site.

CU accounting is exact: `State.cu` is the single counter `P - D` of the VM (see
`Sbpf/State.lean`), so `s.cu - s'.cu` is the number of CUs the VM charged from the
first instruction of the callee through its `exit`, syscall costs included. The
`call` instruction that entered the function is charged to the caller (it ran
before `s`).

## Composition

`Satisfies.call`: if a caller in state `c` steps into the function (the step pushes
`callFrame c` and lands on `entry`, which is what `call imm` and `callx` do, see
`step_call` and `step_callx`), then the callee's spec gives the state `s'` after the
return, and the caller's own run (at any depth `d' ≤` its own) continues from `s'`:
every result of the caller's run from `s'` is its result from `c`, after the callee's
steps. This is the function-summary rule a VC generator applies at call sites.

For a function that makes nested calls, its spec's `pre` must give what the call
sites need: call-depth headroom (`s.frames.length + k < maxCallDepth` for `k` nested
levels, else `pushFrame` faults `callDepth`) and an `r10` that does not wrap when a
frame is pushed (`(s.regs 10).toNat + 4096 < 2^64`, used by `stackScratch_enter` to
compose the memory clause). The VC generator (`Sbpf/Vcgen.lean`) should emit both as side
conditions at each call site.

## Non-vacuity: `Verified`

`Satisfies` alone can be vacuous, because of the `cuBound ≤ cu` hypothesis: a bound
that reads `s.cu` (say `s.cu + 1`), or a `pre` that caps `cu` below the bound, makes
the hypothesis unsatisfiable, and then any program meets any post (e.g. `[ja -1]`
with `post := False`, `Test/Triple.lean`). `Verified p entry sp` adds the two checks
that rule this out:

* `Spec.Feasible p entry`: some state that could really be the entry of a call
  (`CallEntry p`), at `pc = entry`, meets `pre` and has enough CUs;
* `Spec.CuIndep`: the bound does not depend on the meter.

`CallEntry p s` is a **necessary** condition for a state `s` to arise right after a
`call`/`callx` in a run of `p` under the Mollusk configuration: a non-empty frame
stack below the depth limit, `r10` at the frame base the fixed v3 frames imply
(`mmStackStart + 4096 · (depth + 1)`, note §4.3, as `pushFrame` and `initRegs`
build it), and the v3 region table (stack, heap, input; our `.so` has no rodata).
It is not sufficient (it says nothing about memory or the other registers), so
`Feasible` only rules out a `pre` that no real entry state could meet (`s.pc ≠
entry`, an impossible `r10`, a cap on the meter, …). That a `pre` is met by the
callers that actually exist is the job of the call-site obligation of the VC
generator (`Satisfies.call` needs `sp.pre s` at each call).

**Every builtin theorem listed in `proved.txt` must conclude `Verified`, not bare
`Satisfies`.** (Lemmas about the framework itself, like `Satisfies.call`, are exempt.)
-/

namespace Sbpf

/-! ## Running until a frame returns -/

/-- `run`, but also stop with `.exit s'` once a step reaches a state `s'` with fewer
than `d` frames. -/
def runDepth (p : Program) (d : Nat) : Nat → State → Step
  | 0, s => .next s
  | n + 1, s =>
    match step p s with
    | .next s' => if s'.frames.length < d then .exit s' else runDepth p d n s'
    | r => r

/-- Run the function that `s` is executing until it returns from its own frame. -/
def runRet (p : Program) (n : Nat) (s : State) : Step := runDepth p s.frames.length n s

/-- A finished result: an exit or a fault (not out of fuel). -/
def Step.Done : Step → Prop
  | .next _ => False
  | _ => True

theorem runDepth_zero (p : Program) : runDepth p 0 = run p := by
  funext n s
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [runDepth, run, Nat.not_lt_zero, ite_false]
    split <;> simp_all

/-- More fuel does not change a finished result. -/
theorem runDepth_add {p : Program} {d n : Nat} {s : State} {r : Step}
    (h : runDepth p d n s = r) (hr : r.Done) (k : Nat) : runDepth p d (n + k) s = r := by
  induction n generalizing s with
  | zero => subst h; simp [runDepth, Step.Done] at hr
  | succ n ih =>
    rw [Nat.add_right_comm]
    simp only [runDepth] at h ⊢
    cases hs : step p s with
    | next t =>
      rw [hs] at h
      simp only at h ⊢
      split at h <;> rename_i hlt <;> simp only [hlt, ite_true, ite_false]
      · exact h
      · exact ih h
    | exit t => rw [hs] at h; exact h
    | fault f => rw [hs] at h; exact h

/-- Finished results are unique. -/
theorem runDepth_det {p : Program} {d n m : Nat} {s : State} {r r' : Step}
    (h : runDepth p d n s = r) (hr : r.Done) (h' : runDepth p d m s = r') (hr' : r'.Done) :
    r = r' := by
  have h1 := runDepth_add h hr m
  have h2 := runDepth_add h' hr' n
  rw [Nat.add_comm] at h2
  rw [h1] at h2
  exact h2

/-- `exec` returns `.exit` only for an `exit` at depth 0, with the state unchanged. -/
theorem exec_exit {p : Program} {s u : State} {i : Insn} (h : exec p s i = .exit u) :
    s.frames = [] ∧ u = s := by
  unfold exec at h
  cases hc : opcCls i.opc <;> simp only [hc, stepWith, State.advance] at h
  all_goals (repeat' split at h) <;> simp_all

/-- `step` returns `.exit` only for an `exit` at depth 0, with only its CU charged. -/
theorem step_exit {p : Program} {s u : State} (h : step p s = .exit u) :
    s.frames = [] ∧ u = { s with cu := s.cu - 1 } := by
  unfold step at h
  split at h
  · simp at h
  · dsimp only at h
    split at h
    · simp at h
    · split at h
      · exact exec_exit h
      · simp at h

/-- A run of a callee, cut at its return (`runDepth p d`), extends a run of its caller
cut at any lower depth `d'`: whatever the caller's run gives from the return state
`s'`, it gives from `s`, after the callee's steps. -/
theorem runDepth_lift {p : Program} {d d' n : Nat} {s s' : State}
    (h : runDepth p d n s = .exit s') (hd : 0 < d) (hs : d ≤ s.frames.length)
    (hd' : d' < d) (hs' : d' ≤ s'.frames.length)
    {m : Nat} {r : Step} (hm : runDepth p d' m s' = r) (hr : r.Done) :
    runDepth p d' (n + m) s = r := by
  induction n generalizing s with
  | zero => simp [runDepth] at h
  | succ n ih =>
    rw [Nat.add_right_comm]
    simp only [runDepth] at h ⊢
    cases hst : step p s with
    | next t =>
      rw [hst] at h
      simp only at h ⊢
      have hnt : ¬ t.frames.length < d' := by
        split at h
        · simp at h; subst h; omega
        · omega
      simp only [hnt, ite_false]
      split at h
      · simp at h; subst h
        rw [Nat.add_comm]; exact runDepth_add hm hr n
      · exact ih h (by omega)
    | exit t =>
      have := (step_exit hst).1
      rw [this] at hs; simp at hs; omega
    | fault f => rw [hst] at h; simp at h

/-! ## Entering a function -/

/-- The state after `call`/`callx` in state `c` enters slot `t`: the call's CU charged,
`callFrame c` pushed, `r10` moved to the new frame, `pc = t`. -/
def enterState (c : State) (t : Nat) : State :=
  { ({ c with cu := c.cu - 1, frames := callFrame c :: c.frames }.setReg 10
      (c.regs 10 + BitVec.ofNat 64 stackFrameSize)) with pc := t }

@[simp] theorem enterState_frames (c : State) (t : Nat) :
    (enterState c t).frames = callFrame c :: c.frames := rfl

@[simp] theorem enterState_pc (c : State) (t : Nat) : (enterState c t).pc = t := rfl

@[simp] theorem enterState_cu (c : State) (t : Nat) : (enterState c t).cu = c.cu - 1 := rfl

/-- The callee's stack scratch lies inside its caller's, as long as the caller's `r10`
leaves room for one more frame without wrapping. -/
theorem stackScratch_enter {c : State} {t : Nat} {a : BitVec 64}
    (hfp : (c.regs 10).toNat + stackFrameSize < 2 ^ 64)
    (h : stackScratch (enterState c t) a) : stackScratch c a := by
  have h10 : ((enterState c t).regs 10).toNat = (c.regs 10).toNat + stackFrameSize := by
    show (c.regs 10 + BitVec.ofNat 64 stackFrameSize).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : stackFrameSize % 2 ^ 64 = stackFrameSize := Nat.mod_eq_of_lt (by decide)
    rw [this, Nat.mod_eq_of_lt hfp]
  unfold stackScratch at h ⊢
  rw [h10] at h
  omega

theorem decode_some_size {text : ByteArray} {pc : Nat} {i : Insn} {k : Nat}
    (h : decode text pc = some (i, k)) : ¬ text.size ≤ 8 * pc := by
  unfold decode at h
  split at h
  · omega
  · simp at h

/-- `call imm` with `src = 1` to a slot inside the program enters it. -/
theorem step_call {p : Program} {c : State} {i : Insn} {k : Nat} (hcu : c.cu ≠ 0)
    (hdec : decode p.text c.pc = some (i, k)) (hopc : i.opc = 0x85) (hsrc : i.src = 1)
    (ht : 0 ≤ (c.pc : Int) + 1 + i.imm.toInt)
    (hin : inProgram p ((c.pc : Int) + 1 + i.imm.toInt).toNat = true)
    (hdepth : c.frames.length + 1 ≠ maxCallDepth) :
    step p c = .next (enterState c ((c.pc : Int) + 1 + i.imm.toInt).toNat) := by
  have hsz := decode_some_size hdec
  simp only [step, hcu, ite_false, hsz, hdec, exec, hopc, hsrc]
  simp [opcCls, pushFrame, hdepth, ht, hin, enterState, callFrame]

/-- `callx` to an address inside the program enters the slot it names. -/
theorem step_callx {p : Program} {c : State} {i : Insn} {k : Nat} (hcu : c.cu ≠ 0)
    (hdec : decode p.text c.pc = some (i, k)) (hopc : i.opc = 0x8d)
    (hin : inProgram p ((c.reg i.dst - p.vaddr) / 8).toNat = true)
    (hdepth : c.frames.length + 1 ≠ maxCallDepth) :
    step p c = .next (enterState c ((c.reg i.dst - p.vaddr) / 8).toNat) := by
  have hsz := decode_some_size hdec
  have hreg : ({ c with cu := c.cu - 1 } : State).reg i.dst = c.reg i.dst := rfl
  simp only [step, hcu, ite_false, hsz, hdec, exec, hopc, hreg]
  simp only [BitVec.toNat_udiv] at hin
  simp [opcCls, pushFrame, hdepth, enterState, callFrame] at hin ⊢
  exact hin

/-! ## Specs and triples -/

/-- A function spec. `pre` and the other components are read on the entry state;
`post` relates the entry state and the return state (see `AbiOk` for both). -/
structure Spec where
  /-- Precondition on the entry state. -/
  pre : State → Prop
  /-- Postcondition: entry state, return state. -/
  post : State → State → Prop
  /-- Memory footprint: the addresses the function may change, besides its stack
  scratch (`stackScratch`). -/
  writes : State → BitVec 64 → Prop
  /-- Upper bound on the CUs used, from the entry through the `exit` (inclusive). -/
  cuBound : State → Nat

/-- The function at slot `entry` of `p` meets `sp` (see the module doc). -/
def Satisfies (p : Program) (entry : Nat) (sp : Spec) : Prop :=
  ∀ s, sp.pre s → s.pc = entry → s.frames ≠ [] → sp.cuBound s ≤ s.cu →
    ∃ n s', runRet p n s = .exit s' ∧ sp.post s s' ∧ AbiOk (sp.writes s) s s' ∧
      s.cu - s'.cu ≤ sp.cuBound s

/-- The v3 region table under Mollusk (note §4.1; `harness_case` in
solana-compiler-builtins' `xtask/src/difftest.rs`): stack (64 frames), heap (32 KiB) and an input region of
`inputLen` bytes. There is no rodata region: our `.so` has no `PF_R` segment, and
`Program` carries none. -/
def v3Regions (inputLen : Nat) : List Region :=
  [{ start := mmStackStart, len := maxCallDepth * stackFrameSize, writable := true },
   { start := mmHeapStart, len := defaultHeapSize, writable := true },
   { start := mmInputStart, len := inputLen, writable := true }]

/-- A valid input region length for a 0-account instruction (note §4.4):
`48 + L + pad`, a multiple of 8, at least 48, inside its 4 GiB slot. -/
def ValidInputLen (n : Nat) : Prop := 48 ≤ n ∧ n % 8 = 0 ∧ n ≤ 2 ^ 32

/-- Necessary conditions for `s` to be the state right after a `call`/`callx` of a
run of `p` (see the module doc): inside a frame, below the depth limit, `r10` at the
base of frame `depth` (`mmStackStart + 4096 · (depth + 1)`), and the v3 region
table. `p` is not constrained further: the region table does not depend on it. -/
def CallEntry (_p : Program) (s : State) : Prop :=
  s.frames ≠ [] ∧ s.frames.length < maxCallDepth ∧
    s.regs 10 = mmStackStart + BitVec.ofNat 64 (stackFrameSize * (s.frames.length + 1)) ∧
    ∃ n, ValidInputLen n ∧ s.regions = v3Regions n

/-- A state that could be a call entry at `pc = entry` meets the precondition and has
enough CUs: the hypotheses of `Satisfies` are not contradictory. -/
def Spec.Feasible (p : Program) (entry : Nat) (sp : Spec) : Prop :=
  ∃ s, CallEntry p s ∧ s.pc = entry ∧ sp.pre s ∧ sp.cuBound s ≤ s.cu

/-- The CU bound does not read the meter. -/
def Spec.CuIndep (sp : Spec) : Prop :=
  ∀ s k, sp.cuBound { s with cu := k } = sp.cuBound s

/-- `Satisfies` with the non-vacuity checks (see the module doc). Builtin proofs
conclude this. -/
structure Verified (p : Program) (entry : Nat) (sp : Spec) : Prop where
  sat : Satisfies p entry sp
  feasible : sp.Feasible p entry
  cuIndep : sp.CuIndep

/-- Consequence rule: a stronger precondition, a weaker postcondition, a larger
footprint and a larger CU bound. -/
theorem Satisfies.mono {p : Program} {entry : Nat} {sp sp' : Spec}
    (h : Satisfies p entry sp)
    (hpre : ∀ s, sp'.pre s → sp.pre s)
    (hpost : ∀ s s', sp'.pre s → sp.post s s' → sp'.post s s')
    (hw : ∀ s a, sp'.pre s → sp.writes s a → sp'.writes s a)
    (hcu : ∀ s, sp'.pre s → sp.cuBound s ≤ sp'.cuBound s) :
    Satisfies p entry sp' := by
  intro s hp hpc hfr hc
  obtain ⟨n, s', hrun, hpo, hok, hb⟩ := h s (hpre s hp) hpc hfr (Nat.le_trans (hcu s hp) hc)
  exact ⟨n, s', hrun, hpost s s' hp hpo, hok.mono (hw s · hp), Nat.le_trans hb (hcu s hp)⟩

/-- Function summaries: a caller in state `c` whose step enters the function at
`entry` (pushing `callFrame c`, as `call`/`callx` do: `step_call`, `step_callx`)
gets, from the callee's spec, a return state `s'` that meets the spec and the ABI,
is back at `c.pc + 1` with `c`'s frames, `r6..r9` and `r10`, and from which the
caller's own run (cut at any depth `d' ≤` the caller's) continues: the callee's
steps take some fuel `n`, and any finished result from `s'` is the result from `c`. -/
theorem Satisfies.call {p : Program} {entry : Nat} {sp : Spec}
    (h : Satisfies p entry sp) {c s : State} {d' : Nat}
    (hstep : step p c = .next s) (hframes : s.frames = callFrame c :: c.frames)
    (hpc : s.pc = entry) (hpre : sp.pre s) (hcu : sp.cuBound s ≤ s.cu)
    (hd' : d' ≤ c.frames.length) :
    ∃ n s', sp.post s s' ∧ AbiOk (sp.writes s) s s' ∧ s.cu - s'.cu ≤ sp.cuBound s ∧
      s'.frames = c.frames ∧ s'.pc = c.pc + 1 ∧
      (∀ k : Fin 4, s'.regs ⟨6 + k.val, by omega⟩ = c.regs ⟨6 + k.val, by omega⟩) ∧
      s'.regs 10 = c.regs 10 ∧
      ∀ m r, r.Done → runDepth p d' m s' = r → runDepth p d' (n + m) c = r := by
  obtain ⟨n, s', hrun, hpo, hok, hb⟩ := h s hpre hpc (by simp [hframes]) hcu
  obtain ⟨hf', hpc', hr', hfp'⟩ := hok.caller hframes
  refine ⟨n + 1, s', hpo, hok, hb, hf', hpc', hr', hfp', fun m r hr hm => ?_⟩
  have hlen : s.frames.length = c.frames.length + 1 := by simp [hframes]
  have hl := runDepth_lift (d' := d') hrun (by omega) (Nat.le_refl _) (by omega)
    (by rw [hf']; exact hd') hm hr
  rw [Nat.add_right_comm]
  have hn : ¬ s.frames.length < d' := by omega
  simp only [runDepth, hstep, hn, ite_false]
  exact hl

end Sbpf
