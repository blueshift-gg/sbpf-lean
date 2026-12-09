import Sbpf.Symbolic

/-!
# A verified verification-condition generator

`vcs p entry sp a` turns a spec `sp` of the function at slot `entry` of `p`, plus
annotations `a` (loop invariants and variants, callee summaries), into a list of
proof obligations; `vcgen_sound` proves once that they imply `Satisfies p entry sp`.
A builtin proof states the spec and the annotations and discharges the obligations
with `vcgen_tac` (`Sbpf/VcgenTac.lean`).

## Cut points and paths

The cut points are the entry and the slots listed in `a.cuts` (each loop header needs
one, with an invariant `a.inv j` and a variant `a.variant j`). There is one
obligation per cut point `i`: from any state at `i` that meets `i`'s invariant, every
path of the function runs, without a fault, to the next cut point `j` (and meets
`j`'s invariant) or to the function's `exit` (and meets the post). The paths are not
enumerated ahead of time: `wpStep` executes symbolically from `i`, one instruction at
a time, splits at conditional jumps, and stops at the first cut point it reaches. So
the generator needs no trusted CFG: an unannotated loop is unrolled until the fuel
(`a.fuel` instructions per path) runs out, and the obligation becomes `False`.

## States in the obligations

Obligations quantify over the entry state `s0` (with `sp.pre s0`) and, at a cut point
`j`, over the state `cutState s0 s j`: any registers, memory and CU, but `s0`'s
frames, region table and return data, and `s0`'s `r10`. The soundness proof keeps
these as invariants of every real state of the function (`Frame0`): ordinary
instructions do not touch them (`Keeps`), a call returns with them (`AbiOk`), and
`wpInsn` refuses writes to `r10`. Symbolic execution tracks the CU exactly (each step
charges 1, as `step` does), but the obligations never need to: CU is accounted with
potentials (below).

## CU accounting: variants are CU potentials

The variant of a cut point is a **bound on the CUs the function still needs** from
there (through its `exit`); the entry's is `sp.cuBound s0`. Each path `i → j` must pay
its cost out of the difference: the obligation is `cost + variant_j ≤ variant_i`,
and `cost + 1 ≤ variant_i` (the `exit` included) on a path to the `exit`. The cost of
a path is its instruction count plus, for each call, the callee's `cuBound`. Since
every path costs at least 1, the variant strictly decreases along back edges, which
gives termination. A typical loop variant is `K * iterationsLeft + C`, with `K` at
least the cost of one iteration and `C` the cost from the header to the `exit`.

## Calls

A `call imm` or `callx` at slot `pc` needs a summary `a.calls pc = some cs`: the
callee's entry, spec and its `Satisfies` proof. The obligations at the call are: the
call really enters `cs.entry`, the call depth and `r10` leave room for a frame, the
callee's `pre`, the callee's footprint lies in the caller's, and the CU check
above. Then the path continues at `pc + 1` from **any** state that meets the callee's
post, with `r6..r10` restored (`contState`).

## What obligations do *not* know

The obligations see only `sp.pre s0` and `s0.pc = entry`. They do **not** receive the
`CallEntry` facts (`s0.frames ≠ []`, the v3 region table, `r10` at a frame base): the
soundness proof uses `s0.frames ≠ []` internally, but a `pre` must restate whatever
the paths need, for example `∃ n, s.regions = v3Regions n` for memory accesses, bounds
on `r10` for stack stores, `s.frames.length + 1 < maxCallDepth` and
`(s.regs 10).toNat + 4096 < 2 ^ 64` for calls. `Verified`'s `Feasible` check then
makes sure such a `pre` is still met by a real call entry.

## Syscalls

A `call imm` with `src = 0` and the hash of a modelled syscall is one step of the
path: the obligation is the syscall's footprint (`SysWrites`: the bytes it stores lie
in the caller's footprint or stack scratch), its success condition (`sysPre`: the
memory ranges translate, `sol_memcpy_`'s ranges do not overlap, …), and the path
from the state it leaves (`sysPost`), at cost `1 + sc.cost`. `sol_set_return_data`
is refused (`False`): it changes the return data, which `AbiOk` keeps. Any other
hash faults in the model, and its obligation is `False`.

## Cut points that are not loop headers

Any slot may be a cut point. A loop-free function with many sequential branches has
exponentially many paths; a cut point (with an invariant that carries what the rest
of the function needs, and a variant) at a join point cuts the obligation into a sum
instead of a product of paths.

## The `exit`

At an `exit`, the obligation is the post of the state after the `exit`
(`retState s0 s`: the caller's frame and `r6..r10`, from `s0`'s frame stack). `AbiOk`
then holds automatically: frames and registers by the semantics of `exit`, memory by
the footprint obligations of every store (`AllBytes`), and the rest by `Frame0`.
-/

namespace Sbpf

/-! ## Annotations -/

/-- A callee summary: the function at `entry` meets `spec`. -/
structure CallSpec (p : Program) where
  entry : Nat
  spec : Spec
  sat : Satisfies p entry spec

/-- A summary from a builtin's `Verified` theorem. -/
def CallSpec.ofVerified {p : Program} {entry : Nat} {sp : Spec} (h : Verified p entry sp) :
    CallSpec p := ⟨entry, sp, h.sat⟩

/-- The annotations of a function: its cut points (other than the entry) with their
invariants and variants, and the summaries of its call sites. -/
structure Annot (p : Program) where
  /-- The cut points (loop headers). A slot listed here stops every path that reaches
  it. -/
  cuts : List Nat := []
  /-- Invariant at a cut point, on the entry state and the current state. A cut point
  without one has invariant `True`. -/
  inv : Nat → Option (State → State → Prop) := fun _ => none
  /-- Variant at a cut point: an upper bound on the CUs used from there through the
  `exit` (see the module doc). A cut point without one has variant `0`. -/
  variant : Nat → Option (State → State → Nat) := fun _ => none
  /-- Callee summary at a call site (`call imm`/`callx` slot). -/
  calls : Nat → Option (CallSpec p) := fun _ => none
  /-- The maximum number of instructions on one path between cut points. -/
  fuel : Nat := 1000

def Annot.invAt {p : Program} (a : Annot p) (j : Nat) (s0 s : State) : Prop :=
  (a.inv j).elim True fun f => f s0 s

def Annot.varAt {p : Program} (a : Annot p) (j : Nat) (s0 s : State) : Nat :=
  (a.variant j).elim 0 fun f => f s0 s

/-! ## States -/

/-- Where the function whose entry state is `s0` may store: its footprint and its
stack scratch (`AbiOk`). -/
def Footprint (sp : Spec) (s0 : State) (x : BitVec 64) : Prop :=
  sp.writes s0 x ∨ stackScratch s0 x

/-- A frame with all fields zero (never used: real entry states have a frame). -/
def Frame.zero : Frame := ⟨0, fun _ => 0, 0⟩

/-- The state after an `exit` in state `s` (already metered) of the function whose
entry state is `s0`: `s0`'s innermost frame popped and `r6..r10` restored from it. -/
def retState (s0 s : State) : State :=
  let f := s0.frames.headD Frame.zero
  { s with
    regs := fun r =>
      if r.val = 6 then f.savedRegs 0 else if r.val = 7 then f.savedRegs 1
      else if r.val = 8 then f.savedRegs 2 else if r.val = 9 then f.savedRegs 3
      else if r.val = 10 then f.savedFp else s.regs r
    frames := s0.frames.tail
    pc := f.retPc }

/-- The state after a call made in state `s` returns in state `t`: `t`'s `r0..r5`,
memory, CU, log and syscall state (`env` too, which never changes), `s`'s `r6..r10`, at
the next slot. -/
def contState (s0 s t : State) : State :=
  { s0 with regs := fun r => if 6 ≤ r.val then s.regs r else t.regs r, mem := t.mem,
            cu := t.cu, pc := s.pc + 1, env := t.env, log := t.log, sys := t.sys }

/-- A state at cut point `j` of the function whose entry state is `s0`: `s`'s
registers (but `s0`'s `r10`), memory, CU, log and syscall state (and `env`). -/
def cutState (s0 s : State) (j : Nat) : State :=
  { s0 with regs := fun r => if r.val = 10 then s0.regs 10 else s.regs r, mem := s.mem,
            cu := s.cu, pc := j, env := s.env, log := s.log, sys := s.sys }

/-! ## The generator -/

section Gen

variable (p : Program) (sp : Spec) (a : Annot p) (s0 : State) (P : Nat)

/-- After a step to `t` with path cost `acc`: stop at a cut point (pay the variant,
meet the invariant) or continue with `rec`. -/
def wpNext (rec : State → Nat → Prop) (t : State) (acc : Nat) : Prop :=
  if t.pc ∈ a.cuts then acc + a.varAt t.pc s0 t ≤ P ∧ a.invAt t.pc s0 t else rec t acc

/-- The obligation of a call to `cs` by the instruction `i` in state `s`, with path
cost `acc` so far and continuation `next`. -/
def wpCall (next : State → Nat → Prop) (s : State) (acc : Nat) (i : Insn) (cs : CallSpec p) :
    Prop :=
  let sE := enterState s cs.entry
  let target : Int := (s.pc : Int) + 1 + i.imm.toInt
  (if i.opc = 0x85 then i.src.val = 1 ∧ 0 ≤ target ∧ target.toNat = cs.entry
   else ((s.reg i.dst - p.vaddr) / 8).toNat = cs.entry) ∧
  (decode p.text cs.entry).isSome ∧
  s.frames.length + 1 ≠ maxCallDepth ∧
  (s.regs 10).toNat + stackFrameSize < 2 ^ 64 ∧
  cs.spec.pre sE ∧
  acc + 1 + cs.spec.cuBound sE ≤ P ∧
  (∀ x, cs.spec.writes sE x → Footprint sp s0 x) ∧
  ∀ t : State, cs.spec.post sE (contState s0 s t) →
    next (contState s0 s t) (acc + 1 + cs.spec.cuBound sE)

/-- The obligation of the syscall `sc` in state `s` (path cost `acc` so far,
continuation `next`): its footprint, its body's own checks, and the path from the
state after it, at cost `1 + sc.cost` (the `call` and the syscall's charge). -/
def wpSys (next : State → Nat → Prop) (s : State) (acc : Nat) (sc : Syscall) : Prop :=
  let s1 : State := { s with cu := s.cu - 1 }
  let s2 : State := { s1 with cu := s1.cu - sc.cost s1 }
  SysWrites (Footprint sp s0) sc s2 ∧ sysPre sc s2 ∧
  next { sysPost sc s2 with pc := (sysPost sc s2).pc + 1 } (acc + 1 + sc.cost s1)

/-- The obligation of the instruction at `s.pc`, with path cost `acc` so far and
continuation `next`. -/
def wpBody (next : State → Nat → Prop) (s : State) (acc : Nat) : Prop :=
  optK (decode p.text s.pc) fun d =>
    let i := d.1
    let s1 : State := { s with cu := s.cu - 1 }
    if i.opc = 0x95 then acc + 1 ≤ P ∧ sp.post s0 (retState s0 s1)
    else if i.opc = 0x85 ∧ i.src.val = 0 then
      optK (syscallOfHash i.imm.toUInt32) (wpSys sp s0 next s acc)
    else if i.opc = 0x85 ∨ i.opc = 0x8d then
      optK (a.calls s.pc) (wpCall p sp s0 P next s acc i)
    else wpInsn (Footprint sp s0) s1 i fun t => next t (acc + 1)

/-- Symbolic execution from `s` with path cost `acc`, for at most `fuel`
instructions, until a cut point or the `exit`. `P` is the variant of the cut point
the path started at. -/
def wpStep : Nat → State → Nat → Prop
  | 0, _, _ => False
  | fuel + 1, s, acc => wpBody p sp a s0 P (wpNext p a s0 P (wpStep fuel)) s acc

end Gen

/-- One unfolding of `wpStep`, for `simp`: only a fully applied `wpStep` (a concrete
state) unfolds, never the partial application inside `wpNext`. -/
theorem wpStep_succ (p : Program) (sp : Spec) (a : Annot p) (s0 : State) (P n : Nat)
    (s : State) (acc : Nat) :
    wpStep p sp a s0 P (n + 1) s acc =
      wpBody p sp a s0 P (wpNext p a s0 P (wpStep p sp a s0 P n)) s acc := rfl

/-- Every cut point has an invariant and a variant. Not needed for soundness (a
missing one is `True`/`0`), but a cut point without a variant can never pay for its
paths, so `vcs` asks for it first and `vcgen_tac` reports it by name. -/
def CutsAnnotated {p : Program} (a : Annot p) : Prop :=
  ∀ j ∈ a.cuts, (a.inv j).isSome = true ∧ (a.variant j).isSome = true

/-- The verification conditions: the annotation check, one for the entry and one per
cut point. -/
def vcs (p : Program) (entry : Nat) (sp : Spec) (a : Annot p) : List Prop :=
  CutsAnnotated a ::
  (∀ s0 : State, sp.pre s0 → s0.pc = entry →
    wpStep p sp a s0 (sp.cuBound s0) a.fuel { s0 with pc := entry } 0) ::
  a.cuts.map fun j => ∀ s0 : State, sp.pre s0 → s0.pc = entry → ∀ s : State,
    a.invAt j s0 (cutState s0 s j) →
    wpStep p sp a s0 (a.varAt j s0 (cutState s0 s j)) a.fuel (cutState s0 s j) 0

/-! ## Soundness -/

/-- The run from `s` returns from the function whose entry state is `s0`, meeting
`sp`. -/
def Reach (p : Program) (sp : Spec) (s0 s : State) : Prop :=
  ∃ n s', runDepth p s0.frames.length n s = .exit s' ∧ sp.post s0 s' ∧
    AbiOk (sp.writes s0) s0 s' ∧ s0.cu - s'.cu ≤ sp.cuBound s0

/-- What every state of the function whose entry state is `s0` keeps from `s0`. -/
structure Frame0 (sp : Spec) (s0 s : State) : Prop where
  frames : s.frames = s0.frames
  regions : s.regions = s0.regions
  returnData : s.returnData = s0.returnData
  r10 : s.regs 10 = s0.regs 10
  mem : ∀ x, ¬ Footprint sp s0 x → s.mem x = s0.mem x

theorem State.ext' {s t : State} (hr : s.regs = t.regs) (hpc : s.pc = t.pc)
    (hm : s.mem = t.mem) (hf : s.frames = t.frames) (hc : s.cu = t.cu)
    (hg : s.regions = t.regions) (hd : s.returnData = t.returnData) (he : s.env = t.env)
    (hl : s.log = t.log) (hs : s.sys = t.sys) : s = t := by
  cases s; cases t; simp_all

theorem cutState_eq {sp : Spec} {s0 t : State} (h : Frame0 sp s0 t) :
    cutState s0 t t.pc = t := by
  refine State.ext' ?_ rfl rfl h.frames.symm rfl h.regions.symm h.returnData.symm rfl rfl rfl
  funext r
  simp only [cutState]
  split
  · rename_i hr
    have : r = 10 := Fin.ext hr
    subst this; exact h.r10.symm
  · rfl

/-- `step` runs `exec` on the metered state. -/
theorem step_eq_exec {p : Program} {s : State} {i : Insn} {k : Nat} (hcu : s.cu ≠ 0)
    (hd : decode p.text s.pc = some (i, k)) :
    step p s = exec p { s with cu := s.cu - 1 } i := by
  have hsz := decode_some_size hd
  simp only [step, hcu, ite_false]
  simp only [hsz, ite_false, hd]

theorem decode_some_bound {text : ByteArray} {pc : Nat} {d : Insn × Nat}
    (h : decode text pc = some d) : 8 * pc + 8 ≤ text.size := by
  unfold decode at h
  split at h
  · assumption
  · simp at h

theorem Frame.headD_cons (f : Frame) (F : List Frame) : (f :: F).headD Frame.zero = f := rfl

/-- `exit` in a called function pops its frame: the result is `retState`. -/
theorem exec_exit_pop {p : Program} {s0 s : State} {i : Insn} (hi : i.opc = 0x95)
    (hf : s.frames = s0.frames) (hne : s0.frames ≠ []) :
    exec p s i = .next (retState s0 s) := by
  obtain ⟨f, F, hF⟩ := List.exists_cons_of_ne_nil hne
  have hc : opcCls i.opc = .jmp := by rw [hi]; rfl
  have hn : i.opc.toNat = 0x95 := by rw [hi]; rfl
  unfold exec
  simp only [hc, hn, hf, hF]
  congr 1
  refine State.ext' ?_ ?_ rfl ?_ rfl rfl rfl rfl rfl rfl
  · funext r
    unfold retState
    rw [hF]
    match r with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩
    | ⟨9, _⟩ | ⟨10, _⟩ => rfl
  · unfold retState; rw [hF]; rfl
  · unfold retState; rw [hF]; rfl

theorem retState_frames {s0 s : State} {f : Frame} {F : List Frame} (hF : s0.frames = f :: F) :
    (retState s0 s).frames = F := by
  unfold retState; rw [hF]; rfl

theorem retState_pc {s0 s : State} {f : Frame} {F : List Frame} (hF : s0.frames = f :: F) :
    (retState s0 s).pc = f.retPc := by
  unfold retState; rw [hF]; rfl

theorem retState_saved {s0 s : State} {f : Frame} {F : List Frame} (hF : s0.frames = f :: F)
    (k : Fin 4) : (retState s0 s).regs ⟨6 + k.val, by omega⟩ = f.savedRegs k := by
  unfold retState; rw [hF]
  match k with
  | 0 | 1 | 2 | 3 => rfl

theorem retState_fp {s0 s : State} {f : Frame} {F : List Frame} (hF : s0.frames = f :: F) :
    (retState s0 s).regs 10 = f.savedFp := by
  unfold retState; rw [hF]; rfl

section Sound

variable {p : Program} {sp : Spec} {a : Annot p} {s0 : State}

/-- Every path pays at least one CU out of its potential `P`. -/
theorem wpBody_budget {P : Nat} {next : State → Nat → Prop} {s : State} {acc : Nat}
    (hn : ∀ t acc', next t acc' → acc' ≤ P) (h : wpBody p sp a s0 P next s acc) :
    acc < P := by
  unfold wpBody at h
  obtain ⟨⟨i, k⟩, -, h⟩ := optK_exists h
  simp only at h
  split at h
  · omega
  split at h
  · obtain ⟨sc, -, h⟩ := optK_exists h
    have := hn _ _ h.2.2
    omega
  split at h
  · obtain ⟨cs, -, h⟩ := optK_exists h
    unfold wpCall at h
    omega
  · rename_i h95 hsys hcall
    obtain ⟨t, -, ht, -⟩ := wpInsn_sound (p := p) h
      (fun e => hcall (Or.inl e)) (fun e => hcall (Or.inr e)) h95
    have := hn _ _ ht
    omega

theorem wpStep_budget {P : Nat} : ∀ {fuel : Nat} {s : State} {acc : Nat},
    wpStep p sp a s0 P fuel s acc → acc < P
  | 0, _, _, h => h.elim
  | fuel + 1, _, _, h => by
    apply wpBody_budget _ h
    intro t acc' ht
    unfold wpNext at ht
    split at ht
    · omega
    · exact Nat.le_of_lt (wpStep_budget ht)

theorem wpNext_budget {P fuel : Nat} {t : State} {acc : Nat}
    (h : wpNext p a s0 P (wpStep p sp a s0 P fuel) t acc) : acc ≤ P := by
  unfold wpNext at h
  split at h
  · omega
  · exact Nat.le_of_lt (wpStep_budget h)

/-- A step of the function's own frame continues its run. -/
theorem Reach.of_step {s t : State} (hst : step p s = .next t)
    (ht : t.frames = s0.frames) (h : Reach p sp s0 t) : Reach p sp s0 s := by
  obtain ⟨n, s', hrun, rest⟩ := h
  refine ⟨n + 1, s', ?_, rest⟩
  simp only [runDepth, hst, ht, Nat.lt_irrefl, ite_false]
  exact hrun

/-- The path lemma: an obligation `wpStep … P fuel s acc` of a real state `s` that
keeps `Frame0` and has the CU budget, gives a return meeting the spec, provided every
cut point reached with a smaller potential does. -/
theorem wpStep_sound (hne : s0.frames ≠ []) {P : Nat}
    (hcut : ∀ t, t.pc ∈ a.cuts → a.varAt t.pc s0 t < P → Frame0 sp s0 t →
      a.invAt t.pc s0 t → a.varAt t.pc s0 t ≤ t.cu →
      s0.cu - t.cu + a.varAt t.pc s0 t ≤ sp.cuBound s0 → Reach p sp s0 t) :
    ∀ {fuel : Nat} {s : State} {acc : Nat}, wpStep p sp a s0 P fuel s acc →
      Frame0 sp s0 s → P ≤ acc + s.cu → s0.cu - s.cu + (P - acc) ≤ sp.cuBound s0 →
      Reach p sp s0 s
  | 0, _, _, h, _, _, _ => h.elim
  | fuel + 1, s, acc, h, hF, hb1, hb2 => by
    have hacc := wpStep_budget h
    have hcu : s.cu ≠ 0 := by omega
    -- After a step to `t` (at cost `c ≥ 1` so far), `wpNext` gives the rest.
    have hnext : ∀ t acc', wpNext p a s0 P (wpStep p sp a s0 P fuel) t acc' → 0 < acc' →
        Frame0 sp s0 t → P ≤ acc' + t.cu → s0.cu - t.cu + (P - acc') ≤ sp.cuBound s0 →
        Reach p sp s0 t := by
      intro t acc' ht hpos hFt hb1' hb2'
      unfold wpNext at ht
      split at ht
      · rename_i hmem
        obtain ⟨hv, hinv⟩ := ht
        exact hcut t hmem (by omega) hFt hinv (by omega) (by omega)
      · exact wpStep_sound hne hcut ht hFt hb1' hb2'
    simp only [wpStep] at h
    unfold wpBody at h
    obtain ⟨⟨i, k⟩, hd, h⟩ := optK_exists h
    simp only at h
    have hstep := step_eq_exec (p := p) hcu hd
    split at h
    · -- exit
      rename_i h95
      obtain ⟨hc, hpost⟩ := h
      have he := exec_exit_pop (p := p) (s0 := s0) (s := { s with cu := s.cu - 1 }) h95
        hF.frames hne
      rw [he] at hstep
      obtain ⟨f, F, hFs⟩ := List.exists_cons_of_ne_nil hne
      refine ⟨1, _, ?_, hpost, ?_, ?_⟩
      · simp only [runDepth, hstep, retState_frames hFs, hFs, List.length_cons,
          Nat.lt_succ_self, ite_true]
      · refine ⟨f, ?_, retState_pc hFs, retState_saved hFs, retState_fp hFs, ?_, ?_, ?_⟩
        · rw [retState_frames hFs, hFs]
        · intro x hw hs
          exact hF.mem x (fun hx => hx.elim hw hs)
        · exact hF.regions
        · exact hF.returnData
      · simp only [retState]; omega
    split at h
    · -- syscall
      rename_i h95 hsys
      obtain ⟨sc, hsc, h⟩ := optK_exists h
      obtain ⟨hw, hpre, hk⟩ := h
      have hbody := Syscall.body_ok hpre
      generalize sysPost sc _ = t at hbody hk
      have hle := wpNext_budget hk
      have hkeep := Syscall.body_keeps hw hpre hbody
      have hex : step p s = .next { t with pc := t.pc + 1 } := by
        rw [hstep]
        have hc : opcCls i.opc = .jmp := by rw [hsys.1]; rfl
        have hn : i.opc.toNat = 0x85 := by rw [hsys.1]; rfl
        unfold exec
        simp only [hc, hn, hsys.2, ite_true, hsc]
        have hcost : ¬ ({ s with cu := s.cu - 1 } : State).cu < sc.cost { s with cu := s.cu - 1 } := by
          simp only; omega
        have hm : sc.isMem = true := by
          cases sc <;> first | rfl | exact absurd hpre (by simp [sysPre])
        simp only [stepWith, Syscall.run_of_body hm hcost hbody, State.advance]
      have hFt : Frame0 sp s0 { t with pc := t.pc + 1 } :=
        ⟨by rw [← hF.frames]; exact hkeep.frames, by rw [← hF.regions]; exact hkeep.regions,
         by rw [← hF.returnData]; exact hkeep.returnData, by rw [← hF.r10]; exact hkeep.r10,
         fun x hx => by
           show t.mem x = s0.mem x
           rw [hkeep.mem x hx]; exact hF.mem x hx⟩
      have htcu : t.cu = s.cu - 1 - sc.cost { s with cu := s.cu - 1 } := hkeep.cu
      exact Reach.of_step hex hFt.frames
        (hnext _ _ hk (by omega) hFt (by simp only; omega) (by simp only; omega))
    split at h
    · -- call / callx
      rename_i h95 hsys hcall
      obtain ⟨cs, -, h⟩ := optK_exists h
      unfold wpCall at h
      obtain ⟨htgt, hin, hdepth, hfp, hpre, hcb, hw, hk⟩ := h
      have hin' : inProgram p cs.entry = true := by
        obtain ⟨⟨j, kk⟩, hj⟩ := Option.isSome_iff_exists.mp hin
        have := decode_some_bound hj
        simp [inProgram]; omega
      -- The call enters `cs.entry`.
      have henter : step p s = .next (enterState s cs.entry) := by
        split at htgt
        · rename_i h85
          obtain ⟨hsrc, hpos, heq⟩ := htgt
          have := step_call (p := p) (c := s) hcu hd h85 (Fin.ext hsrc) hpos
            (by rw [heq]; exact hin') hdepth
          rw [heq] at this; exact this
        · rename_i h85
          have h8d : i.opc = 0x8d := by
            rcases hcall with h | h
            · exact absurd h h85
            · exact h
          have := step_callx (p := p) (c := s) hcu hd h8d (by rw [htgt]; exact hin') hdepth
          rw [htgt] at this; exact this
      have hcbE : cs.spec.cuBound (enterState s cs.entry) ≤ (enterState s cs.entry).cu := by
        simp only [enterState_cu]; omega
      obtain ⟨n, s', hpost, habi, hcb', hf', hpc', hr', hfp', hcont⟩ :=
        cs.sat.call (d' := s0.frames.length) henter rfl rfl hpre hcbE
          (by rw [hF.frames]; exact Nat.le_refl _)
      obtain ⟨g, hg1, -, -, -, hmem', hrg', hrd'⟩ := habi
      -- The return state is `contState s0 s s'`.
      have hs' : contState s0 s s' = s' := by
        refine State.ext' ?_ hpc'.symm rfl (by simp [contState, hf', hF.frames]) rfl
          (by rw [hrg']; exact hF.regions.symm)
          (by rw [hrd']; exact hF.returnData.symm) rfl rfl rfl
        funext r
        simp only [contState]
        split
        · rename_i hr
          match r, hr with
          | ⟨6, _⟩, _ => exact (hr' 0).symm
          | ⟨7, _⟩, _ => exact (hr' 1).symm
          | ⟨8, _⟩, _ => exact (hr' 2).symm
          | ⟨9, _⟩, _ => exact (hr' 3).symm
          | ⟨10, _⟩, _ => exact hfp'.symm
        · rfl
      rw [← hs'] at hpost
      have hreach : Reach p sp s0 s' := by
        apply hnext _ _ (hs' ▸ hk s' hpost) (by omega)
        · refine ⟨by rw [hf', hF.frames], by rw [hrg']; exact hF.regions,
            by rw [hrd']; exact hF.returnData, by rw [hfp']; exact hF.r10, fun x hx => ?_⟩
          have hsE : ¬ stackScratch (enterState s cs.entry) x := by
            intro hsc
            have := stackScratch_enter hfp hsc
            apply hx; right
            unfold stackScratch at this ⊢
            rw [← hF.r10]; exact this
          rw [hmem' x (fun hwx => hx (hw x hwx)) hsE]
          exact hF.mem x hx
        · simp only [enterState_cu] at hcb'; omega
        · simp only [enterState_cu] at hcb'; omega
      obtain ⟨m, s'', hrun, rest⟩ := hreach
      exact ⟨n + m, s'', hcont m _ trivial hrun, rest⟩
    · -- an ordinary instruction
      rename_i h95 hsys hcall
      obtain ⟨t, hex, hk, hkeep⟩ := wpInsn_sound (p := p) h
        (fun e => hcall (Or.inl e)) (fun e => hcall (Or.inr e)) h95
      rw [hex] at hstep
      have hFt : Frame0 sp s0 t :=
        ⟨by rw [hkeep.frames]; exact hF.frames, by rw [hkeep.regions]; exact hF.regions,
         by rw [hkeep.returnData]; exact hF.returnData, by rw [hkeep.r10]; exact hF.r10,
         fun x hx => by rw [hkeep.mem x hx]; exact hF.mem x hx⟩
      have htcu : t.cu = s.cu - 1 := hkeep.cu
      exact Reach.of_step hstep hFt.frames
        (hnext t _ hk (by omega) hFt (by omega) (by omega))

/-- Every cut point state with the CU budget returns meeting the spec (induction on
the potential). -/
theorem cut_sound (hall : ∀ φ ∈ vcs p entry sp a, φ) (hpre : sp.pre s0)
    (hpc : s0.pc = entry) (hne : s0.frames ≠ []) :
    ∀ Q t, t.pc ∈ a.cuts → a.varAt t.pc s0 t < Q → Frame0 sp s0 t →
      a.invAt t.pc s0 t → a.varAt t.pc s0 t ≤ t.cu →
      s0.cu - t.cu + a.varAt t.pc s0 t ≤ sp.cuBound s0 → Reach p sp s0 t := by
  intro Q
  induction Q with
  | zero => intro t _ h; omega
  | succ Q ih =>
    intro t hmem hlt hF hinv hv1 hv2
    have hvc := hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hmem)))
    have := hvc s0 hpre hpc t
    rw [cutState_eq hF] at this
    exact wpStep_sound hne (fun t' hm hl hF' hi h1 h2 => ih t' hm (by omega) hF' hi h1 h2)
      (this hinv) hF (by omega) (by omega)

end Sound

/-- **Soundness of the VC generator.** -/
theorem vcgen_sound {p : Program} {entry : Nat} {sp : Spec} {a : Annot p}
    (h : ∀ φ ∈ vcs p entry sp a, φ) : Satisfies p entry sp := by
  intro s0 hpre hpc hne hcu
  have hvc := h _ (List.mem_cons_of_mem _ List.mem_cons_self) s0 hpre hpc
  have he : ({ s0 with pc := entry } : State) = s0 := by cases s0; simp_all
  rw [he] at hvc
  obtain ⟨n, s', hrun, hpost, habi, hb⟩ :=
    wpStep_sound hne (fun t hm _ hF hi h1 h2 => cut_sound h hpre hpc hne _ t hm (Nat.lt_succ_self _) hF hi h1 h2)
      hvc ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩ (by omega) (by omega)
  exact ⟨n, s', hrun, hpost, habi, hb⟩

/-- `Verified` from the obligations and the two non-vacuity checks. -/
theorem vcgen_verified {p : Program} {entry : Nat} {sp : Spec} {a : Annot p}
    (h : ∀ φ ∈ vcs p entry sp a, φ) (hfeas : sp.Feasible p entry) (hcu : sp.CuIndep) :
    Verified p entry sp :=
  ⟨vcgen_sound h, hfeas, hcu⟩

end Sbpf

namespace Sbpf

/-- The conjunction of a list of propositions (`True` for `[]`, no trailing `True`). -/
def allProps : List Prop → Prop
  | [] => True
  | [φ] => φ
  | φ :: rest => φ ∧ allProps rest

theorem allProps_forall : ∀ {l : List Prop}, allProps l → ∀ φ ∈ l, φ
  | [], _, _, h => by simp at h
  | [ψ], h, φ, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h
    · simp at hm
  | ψ :: χ :: rest, h, φ, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact allProps_forall h.2 φ hm

/-- `vcgen_sound` with the obligations as one conjunction. -/
theorem vcgen_sound' {p : Program} {entry : Nat} {sp : Spec} {a : Annot p}
    (h : allProps (vcs p entry sp a)) : Satisfies p entry sp :=
  vcgen_sound (allProps_forall h)

/-- `vcgen_verified` with the obligations as one conjunction. -/
theorem vcgen_verified' {p : Program} {entry : Nat} {sp : Spec} {a : Annot p}
    (h : allProps (vcs p entry sp a)) (hfeas : sp.Feasible p entry) (hcu : sp.CuIndep) :
    Verified p entry sp :=
  ⟨vcgen_sound' h, hfeas, hcu⟩

end Sbpf
