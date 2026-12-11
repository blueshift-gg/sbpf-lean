import Lean
import Sbpf.Vcgen

/-!
# `vcgen_tac`: discharging the obligations of `vcs`

## The decode simproc

`Sbpf.reduceDecode` rewrites `decode text pc`, for a literal `pc`, to the decoded
instruction. It evaluates `decodeV` of the text's `TextView` with the compiled code
(`evalExpr`), and proves the result in the kernel by `decide` on `decodeV size byte
pc` alone, so only the bytes of that slot (and the next, for `lddw`) are ever
normalized. To find a view it tries the text term, then unfolds it step by step
(`Program.text prog` → `text` → `ofChunks …`), so a generated program
(`Builtins.Generated.program`) is decoded through `TextView.ofChunks` with no setup.
A text with no better view uses `TextView.default` (the kernel then normalizes the
whole `ByteArray`: fine for small hand-assembled programs only).

## The tactic

`vcgen_tac (a := annot) [lemmas]` on `Satisfies p entry sp`:

1. `apply vcgen_sound'`, and split `allProps (vcs …)` into one goal per cut point;
2. `simp` with the generator's definitions, the decode simproc, the register and
   memory lemmas and `lemmas` (which must unfold the spec and the annotation):
   this executes every path symbolically, so each goal becomes a conjunction of
   path conditions ⇒ facts about `BitVec 64` registers, `Mem` reads and writes, and
   `Nat` CU sums;
3. `vcgen_split` (implications, conjunctions, leftover `if`s), `vcgen_destruct`
   (`∧`/`∃` hypotheses), `vcgen_canon` (one term per `Fin` literal);
4. on each goal, `vcgen_solve`: `omega`, `bv_omega`, `simp_all` with them, and
   no `bv_decide` (see `vcgen_solve`).

`vcgen_unfold` stops after step 2, `vcgen_obligations`/`vcgen_discharge` do steps 2
and 2–4 on a goal `allProps (vcs …)` (for `vcgen_verified'`).

Pitfalls this file works around (each found on the tests):

* `simp` must never rewrite under a continuation whose state is a bound variable
  (it would unfold `wpStep` symbolically, without a known pc, exponentially):
  `optK`, `wpE` and `wpInsn` have congruence lemmas that leave the continuation
  alone, and `wpStep_succ` only unfolds a fully applied `wpStep`.
* Branches are implications, not `if`s: an `ite` on a symbolic condition makes the
  kernel compare `Decidable` instances, which blew up exponentially in the number of
  branches.
* `BitVec.toNat_add`/`sub`/`mul` are `rfl` lemmas; used definitionally with a large
  literal operand they make the kernel evaluate `Nat.add` in unary. Non-`rfl` copies
  (`toNat_add'`, …) replace them.
* A `Fin` literal's `NeZero` proof differs between the user's spec and the terms
  `simp` builds, so `omega`/`bv_decide` saw two atoms for one register
  (`vcgen_canon`); `(k : Fin n).val` needs `reduceFinValLit`.
* The register file stays flat (`regsOf`), else every write wraps it in one more
  closure and long paths go quadratic.
-/

namespace Sbpf

open Lean Meta

instance : ToExpr Insn where
  toExpr i := mkAppN (mkConst ``Insn.mk)
    #[toExpr i.opc, toExpr i.dst, toExpr i.src, toExpr i.off, toExpr i.imm, toExpr i.immHi]
  toTypeExpr := mkConst ``Insn

unsafe def evalDecodeUnsafe (e : Expr) : MetaM (Option (Insn × Nat)) := do
  evalExpr (Option (Insn × Nat)) (← inferType e) e

@[implemented_by evalDecodeUnsafe]
opaque evalDecode (e : Expr) : MetaM (Option (Insn × Nat))

/-- A `TextView` instance for `t` other than the default one, unfolding `t` (at most
`fuel` times) until one is found: the unfolded text and the instance. -/
partial def findView (t : Expr) (fuel : Nat := 8) : MetaM (Option (Expr × Expr)) :=
  withTransparency .default do
  let cls := mkApp (mkConst ``TextView) t
  if let .some inst ← trySynthInstance cls then
    unless inst.getAppFn.constName? == some ``TextView.default do
      return some (t, inst)
  if fuel = 0 then return none
  -- `Program.text P`: unfold `P` and project.
  if t.isAppOfArity ``Program.text 1 then
    let P := t.appArg!
    if let some P' ← unfoldDefinition? P then
      let t' ← whnfR (mkApp (mkConst ``Program.text) P')
      return ← findView t' (fuel - 1)
    return none
  if let some t' ← unfoldDefinition? t then
    return ← findView (← whnfCore t') (fuel - 1)
  return none

/-- `decode text pc = d` for a literal `pc`, proved in the kernel through a
`TextView`. -/
simproc_decl reduceDecode (decode _ _) := fun e => do
  let_expr decode text pcE ← e | return .continue
  let some _ ← Nat.fromExpr? pcE | return .continue
  let (text', inst) ← match ← findView text with
    | some r => pure r
    | none => pure (text, mkApp (mkConst ``TextView.default) text)
  let size := mkApp2 (mkConst ``TextView.size) text' inst
  let byte := mkApp2 (mkConst ``TextView.byte) text' inst
  let lhsV := mkApp3 (mkConst ``decodeV) size byte pcE
  let val ← evalDecode lhsV
  let rhs := toExpr val
  let eqV ← mkEq lhsV rhs
  let dec ← synthInstance (mkApp (mkConst ``Decidable) eqV)
  let pfV := mkApp3 (mkConst ``of_decide_eq_true) eqV dec
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
  let pf0 := mkApp3 (mkConst ``TextView.decode_eq) text' inst pcE
  let pf ← mkEqTrans pf0 pfV
  let pf ← mkExpectedTypeHint pf (← mkEq e rhs)
  return .done { expr := rhs, proof? := some pf }

/-- `(k : Fin n).val` for literals `k` and `n` is `k % n` (definitionally; `simp` has
lemmas only for `0`, `1`, …, so `(9 : Fin 16).val` would stay stuck). -/
simproc_decl reduceFinValLit (Fin.val _) := fun e => do
  let_expr Fin.val _ x ← e | return .continue
  let_expr OfNat.ofNat ty litE _ ← x | return .continue
  let some k := litE.rawNatLit? | return .continue
  let ty ← whnfR ty
  let_expr Fin nE ← ty | return .continue
  let some n ← (evalNat nE).run | return .continue
  if n = 0 then return .continue
  return .done { expr := mkNatLit (k % n) }

unsafe def evalNatUnsafe (e : Expr) : MetaM Nat := evalExpr Nat (mkConst ``Nat) e

@[implemented_by evalNatUnsafe]
opaque evalClosedNat (e : Expr) : MetaM Nat

/-- `o.getD d : Nat` for a closed `o` (e.g. `(Builtins.Generated.entry "negdf2").getD 0`):
the literal, proved by `decide` in the kernel. So a theorem may name its entry slot
through `Entries.entry` and `vcgen_tac` still sees a literal pc. -/
simproc_decl reduceClosedGetD (Option.getD _ _) := fun e => do
  let_expr Option.getD ty _ _ ← e | return .continue
  unless (← whnfR ty).isConstOf ``Nat do return .continue
  if e.hasFVar || e.hasMVar then return .continue
  let v ← evalClosedNat e
  let rhs := mkNatLit v
  let eq ← mkEq e rhs
  let dec ← synthInstance (mkApp (mkConst ``Decidable) eq)
  let pf := mkApp3 (mkConst ``of_decide_eq_true) eq dec
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
  return .done { expr := rhs, proof? := some pf }

unsafe def evalInt32Unsafe (e : Expr) : MetaM Int32 := evalExpr Int32 (mkConst ``Int32) e

@[implemented_by evalInt32Unsafe]
opaque evalInt32 (e : Expr) : MetaM Int32

/-- `Int32.toUInt32` of a closed `Int32` (a syscall hash in `imm`): the `UInt32`
literal, definitionally. -/
simproc_decl reduceInt32ToUInt32 (Int32.toUInt32 _) := fun e => do
  let_expr Int32.toUInt32 x ← e | return .continue
  if x.hasFVar || x.hasMVar then return .continue
  let v ← evalInt32 x
  return .done { expr := toExpr v.toUInt32 }

/-- The canonical form of a `Fin` literal (see `vcgen_canon`), or `none`. -/
def canonFinLit? (e : Expr) : MetaM (Option Expr) := do
  let_expr OfNat.ofNat ty litE _ ← e | return none
  let some k := litE.rawNatLit? | return none
  let ty ← whnfR ty
  let_expr Fin nE ← ty | return none
  let some n ← (evalNat nE).run | return none
  let ty' := mkApp (mkConst ``Fin) (mkNatLit n)
  let inst' ← synthInstance (mkApp2 (mkConst ``OfNat [0]) ty' (mkRawNatLit k))
  let e' := mkApp3 (mkConst ``OfNat.ofNat [0]) ty' (mkRawNatLit k) inst'
  return if e' == e then none else some e'

/-- Rewrite every `Fin` literal (`Reg` ones included) to one canonical term. -/
def canonFin (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    match ← canonFinLit? e with
    | some e' => return .done e'
    | none => return .continue)

end Sbpf

open Lean Elab Tactic Meta in
/-- Canonical `Fin` literals in the goal and every hypothesis. A literal `k : Fin n`
carries a `NeZero n` proof that differs between the user's spec (an auxiliary
`_proof_i` of its definition) and the terms `simp` builds, so `omega` and `bv_decide`
would see `s.regs 1` twice, as two different atoms. This replaces each one, up to
definitional equality (proof irrelevance), by the form `synthInstance` gives at the
type `Fin n` with `n` a literal. -/
elab "vcgen_canon" : tactic => do
  liftMetaTactic fun g => do
    let mut g ← g.replaceTargetDefEq (← Sbpf.canonFin (← g.getType))
    for d in (← g.getDecl).lctx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      let t' ← Sbpf.canonFin t
      if t' != t then
        g ← g.replaceLocalDeclDefEq d.fvarId t'
    return [g]

namespace Sbpf

/-- `if` on a proposition, as two implications (so that `intro`/`simp` split paths). -/
theorem ite_prop_iff (c : Prop) [Decidable c] (a b : Prop) :
    (if c then a else b) ↔ ((c → a) ∧ (¬ c → b)) := by
  by_cases h : c <;> simp [h]

end Sbpf

/-- `simp_all` with the `toNat` rewrites of `toNat_add'` (see there) and the region
table lemma. -/
macro "vcgen_simp_all" : tactic => `(tactic|
  simp_all [-BitVec.toNat_add, -BitVec.toNat_sub, -BitVec.toNat_mul, Sbpf.toNat_add', Sbpf.toNat_sub', Sbpf.toNat_mul', Sbpf.accOk_v3Regions, Sbpf.ule_eq_false_iff, Sbpf.ult_eq_false_iff, BitVec.ule_iff_le, BitVec.ult_iff_lt, Sbpf.and_mask32, Sbpf.and_mask16, Sbpf.and_mask8])

/-- The solvers `vcgen_tac` tries on each remaining goal, in order. All are
kernel-checked (axioms `propext`, `Classical.choice`, `Quot.sound` only). `bv_decide`
is deliberately **not** among them: its proofs add an axiom
(`<thm>._native.bv_decide.ax_…`, a `Lean.ofReduceBool` certificate) that proved
builtins may not use. Call it by hand only to explore a goal, never in a theorem
listed in `proved.txt`. -/
macro "vcgen_solve" : tactic => `(tactic| (
  first
    | done
    | omega
    | bv_omega
    | (vcgen_simp_all; done)
    | (vcgen_simp_all; omega)
    | (vcgen_simp_all; bv_omega)))

open Lean Elab Tactic Meta in
/-- Destructure every hypothesis that is a conjunction or an existential. -/
elab "vcgen_destruct" : tactic => do
  let rec loop : Nat → TacticM Unit
    | 0 => pure ()
    | fuel + 1 => do
      let g ← getMainGoal
      for d in (← g.getDecl).lctx do
        if d.isImplementationDetail then continue
        let t ← whnfR (← instantiateMVars d.type)
        if t.isAppOfArity ``And 2 || t.isAppOfArity ``Exists 2 then
          let gs ← g.cases d.fvarId
          replaceMainGoal (gs.map (·.mvarId)).toList
          return ← loop fuel
  loop 64

/-- Split the obligations left by `simp`: conjunctions, implications, and `if`s on
conditions that `simp` could not decide (path conditions). -/
macro "vcgen_split" : tactic => `(tactic|
  repeat' (first | (intro) | (apply And.intro) | split))

/-- `vcgen_obligations [lemmas]`, on a goal `allProps (vcs p entry sp a)`: one goal per
cut point, each path executed symbolically by `simp`. The `lemmas` must unfold the
spec and the annotation (and anything else the obligations should see through). An erasure
`-lemma` acts on that `simp` (it is passed to the `simp only` that splits `vcs` only if
`lemma` is one of its own). -/
syntax (name := vcgenObligations) "vcgen_obligations"
  (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

/-- `vcgen_obligations`, then split the path conditions and run `vcgen_solve` on every
goal. Goals it cannot close are left open. -/
syntax (name := vcgenDischarge) "vcgen_discharge"
  (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

/-- `vcgen_unfold (a := annot) [lemmas]` on a goal `Satisfies p entry sp`: apply
`vcgen_sound'` with the annotation (`{}` when omitted) and `vcgen_obligations`. -/
syntax (name := vcgenUnfold) "vcgen_unfold" (" (" &"a" " := " term ")")?
  (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

/-- `vcgen_tac (a := annot) [lemmas]` proves `Satisfies p entry sp`: apply
`vcgen_sound'` with the annotation (`{}` when omitted) and `vcgen_discharge`. -/
syntax (name := vcgenTac) "vcgen_tac" (" (" &"a" " := " term ")")?
  (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

namespace Sbpf.SimpOnly
open Lean Parser.Tactic

/-- The name a `simp` argument adds or erases: `(true, n)` for `-n`, `(false, n)` for `n`
(with `↓`/`↑`/`←`); `none` for `*` or a term other than an identifier. -/
def argName? (a : Syntax) : Option (Bool × Name) :=
  if a.isOfKind ``simpErase then
    if a[1].isIdent then some (true, a[1].getId.eraseMacroScopes) else none
  else if a.isOfKind ``simpLemma then
    if a[2].isIdent then some (false, a[2].getId.eraseMacroScopes) else none
  else none

/-- The arguments for the `simp only` of `vcgen_obligations` or `vc_run`, whose set is
`fixed` and the lemmas of `args`: an erasure there is a no-op (and a "does not have the
`[simp]` attribute" warning) unless its lemma is one added before it, so the other erasures
are left out. A lemma counts as added before when one name is a suffix of the other
(`-reduceClosedGetD` under `open Sbpf`); an erasure that is not an identifier is kept. -/
def onlyArgs {α : Type} (raw : α → Syntax) (fixed : Array Name) (args : Array α) : Array α :=
  Id.run do
  let mut added := fixed
  let mut out := #[]
  for a in args do
    match argName? (raw a) with
    | some (false, n) => added := added.push n; out := out.push a
    | some (true, n) =>
      if added.any fun m => n.isSuffixOf m || m.isSuffixOf n then out := out.push a
    | none => out := out.push a
  return out

end Sbpf.SimpOnly

macro_rules
  | `(tactic| vcgen_obligations $[[$args,*]]?) => do
    let args := args.map (·.getElems) |>.getD #[]
    let onlyArgs := Sbpf.SimpOnly.onlyArgs (·.raw)
      #[`Sbpf.vcs, `List.map, `Sbpf.allProps, `Sbpf.reduceClosedGetD] args
    `(tactic| (
      set_option linter.unusedSimpArgs false in
      simp only [Sbpf.vcs, List.map, Sbpf.allProps, Sbpf.reduceClosedGetD, $onlyArgs,*]
      refine And.intro ?_ ?_
      · first
          | (simp [Sbpf.CutsAnnotated, $args,*]; done)
          | fail "vcgen: a cut point in `cuts` has no `inv` or no `variant` (Sbpf.CutsAnnotated)"
      try and_intros
      all_goals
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
  | `(tactic| vcgen_discharge $[[$args,*]]?) =>
    `(tactic| (
      vcgen_obligations $[[$args,*]]?
      all_goals vcgen_split
      all_goals vcgen_destruct
      all_goals vcgen_canon
      all_goals vcgen_solve))
  | `(tactic| vcgen_unfold $[(a := $a)]? $[[$args,*]]?) => do
    let a ← match a with
      | some a => pure a
      | none => `({})
    `(tactic| (apply Sbpf.vcgen_sound' (a := $a); vcgen_obligations $[[$args,*]]?))
  | `(tactic| vcgen_tac $[(a := $a)]? $[[$args,*]]?) => do
    let a ← match a with
      | some a => pure a
      | none => `({})
    `(tactic| (apply Sbpf.vcgen_sound' (a := $a); vcgen_discharge $[[$args,*]]?))
