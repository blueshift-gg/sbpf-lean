import Sbpf.Cfg

/-!
# Symbolic execution of one instruction

`wpInsn W s i k` is the weakest precondition of the instruction `i` in the (already
metered) state `s` for the continuation `k`: it holds iff `exec` takes `s` to a state
`t` without a fault, `t` meets `k`, and every byte the instruction stores is in the
footprint `W`. It mirrors `exec` case by case, but it is written for `simp`:

* no `Except`/`do` plumbing: a load or store contributes the plain obligation
  `AccOk regions store addr n` (the access is inside one region) and, for a store,
  `AllBytes W addr n` (each byte stored is in the footprint);
* division by zero is the `none` of `optK`;
* a conditional jump is an `if` on the condition.

With a concrete instruction (from the decode simproc), `simp` reduces it to register
and memory terms over `BitVec 64`. `wpInsn_sound` is the only fact the soundness proof
of the VC generator needs about it. `call`, `callx` and `exit` are not covered here
(the VC generator treats them itself).

## Memory lemmas

`AccOk` for the v3 region table reduces to arithmetic on `addr.toNat`
(`accOk_v3Regions`); `readLE`/`writeLE` at widths 1, 2, 4 and 8 decompose into
bytes (`readLE_one` … `readLE_eight`), and reads over writes simplify when the
ranges coincide (`readLE_writeLE_self`) or are disjoint (`readLE_writeLE_disjoint`).
-/

namespace Sbpf

/-! ## Continuation combinators -/

/-- `o` is `some v` and `k v` holds (`none` is a fault). -/
def optK {α : Type} (o : Option α) (k : α → Prop) : Prop :=
  match o with
  | some v => k v
  | none => False

@[simp] theorem optK_some {α : Type} (v : α) (k : α → Prop) : optK (some v) k = k v := rfl
@[simp] theorem optK_none {α : Type} (k : α → Prop) : optK none k = False := rfl
/-- A branch inside an option becomes two implications (no `Decidable` instance left
in the obligation). -/
@[simp] theorem optK_ite {α : Type} (c : Prop) [Decidable c] (a b : Option α) (k : α → Prop) :
    optK (if c then a else b) k = ((c → optK a k) ∧ (¬ c → optK b k)) := by
  by_cases h : c <;> simp [h]

/-- `simp` rewrites only the option, never under the continuation (where the state
is still a bound variable): continuations are simplified once applied. -/
@[congr] theorem optK_congr {α : Type} {o o' : Option α} {k : α → Prop} (h : o = o') :
    optK o k = optK o' k := h ▸ rfl

theorem optK_exists {α : Type} {o : Option α} {k : α → Prop} (h : optK o k) :
    ∃ v, o = some v ∧ k v := by
  cases o with
  | some v => exact ⟨v, rfl, h⟩
  | none => exact h.elim

/-- `e` succeeds with a value meeting `k`. -/
def wpE {α : Type} (e : Except Fault α) (k : α → Prop) : Prop :=
  match e with
  | .ok v => k v
  | .error _ => False

@[simp] theorem wpE_ok {α : Type} (v : α) (k : α → Prop) : wpE (.ok v) k = k v := rfl
@[simp] theorem wpE_pure {α : Type} (v : α) (k : α → Prop) : wpE (pure v) k = k v := rfl
@[simp] theorem wpE_error {α : Type} (f : Fault) (k : α → Prop) : wpE (.error f) k = False := rfl
@[simp] theorem wpE_bind {α β : Type} (e : Except Fault α) (f : α → Except Fault β)
    (k : β → Prop) : wpE (e >>= f) k = wpE e (fun v => wpE (f v) k) := by
  cases e <;> rfl
@[simp] theorem wpE_map {α β : Type} (e : Except Fault α) (f : α → β) (k : β → Prop) :
    wpE (e.map f) k = wpE e (fun v => k (f v)) := by
  cases e <;> rfl
@[simp] theorem wpE_ite {α : Type} (c : Prop) [Decidable c] (a b : Except Fault α)
    (k : α → Prop) : wpE (if c then a else b) k = ((c → wpE a k) ∧ (¬ c → wpE b k)) := by
  by_cases h : c <;> simp [h]

@[congr] theorem wpE_congr {α : Type} {e e' : Except Fault α} {k : α → Prop} (h : e = e') :
    wpE e k = wpE e' k := h ▸ rfl

theorem wpE_exists {α : Type} {e : Except Fault α} {k : α → Prop} (h : wpE e k) :
    ∃ v, e = .ok v ∧ k v := by
  cases e with
  | ok v => exact ⟨v, rfl, h⟩
  | error f => exact h.elim

/-! ## Memory obligations -/

/-- The access `[addr, addr + n)` passes `translate` (it lies in one region, writable
for a store). -/
def AccOk (rs : List Region) (store : Bool) (addr : BitVec 64) (n : Nat) : Prop :=
  ∃ r, translate rs store addr n = .ok r

/-- Every byte of `[addr, addr + n)` meets `W`, as an explicit conjunction for a
literal `n` (`W addr ∧ W (addr + 1) ∧ …` after `simp`). -/
def AllBytes (W : BitVec 64 → Prop) (addr : BitVec 64) : Nat → Prop
  | 0 => True
  | n + 1 => AllBytes W addr n ∧ W (addr + BitVec.ofNat 64 n)

@[simp] theorem AllBytes_zero (W : BitVec 64 → Prop) (addr : BitVec 64) :
    AllBytes W addr 0 = True := rfl
@[simp] theorem AllBytes_succ (W : BitVec 64 → Prop) (addr : BitVec 64) (n : Nat) :
    AllBytes W addr (n + 1) = (AllBytes W addr n ∧ W (addr + BitVec.ofNat 64 n)) := rfl

theorem AllBytes.mem {W : BitVec 64 → Prop} {addr : BitVec 64} {n : Nat}
    (h : AllBytes W addr n) (x : BitVec 64) (hx : (x - addr).toNat < n) : W x := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨h1, h2⟩ := h
    by_cases hn : (x - addr).toNat < n
    · exact ih h1 hn
    · have he : (x - addr).toNat = n := by omega
      have : addr + BitVec.ofNat 64 n = x := by
        rw [← he, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      rw [← this]; exact h2

/-- A store of `n` bytes at `addr` changes no byte outside `[addr, addr + n)`. -/
theorem writeLE_of_not_mem {m : Mem} {addr : BitVec 64} {n : Nat} {v : BitVec 64}
    {x : BitVec 64} (hx : ¬ (x - addr).toNat < n) : writeLE m addr n v x = m x := by
  show (if (x - addr).toNat < n then _ else m x) = m x
  rw [ite_eq_right hx]

/-! ## Register reads with a literal index

`simp` rewrites `s.reg k` with these (`State.reg_simps`), so that every read of
register `k` is the same term `s.regs k` (unfolding `State.reg` would produce
`s.regs ⟨k, _⟩` at a type `Fin (9 + 2)`, which `omega` and `bv_decide` would take
for a different atom). -/

theorem State.reg_0 (s : State) : s.reg 0 = s.regs 0 := rfl
theorem State.reg_1 (s : State) : s.reg 1 = s.regs 1 := rfl
theorem State.reg_2 (s : State) : s.reg 2 = s.regs 2 := rfl
theorem State.reg_3 (s : State) : s.reg 3 = s.regs 3 := rfl
theorem State.reg_4 (s : State) : s.reg 4 = s.regs 4 := rfl
theorem State.reg_5 (s : State) : s.reg 5 = s.regs 5 := rfl
theorem State.reg_6 (s : State) : s.reg 6 = s.regs 6 := rfl
theorem State.reg_7 (s : State) : s.reg 7 = s.regs 7 := rfl
theorem State.reg_8 (s : State) : s.reg 8 = s.regs 8 := rfl
theorem State.reg_9 (s : State) : s.reg 9 = s.regs 9 := rfl
theorem State.reg_10 (s : State) : s.reg 10 = s.regs 10 := rfl
theorem State.reg_11 (s : State) : s.reg 11 = 0 := rfl
theorem State.reg_12 (s : State) : s.reg 12 = 0 := rfl
theorem State.reg_13 (s : State) : s.reg 13 = 0 := rfl
theorem State.reg_14 (s : State) : s.reg 14 = 0 := rfl
theorem State.reg_15 (s : State) : s.reg 15 = 0 := rfl

/-! ## Branch conditions

`cond` gives a `Bool`; a path condition is `cond … = true` or `cond … = false`. These
turn the unsigned comparisons into `≤`/`<` on `BitVec` (what `bv_omega` reads). -/

theorem ule_eq_false_iff {w : Nat} (x y : BitVec w) : x.ule y = false ↔ y < x := by
  rw [← Bool.not_eq_true, BitVec.ule_iff_le, BitVec.not_le]

theorem ult_eq_false_iff {w : Nat} (x y : BitVec w) : x.ult y = false ↔ y ≤ x := by
  rw [← Bool.not_eq_true, BitVec.ult_iff_lt, BitVec.not_lt]

/-! ## `toNat` of arithmetic, as rewrites

`BitVec.toNat_add`, `toNat_sub` and `toNat_mul` are `rfl` lemmas, so `simp` applies
them definitionally. With a large literal operand (an address offset like
`0xfffffffffffffff8`) the kernel then has to re-check the step by unfolding, and it
can end up evaluating `Nat.add` on that literal in unary (a timeout). These copies
are proved by `rw`, so `simp` records a proof instead; `vcgen_tac` uses them in place
of the originals. -/

theorem toNat_add' {w : Nat} (x y : BitVec w) : (x + y).toNat = (x.toNat + y.toNat) % 2 ^ w := by
  rw [BitVec.toNat_add]

theorem toNat_sub' {w : Nat} (x y : BitVec w) :
    (x - y).toNat = (2 ^ w - y.toNat + x.toNat) % 2 ^ w := by
  rw [BitVec.toNat_sub]

theorem toNat_mul' {w : Nat} (x y : BitVec w) : (x * y).toNat = (x.toNat * y.toNat) % 2 ^ w := by
  rw [BitVec.toNat_mul]

/-- Low-bit masks as zero-extensions, which `bv_omega` reads as `% 2 ^ k` (it cannot
read `&&&`). -/
theorem and_mask_eq_setWidth (x : BitVec 64) (k : Nat) (hk : k ≤ 64) :
    x &&& BitVec.ofNat 64 (2 ^ k - 1) = (x.setWidth k).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  have h1 : 2 ^ k - 1 < 2 ^ 64 := by
    have : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk
    have : 0 < 2 ^ k := Nat.two_pow_pos k
    omega
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have : x.toNat % 2 ^ k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.isLt
  rw [Nat.mod_eq_of_lt this]
theorem and_mask32 (x : BitVec 64) : x &&& 0xffffffff#64 = (x.setWidth 32).setWidth 64 :=
  and_mask_eq_setWidth x 32 (by decide)
theorem and_mask16 (x : BitVec 64) : x &&& 0xffff#64 = (x.setWidth 16).setWidth 64 :=
  and_mask_eq_setWidth x 16 (by decide)
theorem and_mask8 (x : BitVec 64) : x &&& 0xff#64 = (x.setWidth 8).setWidth 64 :=
  and_mask_eq_setWidth x 8 (by decide)

/-! ## A flat register file

`simp` keeps a symbolic register file as `regsOf a0 … a10`, the 11 values, so that
it stays the same size however many registers a path writes (`State.setReg` unfolds
to a closure that grows by one `if` per write). `State.setReg_regsOf` is the
rewrite rule. -/

/-- The register file with the 11 values `a0 … a10`. -/
def regsOf (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : BitVec 64) (r : Reg) : BitVec 64 :=
  if r.val = 0 then a0 else
  if r.val = 1 then a1 else
  if r.val = 2 then a2 else
  if r.val = 3 then a3 else
  if r.val = 4 then a4 else
  if r.val = 5 then a5 else
  if r.val = 6 then a6 else
  if r.val = 7 then a7 else
  if r.val = 8 then a8 else
  if r.val = 9 then a9 else
  a10

theorem regsOf_0 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : BitVec 64) : regsOf a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 0 = a0 := rfl
theorem regsOf_1 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : BitVec 64) : regsOf a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 1 = a1 := rfl
theorem regsOf_2 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : BitVec 64) : regsOf a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 2 = a2 := rfl
theorem regsOf_3 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : BitVec 64) : regsOf a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 3 = a3 := rfl
theorem regsOf_4 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : BitVec 64) : regsOf a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 4 = a4 := rfl
theorem regsOf_5 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : BitVec 64) : regsOf a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 5 = a5 := rfl
theorem regsOf_6 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : BitVec 64) : regsOf a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 6 = a6 := rfl
theorem regsOf_7 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : BitVec 64) : regsOf a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 7 = a7 := rfl
theorem regsOf_8 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : BitVec 64) : regsOf a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 8 = a8 := rfl
theorem regsOf_9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : BitVec 64) : regsOf a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 9 = a9 := rfl
theorem regsOf_10 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : BitVec 64) : regsOf a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 10 = a10 := rfl

theorem State.setReg_regsOf (s : State) (r : Nat) (v : BitVec 64) :
    s.setReg r v = { s with regs := regsOf (if 0 = r then v else s.regs 0) (if 1 = r then v else s.regs 1) (if 2 = r then v else s.regs 2) (if 3 = r then v else s.regs 3) (if 4 = r then v else s.regs 4) (if 5 = r then v else s.regs 5) (if 6 = r then v else s.regs 6) (if 7 = r then v else s.regs 7) (if 8 = r then v else s.regs 8) (if 9 = r then v else s.regs 9) (if 10 = r then v else s.regs 10) } := by
  simp only [State.setReg]
  congr 1
  funext x
  match x with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩
  | ⟨9, _⟩ | ⟨10, _⟩ => simp [regsOf, eq_comm]

/-! ## Symbolic semantics of one instruction -/

/-- Weakest precondition of the instruction `i` (not `call`, `callx`, `exit`) in the
metered state `s` for the continuation `k`, with store footprint `W`. See the module
doc. -/
def wpInsn (W : BitVec 64 → Prop) (s : State) (i : Insn) (k : State → Prop) : Prop :=
  let opc := i.opc
  let op := (opc >>> 4).toNat
  let dst := i.dst.val
  match opcCls opc with
  | .ld => dst < 10 ∧ k { s.setReg dst i.imm64.toBitVec with pc := s.pc + 2 }
  | .ldx =>
    let a := s.reg i.src + i.offSx
    dst < 10 ∧ AccOk s.regions false a (memWidth opc) ∧
      k { s.setReg dst (readLE s.mem a (memWidth opc)) with pc := s.pc + 1 }
  | .st =>
    let a := s.reg i.dst + i.offSx
    AccOk s.regions true a (memWidth opc) ∧ AllBytes W a (memWidth opc) ∧
      k { s with mem := writeLE s.mem a (memWidth opc) i.immSx, pc := s.pc + 1 }
  | .stx =>
    let a := s.reg i.dst + i.offSx
    AccOk s.regions true a (memWidth opc) ∧ AllBytes W a (memWidth opc) ∧
      k { s with mem := writeLE s.mem a (memWidth opc) (s.reg i.src), pc := s.pc + 1 }
  | .alu32 =>
    dst < 10 ∧
      if op = 0xd then
        k { s.setReg dst (endian (opc &&& 0x08 != 0) i.imm.toInt (s.reg i.dst)) with
              pc := s.pc + 1 }
      else optK (alu32 op (s.reg i.dst) (operand s i)) fun v =>
        k { s.setReg dst v with pc := s.pc + 1 }
  | .alu64 =>
    dst < 10 ∧ optK (alu64 op (s.reg i.dst) (operand s i)) fun v =>
      k { s.setReg dst v with pc := s.pc + 1 }
  | .jmp32 =>
    (cond op ((s.reg i.dst).setWidth 32) ((operand s i).setWidth 32) = true →
      k { s with pc := ((s.pc : Int) + 1 + i.off.toInt).toNat }) ∧
    (cond op ((s.reg i.dst).setWidth 32) ((operand s i).setWidth 32) = false →
      k { s with pc := s.pc + 1 })
  | .jmp =>
    (cond op (s.reg i.dst) (operand s i) = true →
      k { s with pc := ((s.pc : Int) + 1 + i.off.toInt).toNat }) ∧
    (cond op (s.reg i.dst) (operand s i) = false → k { s with pc := s.pc + 1 })

/-- `simp` never rewrites under the continuation of `wpInsn` (see `optK_congr`). -/
@[congr] theorem wpInsn_congr {W : BitVec 64 → Prop} {s s' : State} {i i' : Insn}
    {k : State → Prop} (hs : s = s') (hi : i = i') : wpInsn W s i k = wpInsn W s' i' k :=
  hs ▸ hi ▸ rfl

/-- What an ordinary instruction leaves alone: frames, regions, return data, CU (the
meter was charged before `exec`), `r10`, and every byte outside the footprint. -/
structure Keeps (W : BitVec 64 → Prop) (s t : State) : Prop where
  frames : t.frames = s.frames
  regions : t.regions = s.regions
  returnData : t.returnData = s.returnData
  cu : t.cu = s.cu
  r10 : t.regs 10 = s.regs 10
  mem : ∀ x, ¬ W x → t.mem x = s.mem x

theorem Keeps.setReg {W : BitVec 64 → Prop} {s : State} {r : Nat} (hr : r < 10)
    (v : BitVec 64) (pc : Nat) : Keeps W s { s.setReg r v with pc := pc } :=
  ⟨rfl, rfl, rfl, rfl, by simp [State.setReg]; omega, fun _ _ => rfl⟩

theorem Keeps.pc {W : BitVec 64 → Prop} {s : State} (pc : Nat) :
    Keeps W s { s with pc := pc } :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem Keeps.store {W : BitVec 64 → Prop} {s : State} {a : BitVec 64} {n : Nat}
    (hW : AllBytes W a n) (v : BitVec 64) (pc : Nat) :
    Keeps W s { s with mem := writeLE s.mem a n v, pc := pc } := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun x hx => ?_⟩
  apply writeLE_of_not_mem
  intro h
  exact hx (hW.mem x h)

theorem load_ok {s : State} {a : BitVec 64} {n : Nat} (h : AccOk s.regions false a n) :
    load s a n = .ok (readLE s.mem a n) := by
  obtain ⟨r, hr⟩ := h
  simp [load, hr]; rfl

theorem store_ok {s : State} {a : BitVec 64} {n : Nat} {v : BitVec 64}
    (h : AccOk s.regions true a n) : store s a n v = .ok (writeLE s.mem a n v) := by
  obtain ⟨r, hr⟩ := h
  simp [store, hr]; rfl

theorem UInt8.ne_of_toNat_ne {a b : UInt8} (h : a ≠ b) : a.toNat ≠ b.toNat := by
  intro h'; exact h (UInt8.toNat_inj.mp h')

/-- `wpInsn` is sound for `exec`. -/
theorem wpInsn_sound {p : Program} {W : BitVec 64 → Prop} {s : State} {i : Insn}
    {k : State → Prop} (h : wpInsn W s i k) (h85 : i.opc ≠ 0x85) (h8d : i.opc ≠ 0x8d)
    (h95 : i.opc ≠ 0x95) :
    ∃ t, exec p s i = .next t ∧ k t ∧ Keeps W s t := by
  unfold wpInsn at h
  unfold exec
  cases hc : opcCls i.opc <;> simp only [hc] at h ⊢
  · -- ld
    exact ⟨_, rfl, h.2, Keeps.setReg h.1 _ _⟩
  · -- ldx
    obtain ⟨hd, ha, hk⟩ := h
    refine ⟨_, ?_, hk, Keeps.setReg hd _ _⟩
    simp [load_ok ha, stepWith, State.advance]; rfl
  · -- st
    obtain ⟨ha, hw, hk⟩ := h
    refine ⟨_, ?_, hk, Keeps.store hw _ _⟩
    simp [store_ok ha, stepWith, State.advance]; rfl
  · -- stx
    obtain ⟨ha, hw, hk⟩ := h
    refine ⟨_, ?_, hk, Keeps.store hw _ _⟩
    simp [store_ok ha, stepWith, State.advance]; rfl
  · -- alu32
    obtain ⟨hd, h⟩ := h
    split at h
    · rename_i hop
      simp only [hop, ite_true]
      exact ⟨_, rfl, h, Keeps.setReg hd _ _⟩
    · rename_i hop
      simp only [hop, ite_false]
      obtain ⟨v, hv, hk⟩ := optK_exists h
      simp only [hv]
      exact ⟨_, rfl, hk, Keeps.setReg hd _ _⟩
  · -- jmp
    have e85 := UInt8.ne_of_toNat_ne h85
    have e8d := UInt8.ne_of_toNat_ne h8d
    have e95 := UInt8.ne_of_toNat_ne h95
    split
    · rename_i hn; exact absurd hn e85
    · rename_i hn; exact absurd hn e8d
    · rename_i hn; exact absurd hn e95
    · cases hcd : cond (i.opc >>> 4).toNat (s.reg i.dst) (operand s i)
      · exact ⟨_, by simp; rfl, h.2 hcd, Keeps.pc _⟩
      · exact ⟨_, by simp, h.1 hcd, Keeps.pc _⟩
  · -- jmp32
    cases hcd : cond (i.opc >>> 4).toNat ((s.reg i.dst).setWidth 32) ((operand s i).setWidth 32)
    · exact ⟨_, by simp; rfl, h.2 hcd, Keeps.pc _⟩
    · exact ⟨_, by simp, h.1 hcd, Keeps.pc _⟩
  · -- alu64
    obtain ⟨hd, h⟩ := h
    obtain ⟨v, hv, hk⟩ := optK_exists h
    simp only [hv]
    exact ⟨_, rfl, hk, Keeps.setReg hd _ _⟩

/-! ## Syscalls

`SysWrites W sc s`: every byte the syscall `sc` may store, run in state `s`, is in the
footprint `W`. `sol_set_return_data` is excluded altogether (`False`): it changes the
return data, which `AbiOk` keeps. `Syscall.body_keeps` is what the soundness proof
needs. -/

/-- The footprint obligation of a syscall (see above). -/
def SysWrites (W : BitVec 64 → Prop) (sc : Syscall) (s : State) : Prop :=
  match sc with
  | .memcpy | .memmove | .memset => ∀ x, (x - s.reg 1).toNat < (s.reg 3).toNat → W x
  | .memcmp => AllBytes W (s.reg 4) 4
  | .remainingCu => True
  | .setReturnData => False

@[simp] theorem wpE_sysTranslate {α : Type} (s : State) (st : Bool) (a : BitVec 64) (n : Nat)
    (f : Unit → Except Fault α) (k : α → Prop) :
    wpE (sysTranslate s st a n >>= f) k = ((n = 0 ∨ AccOk s.regions st a n) ∧ wpE (f ()) k) := by
  unfold sysTranslate AccOk
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ite_false, false_or]
    cases h : translate s.regions st a n <;> simp [bind, Except.bind]

@[simp] theorem wpE_sysTranslate' (s : State) (st : Bool) (a : BitVec 64) (n : Nat)
    (k : Unit → Prop) :
    wpE (sysTranslate s st a n) k = ((n = 0 ∨ AccOk s.regions st a n) ∧ k ()) := by
  have := wpE_sysTranslate s st a n (fun _ => pure ()) k
  simpa using this

@[simp] theorem wpE_fmap {α β : Type} (f : α → β) (e : Except Fault α) (k : β → Prop) :
    wpE (f <$> e) k = wpE e (fun v => k (f v)) := by
  cases e <;> rfl

theorem Keeps.setReg0 {W : BitVec 64 → Prop} {s t : State} (h : Keeps W s t) (v : BitVec 64) :
    Keeps W s (t.setReg 0 v) :=
  ⟨h.frames, h.regions, h.returnData, h.cu, by simp [State.setReg]; exact h.r10, h.mem⟩

theorem Keeps.refl (W : BitVec 64 → Prop) (s : State) : Keeps W s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem Keeps.mem_range {W : BitVec 64 → Prop} {s : State} {m : Mem} {dst : BitVec 64}
    {n : Nat} (hW : ∀ x, (x - dst).toNat < n → W x)
    (hm : ∀ x, ¬ (x - dst).toNat < n → m x = s.mem x) : Keeps W s { s with mem := m } :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun x hx => hm x (fun h => hx (hW x h))⟩

theorem memmoveBody_ok {s t : State} {dst src : BitVec 64} {n : Nat}
    (h : memmoveBody s dst src n = .ok t) : t = { s with mem := copyMem s.mem dst src n } := by
  unfold memmoveBody at h
  cases h1 : sysTranslate s true dst n <;> simp only [h1, bind, Except.bind] at h
  · cases h
  cases h2 : sysTranslate s false src n <;> simp only [h2, pure, Except.pure] at h
  · cases h
  · cases h; rfl
theorem Syscall.memset_ok {s t : State} (h : Syscall.body .memset s = .ok t) :
    t = ({ s with mem := fillMem s.mem (s.reg 1) (s.reg 3).toNat ((s.reg 2).setWidth 8) }.setReg 0 0) := by
  simp only [Syscall.body] at h
  cases h1 : sysTranslate s true (s.reg 1) (s.reg 3).toNat <;> simp only [h1, bind, Except.bind, pure, Except.pure] at h
  · cases h
  · cases h; rfl
theorem Syscall.memcpy_ok {s t : State} (h : Syscall.body .memcpy s = .ok t) :
    t = ({ s with mem := copyMem s.mem (s.reg 1) (s.reg 2) (s.reg 3).toNat }.setReg 0 0) := by
  simp only [Syscall.body] at h
  split at h
  · cases h1 : memmoveBody s (s.reg 1) (s.reg 2) (s.reg 3).toNat <;> simp only [h1, Except.map] at h
    · cases h
    · cases h; rw [memmoveBody_ok h1]
  · cases h
theorem Syscall.memmove_ok {s t : State} (h : Syscall.body .memmove s = .ok t) :
    t = ({ s with mem := copyMem s.mem (s.reg 1) (s.reg 2) (s.reg 3).toNat }.setReg 0 0) := by
  simp only [Syscall.body] at h
  cases h1 : memmoveBody s (s.reg 1) (s.reg 2) (s.reg 3).toNat <;> simp only [h1, Except.map] at h
  · cases h
  · cases h; rw [memmoveBody_ok h1]
theorem Syscall.memcmp_ok {s t : State} (h : Syscall.body .memcmp s = .ok t) :
    ∃ v, t = ({ s with mem := writeLE s.mem (s.reg 4) 4 v }.setReg 0 0) := by
  simp only [Syscall.body] at h
  cases h1 : sysTranslate s false (s.reg 1) (s.reg 3).toNat <;> simp only [h1, bind, Except.bind] at h
  · cases h
  cases h2 : sysTranslate s false (s.reg 2) (s.reg 3).toNat <;> simp only [h2] at h
  · cases h
  split at h
  · cases h
  · split at h
    · cases h; exact ⟨_, rfl⟩
    · cases h

theorem copyMem_of_not_mem {m : Mem} {dst src x : BitVec 64} {n : Nat}
    (hx : ¬ (x - dst).toNat < n) : copyMem m dst src n x = m x := by
  show (if (x - dst).toNat < n then _ else m x) = m x
  rw [ite_eq_right hx]

theorem fillMem_of_not_mem {m : Mem} {dst x : BitVec 64} {n : Nat} {c : BitVec 8}
    (hx : ¬ (x - dst).toNat < n) : fillMem m dst n c x = m x := by
  show (if (x - dst).toNat < n then c else m x) = m x
  rw [ite_eq_right hx]

/-- A syscall other than `sol_set_return_data` that succeeds keeps frames, regions,
return data, CU (its cost was charged before the body), `r10` and every byte outside
its footprint. -/
theorem Syscall.body_keeps {W : BitVec 64 → Prop} {sc : Syscall} {s t : State}
    (hw : SysWrites W sc s) (h : sc.body s = .ok t) : Keeps W s t := by
  cases sc with
  | memcpy =>
    rw [Syscall.memcpy_ok h]
    exact (Keeps.mem_range hw (fun x hx => copyMem_of_not_mem hx)).setReg0 _
  | memmove =>
    rw [Syscall.memmove_ok h]
    exact (Keeps.mem_range hw (fun x hx => copyMem_of_not_mem hx)).setReg0 _
  | memset =>
    rw [Syscall.memset_ok h]
    exact (Keeps.mem_range hw (fun x hx => fillMem_of_not_mem hx)).setReg0 _
  | memcmp =>
    obtain ⟨v, rfl⟩ := Syscall.memcmp_ok h
    exact (Keeps.store (W := W) (s := s) hw v s.pc).setReg0 _
  | remainingCu =>
    simp only [Syscall.body] at h
    cases h
    exact (Keeps.refl W s).setReg0 _
  | setReturnData => exact hw.elim

/-! ### Success of a syscall body, in closed form

`sysPre sc s` is when the body of `sc` succeeds in `s`, `sysPost sc s` the state it
leaves (`Syscall.body_ok`). The VC generator states syscalls with these rather than
through `wpE` (whose continuations `simp` would otherwise enter). -/
/-- When a syscall body succeeds (see `Syscall.body_ok`). -/
def sysPre (sc : Syscall) (s : State) : Prop :=
  let n := (s.reg 3).toNat
  match sc with
  | .memcpy => nonoverlapping (s.reg 2) (s.reg 1) n = true ∧
      (n = 0 ∨ AccOk s.regions true (s.reg 1) n) ∧ (n = 0 ∨ AccOk s.regions false (s.reg 2) n)
  | .memmove =>
      (n = 0 ∨ AccOk s.regions true (s.reg 1) n) ∧ (n = 0 ∨ AccOk s.regions false (s.reg 2) n)
  | .memset => n = 0 ∨ AccOk s.regions true (s.reg 1) n
  | .memcmp =>
      (n = 0 ∨ AccOk s.regions false (s.reg 1) n) ∧ (n = 0 ∨ AccOk s.regions false (s.reg 2) n) ∧
      ∃ r, translate s.regions true (s.reg 4) 4 = .ok r ∧ (s.reg 4 - r.start).toNat % 4 = 0
  | .remainingCu => True
  | .setReturnData => False

/-- The state a successful syscall body leaves. -/
def sysPost (sc : Syscall) (s : State) : State :=
  let n := (s.reg 3).toNat
  match sc with
  | .memcpy | .memmove => ({ s with mem := copyMem s.mem (s.reg 1) (s.reg 2) n }).setReg 0 0
  | .memset => ({ s with mem := fillMem s.mem (s.reg 1) n ((s.reg 2).setWidth 8) }).setReg 0 0
  | .memcmp =>
    let v := BitVec.ofInt 64 (memcmpResult s.mem (s.reg 1) (s.reg 2) n)
    ({ s with mem := writeLE s.mem (s.reg 4) 4 v }).setReg 0 0
  | .remainingCu => s.setReg 0 (BitVec.ofNat 64 s.cu)
  | .setReturnData => s

theorem sysTranslate_eq_ok {s : State} {st : Bool} {a : BitVec 64} {n : Nat}
    (h : n = 0 ∨ AccOk s.regions st a n) : sysTranslate s st a n = .ok () := by
  unfold sysTranslate
  rcases h with h | ⟨r, hr⟩
  · simp [h]
  · by_cases hn : n = 0
    · simp [hn]
    · simp [hn, hr]

theorem Syscall.body_ok {sc : Syscall} {s : State} (h : sysPre sc s) :
    sc.body s = .ok (sysPost sc s) := by
  cases sc with
  | memcpy =>
    obtain ⟨h1, h2, h3⟩ := h
    simp only [Syscall.body, h1, ite_true, memmoveBody, sysTranslate_eq_ok h2, sysTranslate_eq_ok h3]
    rfl
  | memmove =>
    obtain ⟨h2, h3⟩ := h
    simp only [Syscall.body, memmoveBody, sysTranslate_eq_ok h2, sysTranslate_eq_ok h3]
    rfl
  | memset =>
    simp only [Syscall.body, sysTranslate_eq_ok h]
    rfl
  | memcmp =>
    obtain ⟨h1, h2, r, hr, ha⟩ := h
    simp only [Syscall.body, sysTranslate_eq_ok h1, sysTranslate_eq_ok h2, hr, ha, ite_true]
    rfl
  | remainingCu => rfl
  | setReturnData => exact h.elim

/-! ## Memory lemmas

For `simp` (some in the `vcgen_tac` set) and for proofs of what remains:

* `accOk_v3Regions`: an access against the v3 region table is arithmetic on
  `addr.toNat` (`omega`).
* `writeLE_apply_add`/`writeLE_apply_self`: the byte a store leaves at `addr + k`.
* `readLE_writeLE_self8/4/2/1`: a load of what a store of the same width just
  wrote at the same address.
* `readLE_writeLE_disjoint`: a load from a range disjoint from the store (`omega`
  side conditions on `toNat`); `readLE_writeLE_offsets` (and the `_left`/`_right`
  forms for offset `0`): the same for `x + c1` and `x + c2` with literal offsets,
  where `simp` discharges the side conditions itself.
* `readLE_one/two/four/eight`: a load as its bytes (for `bv_decide`).
-/

theorem accOk_v3Regions (len : Nat) (st : Bool) (a : BitVec 64) (n : Nat) :
    AccOk (v3Regions len) st a n ↔
      (0x200000000 ≤ a.toNat ∧ a.toNat < 0x300000000 ∧ a.toNat - 0x200000000 + n ≤ 0x40000) ∨
      (0x300000000 ≤ a.toNat ∧ a.toNat < 0x400000000 ∧ a.toNat - 0x300000000 + n ≤ 0x8000) ∨
      (0x400000000 ≤ a.toNat ∧ a.toNat - 0x400000000 + n ≤ len) := by
  unfold AccOk translate findRegion v3Regions
  simp only [List.foldl, mmStackStart, mmHeapStart, mmInputStart, maxCallDepth, stackFrameSize]
  by_cases h2 : 0x200000000 ≤ a.toNat <;> by_cases h3 : 0x300000000 ≤ a.toNat <;>
    by_cases h4 : 0x400000000 ≤ a.toNat <;>
    simp [BitVec.le_def, h2, h3, h4] <;> (try split) <;> simp <;> omega

theorem writeLE_apply_add (m : Mem) (a v : BitVec 64) (n k : Nat) (hk : k < n)
    (hk2 : k < 2 ^ 64) : writeLE m a n v (a + BitVec.ofNat 64 k) = (v >>> (8 * k)).setWidth 8 := by
  have : (a + BitVec.ofNat 64 k - a).toNat = k := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk2]
  simp only [writeLE, this, hk, ite_true]

theorem writeLE_apply_self (m : Mem) (a v : BitVec 64) (n : Nat) (hn : 0 < n) :
    writeLE m a n v a = v.setWidth 8 := by
  simp [writeLE, hn]

theorem readLE_writeLE_self8 (m : Mem) (a v : BitVec 64) : readLE (writeLE m a 8 v) a 8 = v := by
  simp [readLE, List.range_succ, writeLE_apply_add, writeLE_apply_self]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight]
  repeat' (rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl)
  all_goals (try simp at hj)
  all_goals simp

theorem readLE_writeLE_self4 (m : Mem) (a v : BitVec 64) :
    readLE (writeLE m a 4 v) a 4 = (v.setWidth 32).setWidth 64 := by
  simp [readLE, List.range_succ, writeLE_apply_add, writeLE_apply_self]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight]
  repeat' (rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl)
  all_goals (try simp at hj)
  all_goals simp

theorem readLE_writeLE_self2 (m : Mem) (a v : BitVec 64) :
    readLE (writeLE m a 2 v) a 2 = (v.setWidth 16).setWidth 64 := by
  simp [readLE, List.range_succ, writeLE_apply_add, writeLE_apply_self]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight]
  repeat' (rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl)
  all_goals (try simp at hj)
  all_goals simp

theorem readLE_writeLE_self1 (m : Mem) (a v : BitVec 64) :
    readLE (writeLE m a 1 v) a 1 = (v.setWidth 8).setWidth 64 := by
  simp [readLE, writeLE_apply_self]

/-- Loads read only the bytes in their range. -/
theorem readLE_congr {m m' : Mem} {b : BitVec 64} {k : Nat}
    (h : ∀ i, i < k → m' (b + BitVec.ofNat 64 i) = m (b + BitVec.ofNat 64 i)) :
    readLE m' b k = readLE m b k := by
  unfold readLE
  have : ∀ l : List Nat, (∀ i ∈ l, i < k) →
      l.foldr (fun i acc => acc ||| ((m' (b + BitVec.ofNat 64 i)).setWidth 64 <<< (8 * i))) 0 =
      l.foldr (fun i acc => acc ||| ((m (b + BitVec.ofNat 64 i)).setWidth 64 <<< (8 * i))) 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.foldr_cons]
      rw [ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)), h i (hl i List.mem_cons_self)]
  exact this _ (fun i hi => List.mem_range.mp hi)

/-- A load from a range disjoint from a store (neither range wraps around). -/
theorem readLE_writeLE_disjoint (m : Mem) (a b v : BitVec 64) (n k : Nat)
    (hd : a.toNat + n ≤ b.toNat ∨ b.toNat + k ≤ a.toNat) (ha : a.toNat + n ≤ 2 ^ 64)
    (hb : b.toNat + k ≤ 2 ^ 64) :
    readLE (writeLE m a n v) b k = readLE m b k := by
  apply readLE_congr
  intro i hi
  apply writeLE_of_not_mem
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := a.isLt
  have := b.isLt
  simp only [Nat.reducePow] at *
  generalize a.toNat = A at *
  generalize b.toNat = B at *
  omega

/-- Disjoint ranges at two literal offsets `c1`, `c2` of the same base: `n ≤ c2 - c1`
and `k ≤ c1 - c2` (mod `2^64`, so neither range wraps into the other). -/
theorem readLE_writeLE_offsets (m : Mem) (x c1 c2 v : BitVec 64) (n k : Nat)
    (h1 : n ≤ (c2 - c1).toNat) (h2 : k ≤ (c1 - c2).toNat) :
    readLE (writeLE m (x + c1) n v) (x + c2) k = readLE m (x + c2) k := by
  apply readLE_congr
  intro i hi
  apply writeLE_of_not_mem
  have e : x + c2 + BitVec.ofNat 64 i - (x + c1) = (c2 - c1) + BitVec.ofNat 64 i := by
    rw [BitVec.sub_eq_iff_eq_add, BitVec.sub_eq_add_neg]
    have : c2 + -c1 + BitVec.ofNat 64 i + (x + c1) =
        x + c2 + BitVec.ofNat 64 i + (c1 + -c1) := by ac_rfl
    rw [this, BitVec.add_right_neg, BitVec.add_zero]
  rw [e]
  have hc : c1 - c2 = -(c2 - c1) := by
    rw [BitVec.neg_sub, BitVec.add_comm, ← BitVec.sub_eq_add_neg]
  rw [hc, BitVec.toNat_neg] at h2
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := (c2 - c1).isLt
  have h64 : (2:Nat) ^ 64 = 18446744073709551616 := rfl
  generalize (c2 - c1).toNat = d at *
  rw [h64] at *
  omega

theorem readLE_writeLE_offsets_left (m : Mem) (x c2 v : BitVec 64) (n k : Nat)
    (h1 : n ≤ c2.toNat) (h2 : k ≤ (0 - c2).toNat) :
    readLE (writeLE m x n v) (x + c2) k = readLE m (x + c2) k := by
  have := readLE_writeLE_offsets m x 0 c2 v n k (by simpa using h1) (by simpa using h2)
  simpa using this

theorem readLE_writeLE_offsets_right (m : Mem) (x c1 v : BitVec 64) (n k : Nat)
    (h1 : n ≤ (0 - c1).toNat) (h2 : k ≤ c1.toNat) :
    readLE (writeLE m (x + c1) n v) x k = readLE m x k := by
  have := readLE_writeLE_offsets m x c1 0 v n k (by simpa using h1) (by simpa using h2)
  simpa using this

theorem fillMem_apply_add (m : Mem) (a : BitVec 64) (n k : Nat) (c : BitVec 8) (hk : k < n)
    (hk2 : k < 2 ^ 64) : fillMem m a n c (a + BitVec.ofNat 64 k) = c := by
  have : (a + BitVec.ofNat 64 k - a).toNat = k := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk2]
  simp only [fillMem, this, hk, ite_true]

theorem fillMem_apply_self (m : Mem) (a : BitVec 64) (n : Nat) (c : BitVec 8) (hn : 0 < n) :
    fillMem m a n c a = c := by
  simp [fillMem, hn]

/-- A load from a range a `memset` filled reads the fill byte everywhere (with a
literal fill byte and width, `simp` then computes the value). -/
theorem readLE_fillMem_self (m : Mem) (a : BitVec 64) (n : Nat) (c : BitVec 8)
    (hn : n < 2 ^ 64) : readLE (fillMem m a n c) a n = readLE (fun _ => c) a n := by
  apply readLE_congr
  intro i hi
  rw [fillMem_apply_add m a n i c hi (by omega)]

theorem readLE_one (m : Mem) (a : BitVec 64) : readLE m a 1 = (m a).setWidth 64 := by
  simp [readLE]

theorem readLE_two (m : Mem) (a : BitVec 64) :
    readLE m a 2 = (m (a + 1)).setWidth 64 <<< 8 ||| (m a).setWidth 64 := by
  simp only [readLE, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.foldr_cons, List.foldr_nil]
  simp

theorem readLE_four (m : Mem) (a : BitVec 64) :
    readLE m a 4 = (m (a + 3)).setWidth 64 <<< 24 ||| (m (a + 2)).setWidth 64 <<< 16 |||
      (m (a + 1)).setWidth 64 <<< 8 ||| (m a).setWidth 64 := by
  simp only [readLE, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.foldr_cons, List.foldr_nil]
  simp

theorem readLE_eight (m : Mem) (a : BitVec 64) :
    readLE m a 8 = (m (a + 7)).setWidth 64 <<< 56 ||| (m (a + 6)).setWidth 64 <<< 48 |||
      (m (a + 5)).setWidth 64 <<< 40 ||| (m (a + 4)).setWidth 64 <<< 32 |||
      (m (a + 3)).setWidth 64 <<< 24 ||| (m (a + 2)).setWidth 64 <<< 16 |||
      (m (a + 1)).setWidth 64 <<< 8 ||| (m a).setWidth 64 := by
  simp only [readLE, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.foldr_cons, List.foldr_nil]
  simp

/-- Loads from a constant memory (what `readLE_fillMem_self` leaves). -/
theorem readLE_const (c : BitVec 8) (a : BitVec 64) (n : Nat) :
    readLE (fun _ => c) a n = (List.range n).foldr
      (fun i acc => acc ||| (c.setWidth 64 <<< (8 * i))) 0 := rfl

end Sbpf
