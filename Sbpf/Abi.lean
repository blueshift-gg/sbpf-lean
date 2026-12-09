import Sbpf.Semantics

/-!
# The sBPF v3 calling convention

What a function owes its caller when it returns. `Sbpf/Triple.lean` uses `AbiOk` in
`Satisfies`; see that file for how runs are cut at a function's return.

## Who saves what

`callerSaved` (`r0..r5`) are free for the callee: `r0` carries the result, `r1..r5`
the arguments, and the VM does not restore them (note §3.8).

`calleeSaved` (`r6..r9`, and the frame pointer `r10`) must be back to their values at
the call when control returns to the caller. In sBPF this is the VM's job, not the
callee code's: `call`/`callx` save them in the new `Frame` (`pushFrame`) and the
callee's `exit` restores them from it. Compiled code relies on that and clobbers
`r6..r9` freely (e.g. the first function of our `.so` writes `r6` without saving it).
So `AbiOk` states the restoration on the state the **caller** sees, after the
callee's `exit` has popped its frame. It is a property of the semantics, not of the
code, as long as the callee returns through its own frame; stating it here gives
callers the fact without re-deriving it.

## Entry and return states

`AbiOk s s'` relates

* `s`, the callee's entry state: the state right after the `call`/`callx` that entered
  it (frame pushed, CU of the call charged, `pc` at the entry). Its innermost frame `f`
  is the callee's own frame; the rest of `s.frames` is the caller's call stack.
* `s'`, the return state: the state right after the callee's own `exit` (its CU
  charged, `f` popped, `pc = f.retPc`). This is the first state of the run whose
  frame depth is below the callee's entry depth (`Sbpf.runRet`).

So "frames back to the entry depth" means `s'.frames` is the caller's stack, i.e. the
stack at the `call` instruction (the depth before the frame push).

## Memory: footprint and stack scratch

Memory may change only at addresses in the footprint `writes` (a predicate on
addresses, evaluated by the spec on the entry state) or in the callee's **stack
scratch** `stackScratch s`:

```
[max(s.r10 - 4096, mmStackStart), mmStackStart + 64 * 4096)
```

(the lower bound is clamped to the stack start, so a nonsensical `r10 < 4096` does not
make all of low memory scratch)

that is, the callee's own frame `[r10 - 4096, r10)` (note §4.3) and every deeper
frame its own calls may use, up to the end of the stack region. This memory is dead
when the callee returns: from the caller's view it is the stack above the caller's
own frame (`≥ caller r10`), which v3's fixed frames never give to the caller. So
`AbiOk` lets it hold anything afterwards, and a caller can learn nothing about it
from a callee's `AbiOk`: the only stack information the caller gets back is through
`r10` (restored) and the memory below `s.r10 - 4096`, which includes the caller's own
frame and is unchanged outside the footprint.

The callee may still **read** the caller's frames (any stack address is accessible,
note §4.3); a spec puts such inputs in `pre`. If a callee is meant to write into the
caller's frame (an out-pointer to a stack slot), those bytes go in the footprint.

## Other components

* No fault: a return state exists only for runs that return (`Satisfies` asks for
  `runRet … = .exit s'`), so `AbiOk` has nothing to say about faults.
* `regions` (the region table) are unchanged. It is a property of the semantics too
  (no step changes it); it is listed so callers get it for free.
* `returnData` is unchanged: none of our builtins calls `sol_set_return_data`, and a
  function that does is outside this convention.
-/

namespace Sbpf

/-- The caller-saved registers `r0..r5` (not preserved across a call). -/
def callerSaved : List Reg := [0, 1, 2, 3, 4, 5]

/-- The callee-saved registers `r6..r9` and the frame pointer `r10` (restored by the
VM on the callee's `exit`). -/
def calleeSaved : List Reg := [6, 7, 8, 9, 10]

/-- End of the stack region under the Mollusk configuration:
`mmStackStart + max_call_depth * stack_frame_size` (note §4.1). -/
def stackEnd : Nat := mmStackStart.toNat + maxCallDepth * stackFrameSize

/-- The stack scratch of the function whose entry state is `s`: its own frame and all
deeper ones, `[s.r10 - 4096, stackEnd)`, never below the stack start. -/
def stackScratch (s : State) (a : BitVec 64) : Prop :=
  mmStackStart.toNat ≤ a.toNat ∧ (s.regs 10).toNat - stackFrameSize ≤ a.toNat ∧
    a.toNat < stackEnd

/-- The frame `call`/`callx` pushes when executed in state `c` (see `pushFrame`). -/
def callFrame (c : State) : Frame :=
  { retPc := c.pc + 1, savedRegs := fun k => c.regs ⟨6 + k.val, by omega⟩,
    savedFp := c.regs 10 }

/-- The calling convention, from the callee's entry state `s` to its return state
`s'` (see the module doc), with memory footprint `writes`:

1. `s` runs inside a frame `f` (the callee's own), and `s'` has popped exactly it:
   the frames are the caller's, and `pc` is `f.retPc`;
2. `r6..r9` and `r10` hold the values saved in `f`, i.e. the caller's at the call;
3. memory differs from `s` only in `writes` or the stack scratch;
4. the region table and the return data are unchanged.

(No fault is implied by `s'` being a return state.) -/
def AbiOk (writes : BitVec 64 → Prop) (s s' : State) : Prop :=
  ∃ f, s.frames = f :: s'.frames ∧
    s'.pc = f.retPc ∧
    (∀ k : Fin 4, s'.regs ⟨6 + k.val, by omega⟩ = f.savedRegs k) ∧
    s'.regs 10 = f.savedFp ∧
    (∀ a, ¬ writes a → ¬ stackScratch s a → s'.mem a = s.mem a) ∧
    s'.regions = s.regions ∧
    s'.returnData = s.returnData

/-- `AbiOk` is monotone in the footprint. -/
theorem AbiOk.mono {w w' : BitVec 64 → Prop} (h : ∀ a, w a → w' a) {s s' : State}
    (hok : AbiOk w s s') : AbiOk w' s s' := by
  obtain ⟨f, h1, h2, h3, h4, h5, h6, h7⟩ := hok
  exact ⟨f, h1, h2, h3, h4, fun a hw hs => h5 a (fun hw' => hw (h a hw')) hs, h6, h7⟩

/-- What a caller sees after a callee that was entered from the caller's state `c`
(so `s.frames = callFrame c :: c.frames`) returns with `AbiOk`: it is back at the
instruction after the call, with its own call stack, `r6..r9` and `r10`. -/
theorem AbiOk.caller {w : BitVec 64 → Prop} {c s s' : State}
    (hs : s.frames = callFrame c :: c.frames) (hok : AbiOk w s s') :
    s'.frames = c.frames ∧ s'.pc = c.pc + 1 ∧
      (∀ k : Fin 4, s'.regs ⟨6 + k.val, by omega⟩ = c.regs ⟨6 + k.val, by omega⟩) ∧
      s'.regs 10 = c.regs 10 := by
  obtain ⟨f, h1, h2, h3, h4, -⟩ := hok
  rw [hs, List.cons.injEq] at h1
  obtain ⟨rfl, h1⟩ := h1
  exact ⟨h1.symm, h2, h3, h4⟩

end Sbpf
