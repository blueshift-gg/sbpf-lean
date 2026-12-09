import Sbpf.Env.Runtime

/-!
# Environment of curve and big-integer syscalls (group C)

The heavy primitives the model does not compute itself — the bn254 pairing product,
every BLS12-381 operation and the Poseidon hash — are an **oracle**: a table of answers
keyed by the primitive's name and its exact input bytes (`Sbpf/Syscalls/Curve.lean`
lists the names and the input layouts). The model reads an answer when it reaches the
primitive; a missing answer reads as "the primitive failed" (the syscall returns 1) and
is recorded in `CurveState.misses`, so that a client can supply it and run again (the
differential test computes the answers with the same Rust crates the syscalls use).
-/

namespace Sbpf

/-- Constant inputs of curve and big-integer syscalls (group C). -/
structure CurveEnv where
  /-- Oracle answers: `(primitive, input, output)`; `output = none`: the primitive
  fails (returns `None`/`Err`). -/
  oracle : List (String × Bytes × Option Bytes) := []
  deriving Inhabited

/-- Mutable state of curve and big-integer syscalls (group C). -/
structure CurveState where
  /-- Oracle queries that had no answer, in order. -/
  misses : List (String × Bytes) := []
  deriving Inhabited

end Sbpf
