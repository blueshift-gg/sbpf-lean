# sbpf-lean

A Lean 4 model of sBPF v3, as executed by `solana-sbpf` 0.23.0 under the
configuration Mollusk 0.16.0 and agave 4.3 (`solana-program-runtime` /
`solana-syscalls` 4.3.0) use, together with a proof framework for sBPF
bytecode and a differential tester that checks the model against the real VM.

It was extracted from
[solana-compiler-builtins](https://github.com/blueshift-gg/solana-compiler-builtins),
where it is used to prove the shipped builtins (`__multi3`, `__udivti3`,
`memcpy`, `__adddf3`, ...) correct on their sBPF v3 bytes, CU bounds included.

Lean core and Std only (no Mathlib); the toolchain is pinned in `lean-toolchain`.

## What is in it

| Path | |
|---|---|
| `Sbpf/Isa.lean`, `Decode.lean`, `Chunks.lean` | instruction set, decoder, the v3 `RequisiteVerifier`, an assembler |
| `Sbpf/Constants.lean` | every VM and runtime constant (memory map, stack, heap, CU limits, account and resize limits, CPI depth and sizes, syscall costs), each with its source |
| `Sbpf/State.lean`, `Env.lean`, `Env/`, `Memory.lean`, `Semantics.lean` | machine state (with the runtime environment, the log and the syscalls' state), memory regions and address translation, `step` / `run` |
| `Sbpf/Syscalls.lean`, `Syscalls/` | all 42 registered syscalls, each exact in cost (staged charges included), translation order, faults, writes, `r0` and log: registry, syscall monad and translation helpers (`Basic.lean`), and one file per group: `Mem`, `Log`, `Runtime`, `Sysvar`, `Hash` (SHA-256, Keccak-256, BLAKE3, SHA-512), `Pda`, `Curve` (secp256k1, curve25519, bn254 incl. the pairing, BLS12-381, big_mod_exp, Poseidon, all computed in Lean) and `Cpi` (the caller side exactly; the callee is a recorded run of the real callee) |
| `Sbpf/Input.lean` | the program input: `serialize_parameters` (byte layout, account data regions, the growth reserve and the access-violation handler, the instructions sysvar), `deserialize_parameters`, and `initState`, the entrypoint state program-level proofs start from |
| `Sbpf/Elf.lean` | the v3 ELF loader and `RequisiteVerifier` with their exact error kinds, and `loadElf` / `initState` from ELF bytes |
| `Sbpf/Abi.lean`, `Triple.lean` | the calling convention, specs (`Spec`: `pre`, `post`, `writes`, `cuBound`) and the triple `Satisfies p entry spec`; `Verified` adds the non-vacuity side conditions |
| `Sbpf/Cfg.lean`, `Symbolic.lean`, `Vcgen.lean`, `VcgenTac.lean` | text views, the control-flow graph, a verified VC generator (`vcgen_sound`, `vcgen_verified`) with loop invariants, variants and call summaries (`Annot`), and the `vcgen_tac` tactic that discharges its obligations |
| `Sbpf/VcSplit.lean` | the same obligations as separate theorems (`EntryVC`, `CutVC`, `vcgen_sound_split`, `vc_run`), to bound the memory of large proofs |
| `Sbpf/NoVacuity.lean` | semantic no-vacuity checks: `Satisfies.refute`, `refute_post`, `refute_cu`, `refute_fault`, and `runDepthV` to run bytecode in the kernel |
| `Sbpf/Main.lean`, `Run/`, `SbpfRun.lean` | `sbpf-run`, the model as a JSON-lines process (the differential tester's model side; `Run/<Group>.lean` read each group's environment) |
| `Sbpf/Check.lean` | a generic driver for running named functions of a fixed program in the model (used by solana-compiler-builtins' `sbpf-check` and `cu-bound`) |
| `Sbpf/Test/` | tests: decoding, semantics, triples, the VC generator (with negative "must fail" checks) |
| `docs/sbpf-v3-semantics.md` | the normative reference the model is written from (the "note" the Lean sources cite), with source citations into `solana-sbpf` and agave |
| `conformance/` | the differential tester (Rust): `sbpf-lean-conformance` library and the `sbpf-difftest` binary |

Every theorem rests only on the kernel and `propext`, `Classical.choice`,
`Quot.sound`: no `sorry`, no `native_decide`, no `bv_decide`. `make lean`
checks this for every declaration of the `Sbpf` library (`scripts/lean-check.sh`).

## Building and checking

```sh
make lean       # lake build (Sbpf, Sbpf.Test.*, sbpf-run) + sorry/axiom check
make difftest   # model vs solana-sbpf: regressions, coverage sweep, 10000 generated cases
make test       # the conformance crate's unit tests (and the constants check)
```

`make difftest` takes `DIFFTEST_CASES`, `DIFFTEST_SEED` and `DIFFTEST_FLAGS`
(e.g. `--require-jit`). It needs elan and stable Rust.

## The differential tester

`conformance/` runs each case in the reference (the `solana-sbpf` interpreter
with Mollusk's exact `Config` and the real agave syscalls, the interpreter again
with register tracing, and the JIT on x86_64) and in `sbpf-run`, and requires
agreement on the status or fault kind, the CU left, the full register trace,
the log, and on exit the registers, return data and memory. Each case carries a
runtime environment (`conformance/src/env.rs`: sysvars, epoch stakes, log limit,
instruction trace) that configures the real `InvokeContext`. See the module doc
of `conformance/src/difftest.rs`.

A run has six parts:

- the constants check: every constant of `Sbpf/Constants.lean` against the value
  the real crates give (`conformance/src/constants.rs`; note §1.4). When the VM
  changes, bump the crate versions and `make difftest` lists every constant that
  moved;
- the opcode-set check: the coverage target's opcode list, the model's
  `mnemonic` table (`Sbpf/Isa.lean`) and the opcodes the v3 verifier accepts
  must be the same 113 opcodes; and the syscall registry check against the
  loader's 42 syscalls;
- the regression cases, `conformance/tests/regressions/**/*.json` (1,100
  boundary cases: `callx` depth checks, exact-CU exhaustion, region straddles,
  one anchor per ALU32 op for its sign or zero extension, ...; regenerate with
  the scripts in `conformance/tests/`);
- the generated phase: a coverage sweep (one directed case per (opcode or
  syscall, edge class) pair) and then N random programs. The run fails unless
  the agreeing cases cover every pair of the target (`conformance/src/coverage.rs`,
  and per syscall group `conformance/src/syscalls/`).
- the ELF loader phase: generated and mutated ELFs through the Lean loader and
  verifier and through `Executable::load` + `RequisiteVerifier` (`conformance/src/elf_load.rs`),
  gated on every outcome kind; `--elf FILE` compares real `.so` files;
- the program-input phase: serialization, stores through the access-violation
  handler, memory syscalls into account data and deserialization against the
  runtime (`conformance/src/input.rs`), gated on every class.

`make difftest-seeds` reruns the directed cases under further seeds.

```sh
lake build sbpf-run
cd conformance && cargo run --release --bin sbpf-difftest -- --regressions --cases 10000
```

`sbpf-difftest --help` lists the options. A mismatching generated case is saved
under `conformance/target/difftest-failures/` in the regression format.

## Using it from another Lake package

```toml
# lakefile.toml
[[require]]
name = "sbpf-lean"
git = "https://github.com/blueshift-gg/sbpf-lean"
rev = "<commit>"
# or, for a local checkout next to yours:
# path = "../sbpf-lean"
```

then `import Sbpf` (or individual modules such as `Sbpf.VcgenTac`,
`Sbpf.VcSplit`, `Sbpf.NoVacuity`). The dependent package must use the same
toolchain (`lean-toolchain`). `lake build sbpf-run` from the dependent package
builds the model executable; `lake query sbpf-run` prints its path.

To reuse the differential tester from Rust, depend on the library crate:

```toml
sbpf-lean-conformance = { git = "https://github.com/blueshift-gg/sbpf-lean", rev = "<commit>" }
```

and call `sbpf_lean_conformance::run::generic` (opcode set, regressions,
generated phase) plus your own cases through `difftest::check`.

## License

MIT, see `LICENSE`.
