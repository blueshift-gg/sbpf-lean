NIGHTLY_TOOLCHAIN := nightly-2026-11-24

.PHONY: nightly-version lean difftest difftest-seeds test format clippy

nightly-version:
	@echo $(NIGHTLY_TOOLCHAIN)

# Build the model, the proof framework and the tests (Sbpf, Sbpf.Test.*) and
# sbpf-run, then check that nothing uses sorry or an axiom beyond propext,
# Classical.choice and Quot.sound (scripts/lean-check.sh).
lean:
	@lake build && scripts/lean-check.sh

# Differential test of the model (sbpf-run) against solana-sbpf 0.23.0: the
# constants of Sbpf/Constants.lean against the crates' (conformance/src/constants.rs),
# the regression cases, the coverage sweep and DIFFTEST_CASES generated cases,
# failing if any (opcode, edge class) pair of conformance/src/coverage.rs is
# left uncovered. On x86_64 the JIT is compared too.
DIFFTEST_CASES ?= 10000
DIFFTEST_SEED ?= 1
# e.g. --require-jit (CI on x86_64)
DIFFTEST_FLAGS ?=

difftest:
	@lake build sbpf-run
	@cd conformance && cargo run --locked --release --bin sbpf-difftest -- --regressions --cases $(DIFFTEST_CASES) --seed $(DIFFTEST_SEED) --sbpf-run ../.lake/build/bin/sbpf-run $(DIFFTEST_FLAGS)

# The directed cases (coverage sweep, directed ELFs and inputs) must reach
# their class for every seed, not only DIFFTEST_SEED: run the generated phase
# with a few generated cases for each seed of DIFFTEST_SEEDS.
DIFFTEST_SEEDS ?= 2 3 4 5 6 7 8 9 10 11 12 13
DIFFTEST_SEED_CASES ?= 100

difftest-seeds:
	@lake build sbpf-run
	@cd conformance && cargo build --locked --release --bin sbpf-difftest && \
	for s in $(DIFFTEST_SEEDS); do \
		echo "seed $$s"; \
		./target/release/sbpf-difftest --cases $(DIFFTEST_SEED_CASES) --seed $$s --sbpf-run ../.lake/build/bin/sbpf-run > target/difftest-seed.log 2>&1 \
			|| { grep -E "did not|MISSING|missing|ERROR|MISMATCH" target/difftest-seed.log; exit 1; }; \
	done; echo "difftest-seeds: OK"

# The conformance crate's unit tests (coverage targets, sweep, opcode sets, and
# the constants of Sbpf/Constants.lean against the crates', which needs sbpf-run).
test:
	@lake build sbpf-run
	@cd conformance && cargo test --locked --release

format:
	@cd conformance && cargo +$(NIGHTLY_TOOLCHAIN) fmt -- --check

clippy:
	@cd conformance && cargo +$(NIGHTLY_TOOLCHAIN) clippy --locked --all-targets -- -D warnings
