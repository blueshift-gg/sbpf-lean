//! The generic difftest driver: the constants check, the opcode-set check,
//! the regression cases, and the generated phase (coverage sweep, random cases, coverage gate, and as
//! many generated ELFs for the loader).
//! `sbpf-difftest` is a thin CLI over it; a dependant that adds its own
//! cases (solana-compiler-builtins' `xtask difftest --builtins`) calls
//! `generic` and then `jit_check` around them.

use std::{
    path::{Path, PathBuf},
    sync::atomic::Ordering,
};

use crate::{coverage, difftest, elf_load, vm};

/// What `generic` runs.
pub struct Options {
    /// Generated cases after the coverage sweep (0: no generated phase, and
    /// no sweep or gate either).
    pub cases: u64,
    pub seed: u64,
    pub jobs: usize,
    /// Run every `*.json` under this directory (subdirectories included).
    pub regressions: Option<PathBuf>,
    /// The model executable.
    pub sbpf_run: PathBuf,
    /// The model's `Sbpf/Isa.lean`, for the opcode-set check.
    pub isa: PathBuf,
    /// Where mismatching generated cases are saved (regression format).
    pub failures: PathBuf,
}

/// The reference line printed first.
pub fn banner() {
    println!(
        "reference: solana-sbpf 0.23.0 interpreter{}",
        if cfg!(target_arch = "x86_64") {
            " + JIT"
        } else {
            " (no JIT on this host)"
        }
    );
}

/// The opcode-set check: `coverage::OPCODES`, the model's `mnemonic` table in
/// `isa` and the v3 verifier must agree.
pub fn opcode_set(isa: &Path) -> bool {
    match coverage::check_opcode_set(isa, &vm::loaders()) {
        Ok(n) => {
            println!(
                "opcode set: {n} opcodes; {}, the coverage target and the v3 verifier agree",
                isa.display()
            );
            true
        }
        Err(e) => {
            println!("opcode set: MISMATCH\n  {}", e.replace('\n', "\n  "));
            false
        }
    }
}

/// The constants check (`crate::constants`), the opcode-set check, the
/// regressions (if any) and the generated phase (if `cases > 0`) with its
/// coverage gate. Prints a report; returns whether everything passed.
pub fn generic(o: &Options) -> bool {
    let mut ok = crate::constants::report(&o.sbpf_run);
    ok &= opcode_set(&o.isa);
    match crate::syscalls::registry_matches(&vm::loaders()) {
        Ok(n) => println!(
            "syscall registry: {n} syscalls, conformance/src/syscalls/mod.rs and the loader agree; modelled: {}",
            crate::syscalls::modelled().len()
        ),
        Err(e) => {
            println!("syscall registry: MISMATCH\n  {}", e.replace('\n', "\n  "));
            ok = false;
        }
    }
    if let Some(dir) = &o.regressions {
        let s = difftest::regressions(&o.sbpf_run, dir);
        ok &= s.report("regressions");
    }
    if o.cases > 0 {
        let t = std::time::Instant::now();
        let s = difftest::random(&o.sbpf_run, o.cases, o.seed, o.jobs);
        ok &= s.report(&format!(
            "generated (seed {}, {} sweep + {} random, {:.1?})",
            o.seed,
            coverage::sweep_len(),
            o.cases,
            t.elapsed()
        ));
        s.save_failures(&o.failures);
        // The coverage gate: every target pair, from agreeing cases.
        let gate = coverage::report("  coverage gate", &s.coverage);
        println!("{gate}");
        if !coverage::missing(&s.coverage).is_empty() {
            ok = false;
        }
        // The ELF loader: as many generated (mutated) ELFs, with its own gate.
        let t = std::time::Instant::now();
        let e = elf_load::random(&o.sbpf_run, o.cases, o.seed, o.jobs);
        ok &= e.report(
            &format!("ELF loader (seed {}, {:.1?})", o.seed, t.elapsed()),
            true,
        );
        // The program input (group E): directed cases and a quarter as many
        // random ones, with their own coverage gate.
        let t = std::time::Instant::now();
        let n = (o.cases / 4).max(1);
        let s = crate::input::run(&o.sbpf_run, n, o.seed, o.jobs);
        ok &= s.report(&format!(
            "input (seed {}, {} directed + {n} random, {:.1?})",
            o.seed,
            crate::input::TARGETS.len(),
            t.elapsed()
        ));
    }
    ok
}

/// Load ELF files in the model and in solana-sbpf and compare (no gate).
pub fn elf_files(sbpf_run: &Path, paths: &[PathBuf]) -> bool {
    elf_load::files(sbpf_run, paths).report("ELF files", false)
}

/// Report the JIT runs; with `require_jit`, fail unless the JIT was compared.
pub fn jit_check(require_jit: bool) -> bool {
    let jit_runs = difftest::JIT_RUNS.load(Ordering::Relaxed);
    println!("JIT runs compared: {jit_runs}");
    if require_jit && (!cfg!(target_arch = "x86_64") || jit_runs == 0) {
        println!("--require-jit: the JIT was not compared (needs an x86_64 host)");
        return false;
    }
    true
}

/// Print the verdict and exit 1 on failure.
pub fn finish(ok: bool) {
    if !ok {
        println!("difftest: FAILED");
        std::process::exit(1);
    }
    println!("difftest: OK");
}
