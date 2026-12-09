//! Differential testing of the Lean sBPF v3 model (`sbpf-run`, built from
//! this repository's `Sbpf/`) against `solana-sbpf` 0.23.0 with the real
//! `solana-syscalls` 4.3.0 syscalls, configured as Mollusk 0.16.0 / agave 4.3
//! configure them (docs/sbpf-v3-semantics.md).
//!
//! - `vm`: the reference VM and runtime;
//! - `constants`: the model's VM and runtime constants (`Sbpf/Constants.lean`)
//!   against the crates';
//! - `elf`: a minimal v3 ELF writer and reader;
//! - `elf_load`: the ELF loader and verifier (`Sbpf.loadElf`) against
//!   `Executable::load` + `RequisiteVerifier`;
//! - `generate`: random programs and their memory layouts;
//! - `coverage`: the (opcode, edge class) coverage target, its sweep and the
//!   opcode-set check against `Sbpf/Isa.lean` and the v3 verifier;
//! - `difftest`: cases, the reference run, the model process, comparison,
//!   the regression and generated phases;
//! - `input`: the program input (serialization, the access-violation handler,
//!   deserialization) against the runtime's (group E);
//! - `run`: the generic driver the `sbpf-difftest` binary (and dependants
//!   such as solana-compiler-builtins' `xtask difftest`) call.

pub mod constants;
pub mod coverage;
pub mod difftest;
pub mod elf;
pub mod elf_load;
pub mod env;
pub mod generate;
pub mod input;
pub mod run;
pub mod syscalls;
pub mod vm;

use std::path::{Path, PathBuf};

/// The sbpf-lean checkout this crate was built from (the Lake package root).
pub fn package_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("conformance/ has a parent")
        .to_path_buf()
}

/// The model's opcode table (`mnemonic`), which `coverage::check_opcode_set`
/// compares with the coverage target and the v3 verifier.
pub fn isa_path() -> PathBuf {
    package_dir().join("Sbpf/Isa.lean")
}

/// The regression cases (`conformance/tests/regressions/**/*.json`).
pub fn regressions_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/regressions")
}

/// `sbpf-run` as `lake build sbpf-run` leaves it in this checkout.
pub fn default_sbpf_run() -> PathBuf {
    package_dir().join(".lake/build/bin/sbpf-run")
}
