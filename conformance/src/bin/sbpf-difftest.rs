//! `sbpf-difftest`: the Lean model (`sbpf-run`) against solana-sbpf 0.23.0.
//! See `sbpf_lean_conformance::difftest` for what is compared.

use std::path::PathBuf;

use sbpf_lean_conformance::{self as conf, run};

const USAGE: &str = "usage: sbpf-difftest [--regressions] [--cases N] [--seed S] [--jobs J]
                     [--require-jit] [--sbpf-run PATH] [--regressions-dir DIR]
                     [--isa PATH] [--failures DIR] [--elf FILE]...

With neither --regressions, --cases nor --elf: the regressions and 10000 generated cases.
  --regressions        run the regression cases (conformance/tests/regressions/**/*.json)
  --cases N            generated cases (default 0 if only --regressions is given);
                       with N > 0 the coverage sweep runs first, and the run fails unless
                       the generated cases cover every (opcode, edge class) pair of the
                       target (conformance/src/coverage.rs); then N generated ELFs for the
                       loader (conformance/src/elf_load.rs), which must reach every outcome kind
  --elf FILE           load FILE in the model and in solana-sbpf and compare (repeatable)
  --seed S             generator seed (default 1)
  --jobs J             threads (default: available parallelism)
  --require-jit        fail unless the JIT was available and compared on every case
  --sbpf-run PATH      the model (default .lake/build/bin/sbpf-run of this checkout)
  --regressions-dir D  the regression cases (default conformance/tests/regressions)
  --isa PATH           the model's opcode table (default Sbpf/Isa.lean of this checkout)
  --failures DIR       where mismatching generated cases are saved
                       (default conformance/target/difftest-failures)
  --input-only N       only the program-input phase (src/input.rs): its
                       directed cases and N random ones";

fn usage_exit(msg: &str) -> ! {
    eprintln!("{msg}\n{USAGE}");
    std::process::exit(2)
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut cases: Option<u64> = None;
    let mut regressions = false;
    let mut require_jit = false;
    let mut o = run::Options {
        cases: 0,
        seed: 1,
        jobs: std::thread::available_parallelism().map_or(4, |n| n.get()),
        regressions: None,
        sbpf_run: conf::default_sbpf_run(),
        isa: conf::isa_path(),
        failures: conf::package_dir().join("conformance/target/difftest-failures"),
    };
    let mut regressions_dir = conf::regressions_dir();
    let mut elf_files: Vec<PathBuf> = Vec::new();
    let mut input_only: Option<u64> = None;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        let mut val = || {
            it.next()
                .cloned()
                .unwrap_or_else(|| usage_exit(&format!("{a} needs a value")))
        };
        match a.as_str() {
            "--cases" => cases = Some(val().parse().expect("--cases")),
            "--seed" => o.seed = val().parse().expect("--seed"),
            "--jobs" => o.jobs = val().parse().expect("--jobs"),
            "--regressions" => regressions = true,
            "--require-jit" => require_jit = true,
            "--sbpf-run" => o.sbpf_run = PathBuf::from(val()),
            "--regressions-dir" => regressions_dir = PathBuf::from(val()),
            "--isa" => o.isa = PathBuf::from(val()),
            "--failures" => o.failures = PathBuf::from(val()),
            "--elf" => elf_files.push(PathBuf::from(val())),
            "--input-only" => input_only = Some(val().parse().expect("--input-only")),
            "-h" | "--help" => {
                println!("{USAGE}");
                return;
            }
            _ => usage_exit(&format!("unknown argument {a}")),
        }
    }
    // Neither mode given: both.
    let both = !regressions && cases.is_none() && elf_files.is_empty();
    o.cases = cases.unwrap_or(if both { 10_000 } else { 0 });
    o.regressions = (regressions || both).then_some(regressions_dir);
    if !o.sbpf_run.is_file() {
        usage_exit(&format!(
            "no model at {} (run `lake build sbpf-run` in the sbpf-lean root, or pass --sbpf-run)",
            o.sbpf_run.display()
        ));
    }
    if let Some(n) = input_only {
        let s = conf::input::run(&o.sbpf_run, n, o.seed, o.jobs);
        run::finish(s.report("input"));
        return;
    }
    run::banner();
    if !elf_files.is_empty() && !regressions && cases.is_none() {
        run::finish(run::elf_files(&o.sbpf_run, &elf_files));
        return;
    }
    let mut ok = run::generic(&o);
    if !elf_files.is_empty() {
        ok &= run::elf_files(&o.sbpf_run, &elf_files);
    }
    ok &= run::jit_check(require_jit);
    run::finish(ok);
}
