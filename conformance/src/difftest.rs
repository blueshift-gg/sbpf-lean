//! Differential test of the Lean model (`sbpf-run`, Sbpf/Main.lean)
//! against `solana-sbpf` 0.23.0 (`crate::vm`).
//!
//! A case is a program, its initial registers and memory regions, and a CU
//! budget. The reference runs it three times (four on x86_64): in the
//! interpreter with the exact Mollusk `Config`, in the interpreter with
//! register tracing on (which must not change the outcome), and with the JIT
//! when it exists. The model runs it once. They must agree on:
//!
//! - the status: `exit`, or the fault kind (`vm::fault_name`);
//! - the CU meter left, as the runtime reports it (depleted on non-syscall
//!   faults, rt/vm.rs:364-384);
//! - the register trace: the number of steps and a hash of `[r0..r10, pc]`
//!   before every step (so every intermediate register value);
//! - on exit: all 11 registers, `r0` as the program result, the return data,
//!   and memory: every byte of every region for generated cases, else the
//!   bytes the VM changed plus every range the model wrote.
//!
//! On x86_64 the JIT must agree with the interpreter: on exit, on the status,
//! `r0`, CU, return data and memory; on a fault, on its kind and the CU (the
//! runtime discards a failed run's memory and return data, and the JIT may
//! have run a few more straight-line instructions before it noticed the
//! meter: it only checks it at branches, calls and every
//! `instruction_meter_checkpoint_distance` instructions, sbpf/jit.rs:439-442,
//! 996-1008). For the same reason, when the interpreter ran out of CUs, the
//! JIT may report another non-syscall fault (one of those extra instructions
//! faulted); that is tolerated and counted in the "review focus" line.
//!
//! Coverage (`crate::coverage`): each agreeing case reports the (opcode,
//! edge class) pairs its VM trace exercised; disagreeing cases count for
//! nothing. The generated phase (`random`) first runs the coverage sweep, one
//! directed case per target pair, each of which must exercise its own pair,
//! then the random cases. `sbpf-difftest` (`crate::run`) fails if the
//! generated phase leaves a pair of `coverage::targets` uncovered, and checks
//! at start that the target's opcode set is the model's (Sbpf/Isa.lean) and
//! the v3 verifier's. To add a class, see the module doc of `coverage`.

use std::{
    collections::{BTreeMap, BTreeSet},
    io::{BufRead, BufReader, BufWriter, Write},
    path::{Path, PathBuf},
    process::{Child, ChildStdin, ChildStdout, Command, Stdio},
    sync::{
        atomic::{AtomicU64, Ordering},
        Arc, Mutex,
    },
};

use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

use crate::{
    coverage::{self, Pair},
    elf,
    env::Env,
    generate,
    vm::{self, Exe, Loaders, Mode, RegionSpec, VmRun},
};

pub mod hexser {
    use serde::{Deserialize, Deserializer, Serializer};

    pub fn encode(b: &[u8]) -> String {
        b.iter().map(|x| format!("{x:02x}")).collect()
    }
    pub fn decode(s: &str) -> Result<Vec<u8>, String> {
        if !s.len().is_multiple_of(2) {
            return Err("odd hex".into());
        }
        (0..s.len() / 2)
            .map(|k| u8::from_str_radix(&s[2 * k..2 * k + 2], 16).map_err(|e| e.to_string()))
            .collect()
    }
    pub fn serialize<S: Serializer>(b: &[u8], s: S) -> Result<S::Ok, S::Error> {
        s.serialize_str(&encode(b))
    }
    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Vec<u8>, D::Error> {
        let s = String::deserialize(d)?;
        decode(&s).map_err(serde::de::Error::custom)
    }
}

fn yes() -> bool {
    true
}

/// A self-contained case (the regression file format).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Case {
    pub name: String,
    #[serde(default)]
    pub note: String,
    #[serde(with = "hexser")]
    pub text: Vec<u8>,
    #[serde(with = "hexser", default)]
    pub rodata: Vec<u8>,
    pub entry: u64,
    pub cu: u64,
    pub regs: [u64; 11],
    pub regions: Vec<RegionSpec>,
    /// Compare every region byte (else the changed bytes and the model's writes).
    #[serde(default = "yes")]
    pub full_mem: bool,
    /// The runtime environment (`crate::env`).
    #[serde(default, skip_serializing_if = "Env::is_default")]
    pub env: Env,
}

/// A loaded program: one ELF under both loaders.
pub struct Prog {
    pub text_id: String,
    pub text: Vec<u8>,
    pub rodata: Vec<u8>,
    /// The rodata's host address modulo 16 (`Region.hostOff`).
    pub rodata_host_off: u64,
    pub vaddr: u64,
    pub exact: Exe,
    pub traced: Exe,
}

impl Prog {
    pub fn from_elf(text_id: String, bytes: &[u8], loaders: &Loaders) -> Result<Self, String> {
        let p = elf::parse(bytes)?;
        Ok(Prog {
            text_id,
            text: p.text,
            rodata: p.rodata,
            rodata_host_off: (p.rodata_offset % 16) as u64,
            vaddr: p.vaddr,
            exact: vm::load(bytes, &loaders.exact, true)?,
            traced: vm::load(bytes, &loaders.traced, false)?,
        })
    }
}

/// The reference outcome of a case.
pub struct Reference {
    pub run: VmRun,
    pub status: String,
    pub trace_hash: u64,
    pub steps: u64,
    /// Findings that are not model mismatches (tracing changed the outcome,
    /// JIT disagreement).
    pub problems: Vec<String>,
    /// The JIT reported another non-syscall fault where the interpreter ran
    /// out of CUs (tolerated, see the module doc).
    pub jit_tolerated: Option<String>,
}

/// JIT runs performed (for `--require-jit`).
pub static JIT_RUNS: AtomicU64 = AtomicU64::new(0);

pub fn trace_hash(trace: &[[u64; 12]]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for e in trace {
        for w in e {
            h = (h ^ w).wrapping_mul(0x0000_0100_0000_01b3);
        }
    }
    h
}

fn status(r: &VmRun) -> String {
    match &r.result {
        Ok(_) => "exit".into(),
        Err(e) => vm::fault_name(e),
    }
}

fn same_outcome(a: &VmRun, b: &VmRun) -> bool {
    status(a) == status(b)
        && a.result.as_ref().ok() == b.result.as_ref().ok()
        && a.remaining == b.remaining
        && a.return_data == b.return_data
        && a.mem == b.mem
        && a.logs == b.logs
        && a.cpi == b.cpi
}

pub fn reference(prog: &Prog, case: &Case) -> Reference {
    let exact = vm::run_env(
        &prog.exact,
        &case.regions,
        &case.regs,
        case.cu,
        Mode::Interpreted,
        &case.env,
    );
    let traced = vm::run_env(
        &prog.traced,
        &case.regions,
        &case.regs,
        case.cu,
        Mode::Interpreted,
        &case.env,
    );
    let mut problems = Vec::new();
    if !same_outcome(&exact, &traced) {
        problems.push(format!(
            "register tracing changed the VM outcome: {} vs {}",
            status(&exact),
            status(&traced)
        ));
    }
    #[cfg(not(target_arch = "x86_64"))]
    let jit_tolerated = None;
    #[cfg(target_arch = "x86_64")]
    let jit_tolerated = {
        let jit = vm::run_env(
            &prog.exact,
            &case.regions,
            &case.regs,
            case.cu,
            Mode::Jit,
            &case.env,
        );
        JIT_RUNS.fetch_add(1, Ordering::Relaxed);
        let (si, sj) = (status(&exact), status(&jit));
        // A failed run's memory and return data are discarded by the runtime,
        // so a fault compares by kind and meter only.
        let agree = if si == "exit" {
            same_outcome(&exact, &jit)
        } else {
            si == sj && exact.remaining == jit.remaining
        };
        let tolerated = !agree
            && si == "cuExceeded"
            && sj != "syscall"
            && sj != "exit"
            && jit.remaining == exact.remaining;
        if !agree && !tolerated {
            problems.push(format!(
                "JIT disagrees with the interpreter: {si} r0={:?} cu={} vs {sj} r0={:?} cu={}",
                exact.result.as_ref().ok(),
                exact.remaining,
                jit.result.as_ref().ok(),
                jit.remaining
            ));
        }
        tolerated.then_some(sj)
    };
    let trace = traced.trace;
    Reference {
        status: status(&exact),
        trace_hash: trace_hash(&trace),
        steps: trace.len() as u64,
        run: VmRun { trace, ..exact },
        problems,
        jit_tolerated,
    }
}

/// The `env` of `sbpf-run`'s input for `case` (`vm::model_env`, with the
/// allocator's heap size, which defaults to the heap region's length).
pub fn model_env(case: &Case) -> Value {
    let mut e = vm::model_env(&case.env);
    let heap = case.env.heap_size.unwrap_or_else(|| {
        case.regions
            .iter()
            .find(|r| r.vaddr == solana_sbpf::ebpf::MM_HEAP_START)
            .map_or(0, |r| r.len)
    });
    e["heap_size"] = json!(heap);
    e
}

/// A running `sbpf-run`.
pub struct Model {
    child: Child,
    stdin: BufWriter<ChildStdin>,
    stdout: BufReader<ChildStdout>,
    sent: BTreeSet<String>,
}

impl Model {
    pub fn spawn(path: &Path) -> Result<Self, String> {
        let mut child = Command::new(path)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .map_err(|e| format!("cannot run {}: {e}", path.display()))?;
        Ok(Model {
            stdin: BufWriter::new(child.stdin.take().unwrap()),
            stdout: BufReader::new(child.stdout.take().unwrap()),
            child,
            sent: BTreeSet::new(),
        })
    }

    pub fn run(
        &mut self,
        prog: &Prog,
        case: &Case,
        check: &[(u64, u64)],
        trace: bool,
    ) -> Result<Value, String> {
        let mut regions = vec![json!({
            "vaddr": 0, "len": prog.rodata.len(), "writable": false,
            "data": hexser::encode(&prog.rodata), "host_off": prog.rodata_host_off,
        })];
        regions.extend(case.regions.iter().map(|r| {
            json!({"vaddr": r.vaddr, "len": r.len, "writable": r.writable,
                   "data": hexser::encode(&r.data)})
        }));
        regions.extend(crate::syscalls::cpi::model_regions(&case.env));
        let mut msg = json!({
            "text_id": prog.text_id,
            "vaddr": prog.vaddr,
            "entry": case.entry,
            "cu": case.cu,
            "regs": case.regs,
            "regions": regions,
            "check": check.iter().map(|(a, n)| json!([a, n])).collect::<Vec<_>>(),
            "trace": trace,
            "env": model_env(case),
        });
        if self.sent.insert(prog.text_id.clone()) {
            msg["text"] = json!(hexser::encode(&prog.text));
        }
        // The curve oracle (`crate::syscalls::curve::answer_misses`): answer the
        // queries the model could not, and run again until it has every answer.
        let mut v = self.request(&msg)?;
        for _ in 0..64 {
            let answers = crate::syscalls::curve::answer_misses(&v);
            if answers.is_empty() {
                break;
            }
            crate::syscalls::curve::add_answers(&mut msg["env"]["curve"], answers);
            v = self.request(&msg)?;
        }
        Ok(v)
    }

    /// Send one line to `sbpf-run` and read its answer.
    pub fn request(&mut self, msg: &Value) -> Result<Value, String> {
        let io = |e: std::io::Error| format!("sbpf-run: {e}");
        serde_json::to_writer(&mut self.stdin, msg).map_err(|e| e.to_string())?;
        self.stdin.write_all(b"\n").map_err(io)?;
        self.stdin.flush().map_err(io)?;
        let mut line = String::new();
        self.stdout.read_line(&mut line).map_err(io)?;
        if line.is_empty() {
            return Err("sbpf-run exited".into());
        }
        let v: Value = serde_json::from_str(&line).map_err(|e| format!("sbpf-run output: {e}"))?;
        if let Some(e) = v.get("error") {
            return Err(format!("sbpf-run error: {e}"));
        }
        Ok(v)
    }
}

impl Model {
    /// Send one raw request line and read the reply (input cases,
    /// `crate::input`).
    pub fn raw(&mut self, msg: &Value) -> Result<Value, String> {
        let io = |e: std::io::Error| format!("sbpf-run: {e}");
        serde_json::to_writer(&mut self.stdin, msg).map_err(|e| e.to_string())?;
        self.stdin.write_all(b"\n").map_err(io)?;
        self.stdin.flush().map_err(io)?;
        let mut line = String::new();
        self.stdout.read_line(&mut line).map_err(io)?;
        if line.is_empty() {
            return Err("sbpf-run exited".into());
        }
        let v: Value = serde_json::from_str(&line).map_err(|e| format!("sbpf-run output: {e}"))?;
        if let Some(e) = v.get("error").filter(|e| e.is_string()) {
            return Err(format!("sbpf-run error: {e}"));
        }
        Ok(v)
    }
}

impl Drop for Model {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// The byte at `addr` after the VM run, if it is in a region.
fn vm_byte(prog: &Prog, case: &Case, run: &VmRun, addr: u64) -> Option<u8> {
    if addr < prog.rodata.len() as u64 {
        return Some(prog.rodata[addr as usize]);
    }
    for (r, m) in case.regions.iter().zip(&run.mem) {
        if addr >= r.vaddr && addr - r.vaddr < r.len {
            return Some(m[(addr - r.vaddr) as usize]);
        }
    }
    crate::syscalls::cpi::vm_byte(&run.cpi, addr)
}

/// Memory ranges to report: everything for `full_mem`, else every maximal
/// run of bytes the VM changed.
pub fn check_ranges(prog: &Prog, case: &Case, run: &VmRun) -> Vec<(u64, u64)> {
    if case.full_mem {
        let mut v = vec![(0, prog.rodata.len() as u64)];
        v.extend(case.regions.iter().map(|r| (r.vaddr, r.len)));
        return v;
    }
    let mut out = Vec::new();
    for (r, m) in case.regions.iter().zip(&run.mem) {
        let init = |k: usize| r.data.get(k).copied().unwrap_or(0);
        let mut k = 0;
        while k < m.len() {
            if m[k] != init(k) {
                let s = k;
                while k < m.len() && m[k] != init(k) {
                    k += 1;
                }
                out.push((r.vaddr + s as u64, (k - s) as u64));
            } else {
                k += 1;
            }
        }
    }
    out
}

fn num(v: &Value, k: &str) -> Option<u64> {
    v.get(k).and_then(Value::as_u64)
}

/// Differences between the model's outcome `m` and the reference.
pub fn compare(prog: &Prog, case: &Case, r: &Reference, m: &Value) -> Vec<String> {
    let mut d = Vec::new();
    let mstatus = match m.get("status").and_then(Value::as_str) {
        Some("exit") => "exit".to_string(),
        Some("fault") => m["fault"].as_str().unwrap_or("?").to_string(),
        other => format!("{other:?}"),
    };
    if mstatus != r.status {
        d.push(format!("status: model {mstatus}, vm {}", r.status));
    }
    if num(m, "cu") != Some(r.run.remaining) {
        d.push(format!(
            "cu: model {:?}, vm {}",
            num(m, "cu"),
            r.run.remaining
        ));
    }
    let mlogs: Vec<String> = m["log"]
        .as_array()
        .map(|a| {
            a.iter()
                .filter_map(Value::as_str)
                .map(String::from)
                .collect()
        })
        .unwrap_or_default();
    let vlogs: Vec<String> = r.run.logs.iter().map(|l| hexser::encode(l)).collect();
    if mlogs != vlogs {
        let show = |ls: &[String]| {
            ls.iter()
                .map(|l| {
                    String::from_utf8_lossy(&hexser::decode(l).unwrap_or_default()).into_owned()
                })
                .collect::<Vec<_>>()
        };
        d.push(format!(
            "log: model {:?}, vm {:?}",
            show(&mlogs),
            show(&vlogs)
        ));
    }
    if num(m, "steps") != Some(r.steps) || num(m, "trace_hash") != Some(r.trace_hash) {
        d.push(format!(
            "trace: model {:?} steps, vm {} steps (or hashes differ)",
            num(m, "steps"),
            r.steps
        ));
    }
    if mstatus == "exit" && r.status == "exit" {
        let mregs: Vec<u64> = m["regs"]
            .as_array()
            .map(|a| a.iter().filter_map(Value::as_u64).collect())
            .unwrap_or_default();
        let last = r
            .run
            .trace
            .last()
            .map(|e| e[..11].to_vec())
            .unwrap_or_default();
        if mregs != last {
            d.push(format!("regs: model {mregs:x?}, vm {last:x?}"));
        }
        if mregs.first().copied() != r.run.result.as_ref().ok().copied() {
            d.push(format!(
                "r0: model {:?}, vm {:?}",
                mregs.first(),
                r.run.result.as_ref().ok()
            ));
        }
        let rd = m["return_data"].as_str().unwrap_or("");
        if rd != hexser::encode(&r.run.return_data) {
            d.push(format!(
                "return data: model {rd}, vm {}",
                hexser::encode(&r.run.return_data)
            ));
        }
        let rp = m["return_program"].as_str().unwrap_or("");
        if rp != hexser::encode(&r.run.return_program) {
            d.push(format!(
                "return program: model {rp}, vm {}",
                hexser::encode(&r.run.return_program)
            ));
        }
        let mut covered = BTreeSet::new();
        for e in m["mem"].as_array().into_iter().flatten() {
            let start = e[0].as_u64().unwrap_or(0);
            let bytes = hexser::decode(e[1].as_str().unwrap_or("")).unwrap_or_default();
            for (k, b) in bytes.iter().enumerate() {
                let a = start + k as u64;
                covered.insert(a);
                if vm_byte(prog, case, &r.run, a) != Some(*b) {
                    d.push(format!(
                        "mem[{a:#x}]: model {b:#04x}, vm {:?}",
                        vm_byte(prog, case, &r.run, a)
                    ));
                    break;
                }
            }
        }
        d.extend(crate::syscalls::cpi::compare(&r.run.cpi, m));
        for (a, n) in check_ranges(prog, case, &r.run) {
            if (a..a + n).any(|x| !covered.contains(&x)) {
                d.push(format!("mem: model did not report [{a:#x}, +{n})"));
                break;
            }
        }
    }
    d
}

/// The first step where the model's trace and the VM's differ.
pub fn first_divergence(model: &Value, vm: &[[u64; 12]]) -> String {
    let mt: Vec<Vec<u64>> = model["trace"]
        .as_array()
        .map(|a| {
            a.iter()
                .map(|e| {
                    e.as_array()
                        .unwrap()
                        .iter()
                        .filter_map(Value::as_u64)
                        .collect()
                })
                .collect()
        })
        .unwrap_or_default();
    for (k, (a, b)) in mt.iter().zip(vm).enumerate() {
        // model entries are [r0..r10, pc]
        if a[..] != b[..] {
            return format!(
                "first divergence at step {k}:\n  model {a:x?}\n  vm    {b:x?}\n  previous vm {:x?}",
                if k > 0 { Some(vm[k - 1]) } else { None }
            );
        }
    }
    format!(
        "traces agree on the common prefix (model {} steps, vm {})",
        mt.len(),
        vm.len()
    )
}

pub struct Checked {
    pub mismatch: Option<String>,
    pub problems: Vec<String>,
    pub status: String,
    /// Opcodes the VM executed.
    pub opcodes: BTreeSet<u8>,
    /// Review Focus counters (see `focus`).
    pub focus: BTreeMap<&'static str, u64>,
    /// The coverage pairs the case exercised, if the model and the VM
    /// agreed on it (empty otherwise; see `coverage`).
    pub pairs: BTreeSet<Pair>,
}

/// Which Review Focus situations a reference run exercised (each counted once
/// per case):
///
/// - `exit with 0 CU left`: the last instruction ran with exactly 1 CU left;
/// - `cuExceeded`: the meter ran out before an instruction;
/// - `syscall over budget`: a syscall's own charge exceeded the meter;
/// - `sol_remaining_compute_units` / `... twice`: the syscall returned (once,
///   or at least twice, so the difference of two readings is checked);
/// - `straddling access`: a load, store or syscall slice that starts inside a
///   region and ends past it;
/// - `v3 ALU32 add/sub/mul`, `div/mod imm`, `JMP32`, `callx`: executions of
///   the instructions whose v3 behaviour differs from classic eBPF.
fn focus(prog: &Prog, case: &Case, r: &Reference) -> BTreeMap<&'static str, u64> {
    use solana_sbpf::error::EbpfError;
    let mut f = BTreeMap::new();
    let mut hit = |k: &'static str| {
        f.insert(k, 1);
    };
    if let Some(k) = &r.jit_tolerated {
        // A handful of distinct names at most.
        hit(Box::leak(
            format!("JIT {k} where the interpreter ran out of CU").into_boxed_str(),
        ));
    }
    match &r.run.result {
        Ok(_) if r.run.remaining == 0 => hit("exit with 0 CU left"),
        Err(EbpfError::ExceededMaxInstructions) => hit("cuExceeded"),
        _ => {}
    }
    let spans: Vec<(u64, u64)> = std::iter::once((0, prog.rodata.len() as u64))
        .chain(case.regions.iter().map(|g| (g.vaddr, g.len)))
        .collect();
    let straddles = |addr: u64, len: u64| {
        spans
            .iter()
            .any(|&(s, n)| addr >= s && addr - s < n && addr - s + len > n)
    };
    let mut err = r.run.result.as_ref().err();
    let inner;
    if let Some(EbpfError::SyscallError(e)) = err {
        if let Some(ie) = e.downcast_ref::<solana_program_runtime::__private::InstructionError>() {
            if *ie
                == solana_program_runtime::__private::InstructionError::ComputationalBudgetExceeded
            {
                hit("syscall over budget");
            }
        }
        inner = e.downcast_ref::<EbpfError>();
        err = inner;
    }
    if let Some(
        EbpfError::AccessViolation(_, a, n, _) | EbpfError::StackAccessViolation(_, a, n, _),
    ) = err
    {
        if straddles(*a, *n) {
            hit("straddling access");
        }
    }
    let mut remaining_calls = 0;
    for (k, e) in r.run.trace.iter().enumerate() {
        let Some(i) = prog.text.get(8 * e[11] as usize..8 * e[11] as usize + 8) else {
            continue;
        };
        let imm = u32::from_le_bytes(i[4..8].try_into().unwrap());
        match i[0] {
            0x04 | 0x0c | 0x14 | 0x1c | 0x24 | 0x2c => hit("v3 ALU32 add/sub/mul"),
            0x34 | 0x94 | 0x37 | 0x97 => hit("v3 div/mod imm"),
            o if o & 7 == 6 => hit("v3 JMP32"),
            0x8d => hit("v3 callx"),
            0x85 if i[1] >> 4 == 0
                && imm == generate::SYS_REMAINING
                && k + 1 < r.run.trace.len() =>
            {
                remaining_calls += 1
            }
            _ => {}
        }
    }
    if remaining_calls >= 1 {
        hit("sol_remaining_compute_units");
    }
    if remaining_calls >= 2 {
        hit("sol_remaining_compute_units twice");
    }
    f
}

/// Run `case` in both and compare.
pub fn check(model: &mut Model, prog: &Prog, case: &Case) -> Result<Checked, String> {
    let r = reference(prog, case);
    let check = check_ranges(prog, case, &r.run);
    let m = model.run(prog, case, &check, false)?;
    let diffs = compare(prog, case, &r, &m);
    let mismatch = if diffs.is_empty() {
        None
    } else {
        let traced = model.run(prog, case, &check, true)?;
        Some(format!(
            "{}\n{}",
            diffs.join("\n"),
            first_divergence(&traced, &r.run.trace)
        ))
    };
    let opcodes = r
        .run
        .trace
        .iter()
        .filter_map(|e| prog.text.get(8 * e[11] as usize).copied())
        .collect();
    let focus = focus(prog, case, &r);
    let pairs = if mismatch.is_none() && r.problems.is_empty() {
        coverage::classify(prog, case, &r)
    } else {
        BTreeSet::new()
    };
    Ok(Checked {
        mismatch,
        problems: r.problems,
        status: r.status,
        opcodes,
        focus,
        pairs,
    })
}

/// The program of a generated case under both loaders.
pub fn case_prog(case: &Case, loaders: &Loaders) -> Result<Prog, String> {
    let bytes = elf::build(&case.text, &case.rodata, case.entry);
    Prog::from_elf(case.name.clone(), &bytes, loaders)
}

/// The budget for random cases that run to completion (keeps endless loops
/// short for the model).
pub const GEN_MAX_CU: u64 = 20_000;

/// Generated case `index`.
pub fn generate(seed: u64, index: u64, loaders: &Loaders) -> Result<(Case, &'static str), String> {
    let g = generate::program(seed, index, loaders);
    let mut case = Case {
        name: format!("s{seed}-i{index}"),
        note: g.kind.to_string(),
        text: g.text,
        rodata: g.layout.rodata,
        entry: g.entry,
        cu: GEN_MAX_CU,
        regs: g.regs,
        regions: g.layout.regions,
        full_mem: true,
        env: g.env,
    };
    let probe = if generate::probes(seed, index) {
        let prog = case_prog(&case, loaders)?;
        let run = vm::run_env(
            &prog.exact,
            &case.regions,
            &case.regs,
            GEN_MAX_CU,
            Mode::Interpreted,
            &case.env,
        );
        let consumed = GEN_MAX_CU - run.remaining_raw;
        // An endless loop: keep the budget small.
        (consumed < GEN_MAX_CU).then_some(consumed)
    } else {
        None
    };
    case.cu = generate::budget(seed, index, probe).min(GEN_MAX_CU);
    Ok((case, g.kind))
}

#[derive(Default)]
pub struct Stats {
    pub cases: u64,
    pub by_kind: BTreeMap<String, u64>,
    pub by_status: BTreeMap<String, u64>,
    pub opcodes: BTreeSet<u8>,
    pub focus: BTreeMap<&'static str, u64>,
    /// Cases that exercised each coverage pair (agreeing cases only).
    pub coverage: BTreeMap<Pair, u64>,
    /// The pairs covered by cases other than the sweep's.
    pub coverage_unswept: BTreeSet<Pair>,
    pub mismatches: Vec<(Case, String)>,
    pub problems: Vec<(String, String)>,
    pub errors: Vec<String>,
}

impl Stats {
    /// Count one case's outcome under generator `kind`.
    pub fn add(&mut self, case: &Case, kind: &str, c: Result<Checked, String>) {
        self.cases += 1;
        *self.by_kind.entry(kind.to_string()).or_default() += 1;
        match c {
            Ok(c) => {
                *self.by_status.entry(c.status).or_default() += 1;
                self.opcodes.extend(c.opcodes);
                for (k, v) in c.focus {
                    *self.focus.entry(k).or_default() += v;
                }
                for p in c.pairs {
                    *self.coverage.entry(p).or_default() += 1;
                    if kind != SWEEP {
                        self.coverage_unswept.insert(p);
                    }
                }
                if let Some(m) = c.mismatch {
                    self.mismatches.push((case.clone(), m));
                }
                for p in c.problems {
                    self.problems.push((case.name.clone(), p));
                }
            }
            Err(e) => self.errors.push(format!("{}: {e}", case.name)),
        }
    }

    pub fn report(&self, title: &str) -> bool {
        println!("{title}: {} cases", self.cases);
        println!("  by generator: {:?}", self.by_kind);
        println!("  by outcome:   {:?}", self.by_status);
        println!("  distinct opcodes executed: {}", self.opcodes.len());
        println!("  review focus (cases): {:?}", self.focus);
        let total = coverage::targets().len();
        let covered = total - coverage::missing(&self.coverage).len();
        let unswept: BTreeMap<Pair, u64> = self.coverage_unswept.iter().map(|p| (*p, 1)).collect();
        println!(
            "  coverage: {covered}/{total} (opcode, class) pairs; without the sweep: {}/{total}",
            total - coverage::missing(&unswept).len()
        );
        for e in &self.errors {
            println!("  ERROR {e}");
        }
        for (n, p) in &self.problems {
            println!("  REFERENCE PROBLEM {n}: {p}");
        }
        for (c, m) in self.mismatches.iter().take(10) {
            println!(
                "  MISMATCH {} ({}):\n    {}",
                c.name,
                c.note,
                m.replace('\n', "\n    ")
            );
        }
        println!(
            "  mismatches: {}, reference problems: {}, errors: {}",
            self.mismatches.len(),
            self.problems.len(),
            self.errors.len()
        );
        self.mismatches.is_empty() && self.problems.is_empty() && self.errors.is_empty()
    }

    /// Save the mismatching cases for promotion to regressions.
    pub fn save_failures(&self, dir: &Path) {
        if self.mismatches.is_empty() {
            return;
        }
        std::fs::create_dir_all(dir).unwrap();
        for (c, _) in &self.mismatches {
            let p = dir.join(format!("{}.json", c.name));
            std::fs::write(&p, serde_json::to_string_pretty(c).unwrap()).unwrap();
            println!("  saved {}", p.display());
        }
    }
}

fn merge(into: &Mutex<Stats>, s: Stats) {
    let mut t = into.lock().unwrap();
    t.cases += s.cases;
    for (k, v) in s.by_kind {
        *t.by_kind.entry(k).or_default() += v;
    }
    for (k, v) in s.by_status {
        *t.by_status.entry(k).or_default() += v;
    }
    t.opcodes.extend(s.opcodes);
    for (k, v) in s.focus {
        *t.focus.entry(k).or_default() += v;
    }
    for (k, v) in s.coverage {
        *t.coverage.entry(k).or_default() += v;
    }
    t.coverage_unswept.extend(s.coverage_unswept);
    t.mismatches.extend(s.mismatches);
    t.problems.extend(s.problems);
    t.errors.extend(s.errors);
}

/// The generator kind of the coverage sweep's cases.
pub const SWEEP: &str = "sweep";

/// The coverage sweep (`coverage::sweep`, one case per target pair) and then
/// `cases` generated cases from `seed`, on `jobs` threads.
pub fn random(sbpf_run: &Path, cases: u64, seed: u64, jobs: usize) -> Stats {
    let sweep = coverage::sweep_len();
    let next = Arc::new(AtomicU64::new(0));
    let total = Arc::new(Mutex::new(Stats::default()));
    std::thread::scope(|sc| {
        for _ in 0..jobs {
            let next = next.clone();
            let total = total.clone();
            sc.spawn(move || {
                let loaders = vm::loaders();
                let targets = coverage::targets();
                let mut model = Model::spawn(sbpf_run).expect("sbpf-run");
                let mut s = Stats::default();
                loop {
                    let k = next.fetch_add(1, Ordering::Relaxed);
                    if k >= sweep + cases {
                        break;
                    }
                    let i = k.wrapping_sub(sweep);
                    let g = if k < sweep {
                        coverage::sweep(seed, k, &loaders).map(|c| (c, SWEEP))
                    } else {
                        generate(seed, i, &loaders)
                    };
                    match g {
                        Ok((case, kind)) => {
                            let c = case_prog(&case, &loaders)
                                .and_then(|p| check(&mut model, &p, &case));
                            if c.is_err() {
                                // The model process may have died; restart it.
                                model = Model::spawn(sbpf_run).expect("sbpf-run");
                            }
                            // A sweep case must exercise its own pair (when it
                            // agreed: a mismatch is reported as such).
                            if let (true, Ok(ch)) = (k < sweep, &c) {
                                let (row, class) = targets[k as usize];
                                if ch.mismatch.is_none()
                                    && ch.problems.is_empty()
                                    && !ch.pairs.contains(&(row, class))
                                {
                                    s.errors.push(format!(
                                        "{}: the sweep case for {row} {class} did not exercise it",
                                        case.name
                                    ));
                                }
                            }
                            s.add(&case, kind, c);
                        }
                        Err(e) if k < sweep => {
                            s.errors.push(format!("s{seed}-sweep{k}: generator: {e}"))
                        }
                        Err(e) => s.errors.push(format!("s{seed}-i{i}: generator: {e}")),
                    }
                }
                merge(&total, s);
            });
        }
    });
    Arc::try_unwrap(total).ok().unwrap().into_inner().unwrap()
}

/// Every `*.json` case in `dir`.
pub fn regressions(sbpf_run: &Path, dir: &Path) -> Stats {
    let loaders = vm::loaders();
    let mut model = Model::spawn(sbpf_run).expect("sbpf-run");
    let mut s = Stats::default();
    // `*.json` in `dir` and its subdirectories.
    fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
        for e in std::fs::read_dir(dir).into_iter().flatten().flatten() {
            let p = e.path();
            if p.is_dir() {
                walk(&p, out);
            } else if p.extension().is_some_and(|e| e == "json") {
                out.push(p);
            }
        }
    }
    let mut paths = Vec::new();
    walk(dir, &mut paths);
    paths.sort();
    for p in paths {
        let case: Case = match std::fs::read_to_string(&p)
            .map_err(|e| e.to_string())
            .and_then(|t| serde_json::from_str(&t).map_err(|e| e.to_string()))
        {
            Ok(c) => c,
            Err(e) => {
                s.errors.push(format!("{}: {e}", p.display()));
                continue;
            }
        };
        let c = case_prog(&case, &loaders).and_then(|p| check(&mut model, &p, &case));
        if let Ok(c) = &c {
            println!(
                "  {:<40} {:<16} {}",
                case.name,
                c.status,
                if c.mismatch.is_some() {
                    "MISMATCH"
                } else {
                    "ok"
                }
            );
        }
        s.add(&case, "regression", c);
    }
    s
}
