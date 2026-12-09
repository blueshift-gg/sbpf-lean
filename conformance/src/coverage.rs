//! The coverage target of `difftest`: every sBPF v3 opcode, each with the
//! edge classes where a model bug would hide, plus the six modelled syscalls
//! and the run-level outcomes (CU exhaustion, running off the end).
//!
//! A *pair* is `(row, class)`: a row is an opcode, a syscall or the run, and
//! a class is a named situation of that row (see `targets`). `classify`
//! reads a reference run's register trace and reports which pairs each step
//! exercised; `difftest` counts them only for cases where the model and the
//! VM (interpreter, traced interpreter, and the JIT where it exists) agreed.
//! Most classes are judged on the VM's outcome (the next pc, the result
//! register, the fault kind), not on a prediction, so a class counts only
//! when the reference really did that thing.
//!
//! `sweep` builds one directed case per target pair; `difftest` runs the
//! sweep before the random cases, so every generated run covers the whole target
//! by construction for every seed. The gate (`missing`) fails the run if a
//! pair is still uncovered: a sweep constructor that no longer produces its
//! class, or a class added to `targets` without one.
//!
//! The opcode set is `OPCODES`, which `check_opcode_set` compares with the
//! model's table (`mnemonic` in Sbpf/Isa.lean, which `isValidOpcode`
//! and `decode` use) and with the opcodes `solana-sbpf`'s v3
//! `RequisiteVerifier` accepts.
//!
//! To add a class: add its name to the row's list in `targets`, emit it in
//! `classify` (from the step's operands and the VM's outcome), and give
//! `sweep` a constructor for it (`alu_case`, `jump_case`, `mem_case`,
//! `call_case`, `sys_case` or `run_case`). `sbpf-difftest` then fails until
//! all three agree.

use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

use solana_sbpf::{
    ebpf::{MM_HEAP_START, MM_INPUT_START, MM_STACK_START},
    error::EbpfError,
    program::SBPFVersion,
    verifier::{RequisiteVerifier, Verifier, VerifierError},
};

use crate::{
    difftest::{Case, Prog, Reference},
    elf::TEXT_VADDR,
    generate::{
        self, ins, Asm, Item, Rng, Target, STACK_TOP_FRAME, SYS_MEMCMP, SYS_MEMCPY, SYS_MEMMOVE,
        SYS_MEMSET, SYS_REMAINING, SYS_RETURN_DATA,
    },
    vm::{Loaders, RegionSpec},
};

/// The sBPF v3 opcode set with the model's mnemonics (Sbpf/Isa.lean).
pub const OPCODES: &[(u8, &str)] = &[
    (0x18, "lddw"),
    (0x61, "ldxw"),
    (0x69, "ldxh"),
    (0x71, "ldxb"),
    (0x79, "ldxdw"),
    (0x62, "stw"),
    (0x6a, "sth"),
    (0x72, "stb"),
    (0x7a, "stdw"),
    (0x63, "stxw"),
    (0x6b, "stxh"),
    (0x73, "stxb"),
    (0x7b, "stxdw"),
    (0x04, "add32_imm"),
    (0x0c, "add32_reg"),
    (0x14, "sub32_imm"),
    (0x1c, "sub32_reg"),
    (0x24, "mul32_imm"),
    (0x2c, "mul32_reg"),
    (0x34, "div32_imm"),
    (0x3c, "div32_reg"),
    (0x44, "or32_imm"),
    (0x4c, "or32_reg"),
    (0x54, "and32_imm"),
    (0x5c, "and32_reg"),
    (0x64, "lsh32_imm"),
    (0x6c, "lsh32_reg"),
    (0x74, "rsh32_imm"),
    (0x7c, "rsh32_reg"),
    (0x84, "neg32"),
    (0x94, "mod32_imm"),
    (0x9c, "mod32_reg"),
    (0xa4, "xor32_imm"),
    (0xac, "xor32_reg"),
    (0xb4, "mov32_imm"),
    (0xbc, "mov32_reg"),
    (0xc4, "arsh32_imm"),
    (0xcc, "arsh32_reg"),
    (0xd4, "le"),
    (0xdc, "be"),
    (0x07, "add64_imm"),
    (0x0f, "add64_reg"),
    (0x17, "sub64_imm"),
    (0x1f, "sub64_reg"),
    (0x27, "mul64_imm"),
    (0x2f, "mul64_reg"),
    (0x37, "div64_imm"),
    (0x3f, "div64_reg"),
    (0x47, "or64_imm"),
    (0x4f, "or64_reg"),
    (0x57, "and64_imm"),
    (0x5f, "and64_reg"),
    (0x67, "lsh64_imm"),
    (0x6f, "lsh64_reg"),
    (0x77, "rsh64_imm"),
    (0x7f, "rsh64_reg"),
    (0x87, "neg64"),
    (0x97, "mod64_imm"),
    (0x9f, "mod64_reg"),
    (0xa7, "xor64_imm"),
    (0xaf, "xor64_reg"),
    (0xb7, "mov64_imm"),
    (0xbf, "mov64_reg"),
    (0xc7, "arsh64_imm"),
    (0xcf, "arsh64_reg"),
    (0x16, "jeq32_imm"),
    (0x1e, "jeq32_reg"),
    (0x26, "jgt32_imm"),
    (0x2e, "jgt32_reg"),
    (0x36, "jge32_imm"),
    (0x3e, "jge32_reg"),
    (0x46, "jset32_imm"),
    (0x4e, "jset32_reg"),
    (0x56, "jne32_imm"),
    (0x5e, "jne32_reg"),
    (0x66, "jsgt32_imm"),
    (0x6e, "jsgt32_reg"),
    (0x76, "jsge32_imm"),
    (0x7e, "jsge32_reg"),
    (0xa6, "jlt32_imm"),
    (0xae, "jlt32_reg"),
    (0xb6, "jle32_imm"),
    (0xbe, "jle32_reg"),
    (0xc6, "jslt32_imm"),
    (0xce, "jslt32_reg"),
    (0xd6, "jsle32_imm"),
    (0xde, "jsle32_reg"),
    (0x05, "ja"),
    (0x15, "jeq_imm"),
    (0x1d, "jeq_reg"),
    (0x25, "jgt_imm"),
    (0x2d, "jgt_reg"),
    (0x35, "jge_imm"),
    (0x3d, "jge_reg"),
    (0x45, "jset_imm"),
    (0x4d, "jset_reg"),
    (0x55, "jne_imm"),
    (0x5d, "jne_reg"),
    (0x65, "jsgt_imm"),
    (0x6d, "jsgt_reg"),
    (0x75, "jsge_imm"),
    (0x7d, "jsge_reg"),
    (0xa5, "jlt_imm"),
    (0xad, "jlt_reg"),
    (0xb5, "jle_imm"),
    (0xbd, "jle_reg"),
    (0xc5, "jslt_imm"),
    (0xcd, "jslt_reg"),
    (0xd5, "jsle_imm"),
    (0xdd, "jsle_reg"),
    (0x85, "call"),
    (0x8d, "callx"),
    (0x95, "exit"),
];

/// The modelled syscalls (Sbpf/Syscalls.lean), by hash.
pub const SYSCALLS: &[(u32, &str)] = &[
    (SYS_MEMCPY, "sol_memcpy_"),
    (SYS_MEMMOVE, "sol_memmove_"),
    (SYS_MEMSET, "sol_memset_"),
    (SYS_MEMCMP, "sol_memcmp_"),
    (SYS_REMAINING, "sol_remaining_compute_units"),
    (SYS_RETURN_DATA, "sol_set_return_data"),
];

/// What a class belongs to.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Hash)]
pub enum Row {
    Op(u8),
    /// A modelled syscall, by hash.
    Sys(u32),
    /// The run as a whole.
    Run,
}

impl std::fmt::Display for Row {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match *self {
            Row::Op(o) => write!(f, "{o:#04x} {}", mnemonic(o).unwrap_or("?")),
            Row::Sys(h) => write!(f, "{}", syscall_name(h).unwrap_or("?")),
            Row::Run => write!(f, "run"),
        }
    }
}

pub type Pair = (Row, &'static str);

pub fn mnemonic(opc: u8) -> Option<&'static str> {
    OPCODES.iter().find(|o| o.0 == opc).map(|o| o.1)
}

fn syscall_name(h: u32) -> Option<&'static str> {
    SYSCALLS.iter().find(|s| s.0 == h).map(|s| s.1)
}

fn is_imm_form(opc: u8) -> bool {
    opc & 0x08 == 0
}

fn is_alu(opc: u8) -> bool {
    matches!(opc & 7, 4 | 7)
}

/// A conditional or unconditional jump (not `call`, `callx`, `exit`).
fn is_jump(opc: u8) -> bool {
    opc & 7 == 6 || (opc & 7 == 5 && !matches!(opc, 0x85 | 0x8d | 0x95))
}

/// Ordering comparisons, which have a signed / unsigned counterpart.
fn signed_counterpart(op: u8) -> Option<u8> {
    match op {
        0x2 => Some(0x6),
        0x3 => Some(0x7),
        0xa => Some(0xc),
        0xb => Some(0xd),
        0x6 => Some(0x2),
        0x7 => Some(0x3),
        0xc => Some(0xa),
        0xd => Some(0xb),
        _ => None,
    }
}

fn mem_width(opc: u8) -> u64 {
    match opc & 0x18 {
        0x00 => 4,
        0x08 => 2,
        0x10 => 1,
        _ => 8,
    }
}

/// The classes of each opcode.
fn op_classes(opc: u8) -> Vec<&'static str> {
    let mut c = vec!["any"];
    let op = opc >> 4;
    let is32 = opc & 7 == 4;
    match opc & 7 {
        0 => c.extend(["lo-bit31-hi-zero", "hi-nonzero"]),
        1..=3 => {
            c.extend([
                "in-bounds",
                "off-negative",
                "last-bytes",
                "stack-above-fp",
                "unmapped",
            ]);
            if mem_width(opc) > 1 {
                c.extend(["unaligned", "straddle-end", "straddle-into-next"]);
            }
            if opc & 7 != 1 {
                c.push("read-only");
            }
        }
        4 | 7 => {
            if op == 0xd {
                c.extend(["w16-high-set", "w32-high-set", "w64"]);
                return c;
            }
            if is_imm_form(opc) && matches!(op, 0x0..=0x5 | 0x9 | 0xa | 0xb) {
                c.extend(["imm-neg", "imm-pos"]);
            }
            match op {
                0x0..=0x2 if !is32 => c.extend(["wrap", "no-wrap"]),
                0x3 | 0x9 if !is_imm_form(opc) => c.extend(["by-zero", "low-half-zero", "nonzero"]),
                0x6 | 0x7 | 0xc => {
                    if is_imm_form(opc) {
                        c.extend(["by-0", "by-max", "by-mid"]);
                    } else {
                        c.extend(["in-range", "masked"]);
                    }
                    if op == 0xc {
                        c.push("neg-dst");
                    }
                }
                0x8 => c.extend(["zero", "min"]),
                _ => {}
            }
            if is32 {
                c.extend(["result-bit31", "result-no-bit31"]);
                if op != 0xb {
                    c.push("dst-high-set");
                } else if !is_imm_form(opc) {
                    c.push("src-high-set");
                }
            }
        }
        _ => match opc {
            0x85 => c.extend([
                "internal",
                "target-before-start",
                "target-past-end",
                "target-lddw-hi",
                "depth-limit",
                "src-not-0-or-1",
                "unknown-syscall",
            ]),
            0x8d => c.extend([
                "valid",
                "unaligned",
                "below-text",
                "past-end",
                "target-lddw-hi",
                "depth-limit",
            ]),
            0x95 => c.extend(["outermost", "inner", "inner-restores-r6-r9"]),
            0x05 => c.extend(["forward", "backward", "to-first-slot", "to-last-slot"]),
            _ => {
                c.extend([
                    "taken",
                    "not-taken",
                    "to-first-slot",
                    "to-last-slot",
                    "width-sensitive",
                ]);
                if signed_counterpart(op).is_some() {
                    c.push("sign-sensitive");
                }
                if is_imm_form(opc) {
                    c.push("imm-neg");
                }
            }
        },
    }
    c
}

fn sys_classes(h: u32) -> Vec<&'static str> {
    let mut c: Vec<&'static str> = match h {
        SYS_MEMCPY => vec![
            "ok",
            "len-0",
            "overlap",
            "dst-oob",
            "src-oob",
            "dst-read-only",
        ],
        SYS_MEMMOVE => vec![
            "ok",
            "overlapping",
            "len-0",
            "dst-oob",
            "src-oob",
            "dst-read-only",
        ],
        SYS_MEMSET => vec!["ok", "len-0", "oob", "read-only"],
        SYS_MEMCMP => vec![
            "equal",
            "less",
            "greater",
            "len-0",
            "oob",
            "result-misaligned",
            "result-read-only",
        ],
        SYS_REMAINING => vec!["ok"],
        _ => vec!["ok", "len-0", "len-max", "too-long", "oob"],
    };
    c.extend(["exact-budget", "over-budget"]);
    c
}

const RUN_CLASSES: &[&str] = &["cu-exhausted", "exit-at-zero-cu", "execution-overrun"];

/// The coverage target, in report order.
pub fn targets() -> Vec<Pair> {
    let mut t = Vec::new();
    for &(o, _) in OPCODES {
        t.extend(op_classes(o).into_iter().map(|c| (Row::Op(o), c)));
    }
    for &(h, _) in SYSCALLS {
        t.extend(sys_classes(h).into_iter().map(|c| (Row::Sys(h), c)));
    }
    t.extend(RUN_CLASSES.iter().map(|&c| (Row::Run, c)));
    t
}

/// The target pairs not in `covered`.
pub fn missing(covered: &BTreeMap<Pair, u64>) -> Vec<Pair> {
    targets()
        .into_iter()
        .filter(|p| !covered.contains_key(p))
        .collect()
}

/// A coverage summary: `covered/total`, and the missing pairs by row.
pub fn report(title: &str, covered: &BTreeMap<Pair, u64>) -> String {
    let t = targets();
    let miss = missing(covered);
    let mut s = format!(
        "{title}: {}/{} (opcode, class) pairs covered",
        t.len() - miss.len(),
        t.len()
    );
    let mut by_row: BTreeMap<Row, Vec<&str>> = BTreeMap::new();
    for (r, c) in &miss {
        by_row.entry(*r).or_default().push(c);
    }
    for (r, cs) in by_row {
        s.push_str(&format!("\n    missing {r}: {}", cs.join(", ")));
    }
    s
}

/* ------------------------------------------------------------------------ */
/* The reference semantics the classes and the sweep are phrased in.        */
/* ------------------------------------------------------------------------ */

/// `opc`'s result on `d` and operand `x` (`imm` sign-extended for the
/// immediate forms); `None` on division by zero. For the sweep's choice of
/// operands only: what the run did is judged on the VM's trace.
fn alu_ref(opc: u8, imm: i32, d: u64, x: u64) -> Option<u64> {
    let op = opc >> 4;
    if opc & 7 == 7 {
        let sh = (x & 63) as u32;
        Some(match op {
            0x0 => d.wrapping_add(x),
            0x1 => d.wrapping_sub(x),
            0x2 => d.wrapping_mul(x),
            0x3 => d.checked_div(x)?,
            0x4 => d | x,
            0x5 => d & x,
            0x6 => d << sh,
            0x7 => d >> sh,
            0x8 => d.wrapping_neg(),
            0x9 => d.checked_rem(x)?,
            0xa => d ^ x,
            0xb => x,
            _ => ((d as i64) >> sh) as u64,
        })
    } else {
        let (a, b) = (d as u32, x as u32);
        let sh = b & 31;
        let sx = |v: u32| v as i32 as i64 as u64;
        Some(match op {
            0x0 => sx(a.wrapping_add(b)),
            0x1 => sx(a.wrapping_sub(b)),
            0x2 => sx(a.wrapping_mul(b)),
            0x3 => a.checked_div(b)? as u64,
            0x4 => (a | b) as u64,
            0x5 => (a & b) as u64,
            0x6 => (a << sh) as u64,
            0x7 => (a >> sh) as u64,
            0x8 => a.wrapping_neg() as u64,
            0x9 => a.checked_rem(b)? as u64,
            0xa => (a ^ b) as u64,
            0xb => b as u64,
            0xc => ((a as i32) >> sh) as u32 as u64,
            _ => {
                let be = opc & 0x08 != 0;
                match (be, imm) {
                    (false, 16) => d & 0xffff,
                    (false, 32) => d & 0xffff_ffff,
                    (false, _) => d,
                    (true, 16) => (d as u16).swap_bytes() as u64,
                    (true, 32) => (d as u32).swap_bytes() as u64,
                    (true, _) => d.swap_bytes(),
                }
            }
        })
    }
}

/// Jump condition `op` on `d` and `x` at 32 or 64 bits.
fn cond(op: u8, d: u64, x: u64, w32: bool) -> bool {
    let (d, x) = if w32 {
        (d as u32 as u64, x as u32 as u64)
    } else {
        (d, x)
    };
    let (sd, sx) = if w32 {
        (d as u32 as i32 as i64, x as u32 as i32 as i64)
    } else {
        (d as i64, x as i64)
    };
    match op {
        0x0 => true,
        0x1 => d == x,
        0x2 => d > x,
        0x3 => d >= x,
        0x4 => d & x != 0,
        0x5 => d != x,
        0x6 => sd > sx,
        0x7 => sd >= sx,
        0xa => d < x,
        0xb => d <= x,
        0xc => sd < sx,
        0xd => sd <= sx,
        _ => false,
    }
}

/// The second operand: `reg[src]`, or `imm` sign-extended.
fn operand(opc: u8, imm: i32, src_val: u64) -> u64 {
    if is_imm_form(opc) {
        imm as i64 as u64
    } else {
        src_val
    }
}

/// ALU classes of one execution: `res` is the result (`None`: it faulted).
fn alu_classes(opc: u8, imm: i32, d: u64, x: u64, res: Option<u64>) -> Vec<&'static str> {
    let mut c = vec!["any"];
    let op = opc >> 4;
    let is32 = opc & 7 == 4;
    let w: u64 = if is32 { 32 } else { 64 };
    if op == 0xd {
        match imm {
            16 if d >> 16 != 0 => c.push("w16-high-set"),
            32 if d >> 32 != 0 => c.push("w32-high-set"),
            64 => c.push("w64"),
            _ => {}
        }
        return c;
    }
    if is_imm_form(opc) {
        c.push(if imm < 0 { "imm-neg" } else { "imm-pos" });
    }
    let dw = if is32 { d & 0xffff_ffff } else { d };
    match op {
        0x0 if d.checked_add(x).is_none() => c.push("wrap"),
        0x1 if d < x => c.push("wrap"),
        0x2 if d.checked_mul(x).is_none() => c.push("wrap"),
        0x0..=0x2 => c.push("no-wrap"),
        0x3 | 0x9 => {
            if x == 0 {
                c.push("by-zero");
            } else if x as u32 == 0 {
                c.push("low-half-zero");
            } else {
                c.push("nonzero");
            }
        }
        0x6 | 0x7 | 0xc => {
            if is_imm_form(opc) {
                c.push(match imm as u64 {
                    0 => "by-0",
                    v if v == w - 1 => "by-max",
                    _ => "by-mid",
                });
            } else {
                c.push(if x < w { "in-range" } else { "masked" });
            }
            if op == 0xc && dw >> (w - 1) == 1 && !x.is_multiple_of(w) {
                c.push("neg-dst");
            }
        }
        0x8 if dw == 0 => c.push("zero"),
        0x8 if dw == 1 << (w - 1) => c.push("min"),
        _ => {}
    }
    if let (true, Some(r)) = (is32, res) {
        c.push(if r & 0x8000_0000 != 0 {
            "result-bit31"
        } else {
            "result-no-bit31"
        });
        if d >> 32 != 0 {
            c.push("dst-high-set");
        }
        if x >> 32 != 0 {
            c.push("src-high-set");
        }
    }
    c
}

/// Operand classes of a conditional jump (taken / not taken come from the
/// trace).
fn jump_operand_classes(opc: u8, imm: i32, d: u64, x: u64) -> Vec<&'static str> {
    let mut c = Vec::new();
    let op = opc >> 4;
    let w32 = opc & 7 == 6;
    if op == 0 {
        return c;
    }
    if cond(op, d, x, true) != cond(op, d, x, false) {
        c.push("width-sensitive");
    }
    if let Some(o) = signed_counterpart(op) {
        if cond(op, d, x, w32) != cond(o, d, x, w32) {
            c.push("sign-sensitive");
        }
    }
    if is_imm_form(opc) && imm < 0 {
        c.push("imm-neg");
    }
    c
}

/* ------------------------------------------------------------------------ */
/* Classification of a reference run.                                       */
/* ------------------------------------------------------------------------ */

/// `(start, len, writable)` of every region of a case, rodata first.
fn spans(prog: &Prog, case: &Case) -> Vec<(u64, u64, bool)> {
    std::iter::once((0, prog.rodata.len() as u64, false))
        .chain(case.regions.iter().map(|r| (r.vaddr, r.len, r.writable)))
        .collect()
}

/// The region `find_region` picks for `addr` (greatest start `<= addr`).
fn region_of(spans: &[(u64, u64, bool)], addr: u64) -> Option<(u64, u64, bool)> {
    spans
        .iter()
        .filter(|s| s.0 <= addr && s.1 > 0)
        .max_by_key(|s| s.0)
        .copied()
}

/// Does `[addr, addr + n)` lie in one region?
fn fits(spans: &[(u64, u64, bool)], addr: u64, n: u64) -> Option<(u64, u64, bool)> {
    region_of(spans, addr).filter(|r| (addr - r.0).checked_add(n).is_some_and(|e| e <= r.1))
}

/// Syscall classes of one call. `cu` is the meter after the `call`'s own CU,
/// `faulted` whether the call failed, `cmp` the `sol_memcmp_` result when
/// it was read back.
fn sys_step_classes(
    h: u32,
    regs: &[u64],
    sp: &[(u64, u64, bool)],
    cu: u64,
    faulted: bool,
    cmp: Option<i32>,
) -> Vec<&'static str> {
    let mut c = Vec::new();
    let cost = sys_cost(h, regs);
    if cu < cost {
        if faulted {
            c.push("over-budget");
        }
        return c;
    }
    if cu == cost && !faulted {
        c.push("exact-budget");
    }
    let (r1, r2, r3, r4) = (regs[1], regs[2], regs[3], regs[4]);
    let writable = |a: u64, n: u64| fits(sp, a, n).is_some_and(|r| r.2);
    match h {
        SYS_MEMCPY | SYS_MEMMOVE => {
            let n = r3;
            let overlap = if r1 < r2 { r2 - r1 < n } else { r1 - r2 < n };
            let k = if n == 0 {
                (!faulted).then_some("len-0")
            } else if h == SYS_MEMCPY && overlap {
                faulted.then_some("overlap")
            } else if fits(sp, r1, n).is_none() {
                faulted.then_some("dst-oob")
            } else if !writable(r1, n) {
                faulted.then_some("dst-read-only")
            } else if fits(sp, r2, n).is_none() {
                faulted.then_some("src-oob")
            } else if faulted {
                None
            } else if overlap {
                Some("overlapping")
            } else {
                Some("ok")
            };
            c.extend(k);
        }
        SYS_MEMSET => {
            let n = r3;
            c.extend(if n == 0 {
                (!faulted).then_some("len-0")
            } else if fits(sp, r1, n).is_none() {
                faulted.then_some("oob")
            } else if !writable(r1, n) {
                faulted.then_some("read-only")
            } else {
                (!faulted).then_some("ok")
            });
        }
        SYS_MEMCMP => {
            let n = r3;
            let k = if n > 0 && (fits(sp, r1, n).is_none() || fits(sp, r2, n).is_none()) {
                faulted.then_some("oob")
            } else if let Some(r) = fits(sp, r4, 4) {
                if !r.2 {
                    faulted.then_some("result-read-only")
                } else if (r4 - r.0) % 4 != 0 {
                    faulted.then_some("result-misaligned")
                } else if faulted {
                    None
                } else if n == 0 {
                    Some("len-0")
                } else {
                    match cmp {
                        Some(0) => Some("equal"),
                        Some(v) if v < 0 => Some("less"),
                        Some(_) => Some("greater"),
                        None => None,
                    }
                }
            } else {
                None
            };
            c.extend(k);
        }
        SYS_REMAINING => {
            if !faulted {
                c.push("ok");
            }
        }
        _ => {
            let n = r2;
            c.extend(if n > 1024 {
                faulted.then_some("too-long")
            } else if n == 0 {
                (!faulted).then_some("len-0")
            } else if fits(sp, r1, n).is_none() {
                faulted.then_some("oob")
            } else if faulted {
                None
            } else if n == 1024 {
                Some("len-max")
            } else {
                Some("ok")
            });
        }
    }
    c
}

/// The CU cost of a modelled syscall (Sbpf/Syscalls.lean, `Syscall.cost`).
fn sys_cost(h: u32, regs: &[u64]) -> u64 {
    match h {
        SYS_REMAINING => 100,
        SYS_RETURN_DATA => regs[2] / 250 + 100,
        _ => (regs[3] / 250).max(10),
    }
}

/// The pairs a reference run exercised (whether or not they are in the
/// target; `difftest` keeps those of agreeing cases).
pub fn classify(prog: &Prog, case: &Case, r: &Reference) -> BTreeSet<Pair> {
    let mut out = BTreeSet::new();
    let mut add = |row: Row, cs: &[&'static str]| {
        for c in cs {
            out.insert((row, *c));
        }
    };
    let err = r.run.result.as_ref().err();
    match err {
        Some(EbpfError::ExceededMaxInstructions) if !r.run.trace.is_empty() => {
            add(Row::Run, &["cu-exhausted"])
        }
        Some(EbpfError::ExecutionOverrun) => add(Row::Run, &["execution-overrun"]),
        None if r.run.remaining == 0 => add(Row::Run, &["exit-at-zero-cu"]),
        _ => {}
    }
    // The last traced step faulted (the meter and the end-of-text checks
    // run before the trace records a step).
    let last_fault = match err {
        Some(EbpfError::ExceededMaxInstructions | EbpfError::ExecutionOverrun) | None => None,
        Some(e) => Some(e),
    };
    let sp = spans(prog, case);
    let text = &prog.text;
    let slots = (text.len() / 8) as u64;
    let opc_at = |t: u64| text.get(8 * t as usize).copied();
    let trace = &r.run.trace;
    let mut frames: Vec<[u64; 4]> = Vec::new();
    let mut cu = case.cu;
    for (k, e) in trace.iter().enumerate() {
        let pc = e[11];
        let Some(b) = text.get(8 * pc as usize..8 * pc as usize + 8) else {
            continue;
        };
        let (opc, dst, src) = (b[0], (b[1] & 0xf) as usize, (b[1] >> 4) as usize);
        let off = i16::from_le_bytes([b[2], b[3]]);
        let imm = i32::from_le_bytes(b[4..8].try_into().unwrap());
        let next = trace.get(k + 1);
        let fault = if k + 1 == trace.len() {
            last_fault
        } else {
            None
        };
        let reg = |i: usize| e.get(i).copied().unwrap_or(0);
        cu = cu.saturating_sub(1);
        if mnemonic(opc).is_none() {
            continue;
        }
        let row = Row::Op(opc);
        // Did the step complete (the run went on, exited, or the next step
        // failed its meter or end-of-text check, which come before tracing)?
        let done = next.is_some()
            || (k + 1 == trace.len()
                && match err {
                    None => opc == 0x95,
                    Some(e) => matches!(
                        e,
                        EbpfError::ExceededMaxInstructions | EbpfError::ExecutionOverrun
                    ),
                });
        if done || fault.is_some() {
            add(row, &["any"]);
        }
        match opc & 7 {
            0 => {
                let lo = imm as u32;
                let hi = text
                    .get(8 * pc as usize + 12..8 * pc as usize + 16)
                    .map_or(0, |h| u32::from_le_bytes(h.try_into().unwrap()));
                if done {
                    if hi != 0 {
                        add(row, &["hi-nonzero"]);
                    } else if lo >> 31 == 1 {
                        add(row, &["lo-bit31-hi-zero"]);
                    }
                }
            }
            1..=3 => {
                let w = mem_width(opc);
                let base = if opc & 7 == 1 { reg(src) } else { reg(dst) };
                let addr = base.wrapping_add(off as i64 as u64);
                if done {
                    add(row, &["in-bounds"]);
                    if off < 0 {
                        add(row, &["off-negative"]);
                    }
                    if w > 1 && addr % w != 0 {
                        add(row, &["unaligned"]);
                    }
                    if let Some(g) = region_of(&sp, addr) {
                        if addr.wrapping_add(w) == g.0 + g.1 {
                            add(row, &["last-bytes"]);
                        }
                        if g.0 == MM_STACK_START && addr >= reg(10) {
                            add(row, &["stack-above-fp"]);
                        }
                    }
                } else if matches!(
                    fault,
                    Some(EbpfError::AccessViolation(..) | EbpfError::StackAccessViolation(..))
                ) {
                    match region_of(&sp, addr) {
                        Some(g) if addr - g.0 < g.1 => {
                            let end = g.0 + g.1;
                            if addr - g.0 + w > g.1 {
                                add(row, &["straddle-end"]);
                                if sp.iter().any(|s| s.0 == end && s.1 > 0) {
                                    add(row, &["straddle-into-next"]);
                                }
                            } else if opc & 7 != 1 && !g.2 {
                                add(row, &["read-only"]);
                            }
                        }
                        _ => add(row, &["unmapped"]),
                    }
                }
            }
            4 | 7 => {
                let d = reg(dst);
                let x = operand(opc, imm, reg(src));
                let res = match (next, fault) {
                    (Some(n), _) => Some(Some(n[dst])),
                    (None, Some(EbpfError::DivideByZero)) => Some(None),
                    _ => None,
                };
                if let Some(res) = res {
                    add(row, &alu_classes(opc, imm, d, x, res));
                }
            }
            _ => match opc {
                0x85 => {
                    if src == 0 {
                        if let Some(&(h, _)) = SYSCALLS.iter().find(|s| s.0 == imm as u32) {
                            let faulted = matches!(fault, Some(EbpfError::SyscallError(_)));
                            if done || faulted {
                                // `ldxw r0, [r4]` right after: the memcmp result.
                                let cmp = (opc_at(pc + 1) == Some(0x61)
                                    && text.get(8 * (pc + 1) as usize + 1) == Some(&0x40)
                                    && text
                                        .get(8 * (pc + 1) as usize + 2..8 * (pc + 1) as usize + 4)
                                        == Some(&[0, 0]))
                                .then(|| trace.get(k + 2).map(|n| n[0] as u32 as i32))
                                .flatten();
                                add(
                                    Row::Sys(h),
                                    &sys_step_classes(h, &e[..], &sp, cu, faulted, cmp),
                                );
                            }
                            let cost = sys_cost(h, &e[..]);
                            cu = cu.saturating_sub(cost);
                        } else if matches!(fault, Some(EbpfError::UnsupportedInstruction)) {
                            add(row, &["unknown-syscall"]);
                        }
                    } else if src == 1 {
                        let t = pc as i64 + 1 + imm as i64;
                        if t < 0 {
                            if fault.is_some() {
                                add(row, &["target-before-start"]);
                            }
                        } else if t as u64 >= slots {
                            if fault.is_some() {
                                add(row, &["target-past-end"]);
                            }
                        } else if matches!(fault, Some(EbpfError::CallDepthExceeded)) {
                            add(row, &["depth-limit"]);
                        } else if next.is_some_and(|n| n[11] == t as u64) {
                            add(row, &["internal"]);
                            if opc_at(t as u64) == Some(0) {
                                add(row, &["target-lddw-hi"]);
                            }
                            frames.push([e[6], e[7], e[8], e[9]]);
                        }
                    } else if fault.is_some() {
                        add(row, &["src-not-0-or-1"]);
                    }
                }
                0x8d => {
                    let a = reg(dst);
                    let rel = a.wrapping_sub(prog.vaddr);
                    let t = rel / 8;
                    if matches!(fault, Some(EbpfError::CallDepthExceeded)) {
                        add(row, &["depth-limit"]);
                    } else if t < slots {
                        if next.is_some_and(|n| n[11] == t) {
                            add(row, &[if rel % 8 == 0 { "valid" } else { "unaligned" }]);
                            if opc_at(t) == Some(0) {
                                add(row, &["target-lddw-hi"]);
                            }
                            frames.push([e[6], e[7], e[8], e[9]]);
                        }
                    } else if matches!(fault, Some(EbpfError::CallOutsideTextSegment)) {
                        add(
                            row,
                            &[if a < prog.vaddr {
                                "below-text"
                            } else {
                                "past-end"
                            }],
                        );
                    }
                }
                0x95 => match frames.pop() {
                    None if done => add(row, &["outermost"]),
                    Some(saved) if next.is_some() => {
                        add(row, &["inner"]);
                        if saved != [e[6], e[7], e[8], e[9]] {
                            add(row, &["inner-restores-r6-r9"]);
                        }
                    }
                    _ => {}
                },
                _ => {
                    let Some(n) = next else { continue };
                    let target = (pc as i64 + 1 + off as i64) as u64;
                    let taken = n[11] == target && off != 0;
                    let not_taken = n[11] == pc + 1 && off != 0;
                    let op = opc >> 4;
                    if op == 0 {
                        add(row, &[if off > 0 { "forward" } else { "backward" }]);
                    } else {
                        add(
                            row,
                            &jump_operand_classes(opc, imm, reg(dst), operand(opc, imm, reg(src))),
                        );
                        if taken {
                            add(row, &["taken"]);
                        }
                        if not_taken {
                            add(row, &["not-taken"]);
                        }
                    }
                    if taken && target == 0 {
                        add(row, &["to-first-slot"]);
                    }
                    if taken && target + 1 == slots {
                        add(row, &["to-last-slot"]);
                    }
                }
            },
        }
    }
    out
}

/* ------------------------------------------------------------------------ */
/* The opcode set.                                                          */
/* ------------------------------------------------------------------------ */

/// The `mnemonic` table of Sbpf/Isa.lean: `| 0xNN => some "name"`.
fn lean_opcodes(isa: &str) -> Result<BTreeMap<u8, String>, String> {
    let start = isa
        .find("def mnemonic")
        .ok_or("Sbpf/Isa.lean: no `def mnemonic`")?;
    let end = isa[start..]
        .find("| _ => none")
        .ok_or("Sbpf/Isa.lean: `mnemonic` has no `| _ => none`")?;
    let mut m = BTreeMap::new();
    for line in isa[start..start + end].lines() {
        let l = line.trim();
        let Some(rest) = l.strip_prefix("| 0x") else {
            continue;
        };
        let (hex, rest) = rest.split_at(2.min(rest.len()));
        let name = rest
            .strip_prefix(" => some \"")
            .and_then(|r| r.split('"').next())
            .ok_or_else(|| format!("Sbpf/Isa.lean: cannot parse `{l}`"))?;
        let o = u8::from_str_radix(hex, 16).map_err(|e| format!("`{l}`: {e}"))?;
        if m.insert(o, name.to_string()).is_some() {
            return Err(format!("Sbpf/Isa.lean: {o:#04x} twice"));
        }
    }
    Ok(m)
}

/// Does `solana-sbpf`'s v3 `RequisiteVerifier` know opcode `o`? `None` if
/// it rejected the probe program for another reason.
fn verifier_accepts(o: u8, loaders: &Loaders) -> Option<bool> {
    let slot = |opc: u8, imm: i32| {
        let mut b = [0u8; 8];
        b[0] = opc;
        b[4..].copy_from_slice(&imm.to_le_bytes());
        b
    };
    let imm = match o {
        // nonzero divisors, in-range shifts, a valid width
        0x34 | 0x94 | 0x37 | 0x97 | 0x64 | 0x74 | 0xc4 | 0x67 | 0x77 | 0xc7 => 1,
        0xd4 | 0xdc => 16,
        _ => 0,
    };
    let mut prog = slot(o, imm).to_vec();
    if o == 0x18 {
        prog.extend(slot(0, 0));
    }
    prog.extend(slot(0x95, 0));
    let config = loaders.exact.get_config();
    match RequisiteVerifier::verify(&prog, config, SBPFVersion::V3) {
        Ok(()) => Some(true),
        Err(VerifierError::UnknownOpCode(..)) => Some(false),
        Err(_) => None,
    }
}

/// Compare the three opcode sets: `OPCODES`, the model's `mnemonic` table,
/// and the v3 verifier's. Every disagreement is an error.
pub fn check_opcode_set(isa_path: &Path, loaders: &Loaders) -> Result<usize, String> {
    let path = isa_path;
    let isa = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let lean = lean_opcodes(&isa)?;
    let mut errs = Vec::new();
    for o in 0..=255u8 {
        let ours = mnemonic(o);
        let model = lean.get(&o).map(String::as_str);
        if ours != model {
            errs.push(format!(
                "{o:#04x}: difftest target {ours:?}, model (Isa.lean) {model:?}"
            ));
        }
        match verifier_accepts(o, loaders) {
            None => errs.push(format!(
                "{o:#04x}: the v3 verifier rejected the probe for another reason than the opcode"
            )),
            Some(v) if v != model.is_some() => errs.push(format!(
                "{o:#04x}: v3 verifier {}, model (Isa.lean) {model:?}",
                if v { "accepts" } else { "rejects" }
            )),
            _ => {}
        }
    }
    if errs.is_empty() {
        Ok(lean.len())
    } else {
        Err(errs.join("\n"))
    }
}

/* ------------------------------------------------------------------------ */
/* The sweep: one directed case per target pair.                            */
/* ------------------------------------------------------------------------ */

const INPUT_LEN: u64 = 64;
const RO_LEN: u64 = 32;
const HEAP_LEN: u64 = 64;
const STACK_LEN: u64 = 8192;
const RODATA_LEN: usize = 16;

/// The sweep's layout: rodata; a two-frame stack; a heap followed by a gap;
/// a writable input region directly followed by a read-only one.
fn sweep_layout(rng: &mut Rng) -> (Vec<u8>, Vec<RegionSpec>) {
    let rodata = rng.bytes(RODATA_LEN);
    let regions = vec![
        RegionSpec {
            vaddr: MM_STACK_START,
            len: STACK_LEN,
            writable: true,
            data: rng.bytes(4096 + 64),
        },
        RegionSpec {
            vaddr: MM_HEAP_START,
            len: HEAP_LEN,
            writable: true,
            data: rng.bytes(HEAP_LEN as usize),
        },
        RegionSpec {
            vaddr: MM_INPUT_START,
            len: INPUT_LEN,
            writable: true,
            data: rng.bytes(INPUT_LEN as usize),
        },
        RegionSpec {
            vaddr: MM_INPUT_START + INPUT_LEN,
            len: RO_LEN,
            writable: false,
            data: rng.bytes(RO_LEN as usize),
        },
    ];
    (rodata, regions)
}

const RO_START: u64 = MM_INPUT_START + INPUT_LEN;
const HEAP_END: u64 = MM_HEAP_START + HEAP_LEN;

/// A sweep case under construction.
struct Sweep {
    asm: Asm,
    /// The budget; `None` is plenty.
    cu: Option<u64>,
}

impl Sweep {
    fn new() -> Self {
        Sweep {
            asm: Asm::default(),
            cu: None,
        }
    }
    /// Instructions so far (each `lddw` is one step).
    fn steps(&self) -> u64 {
        self.asm.items.len() as u64
    }
}

/// Draw `(d, s, imm)` for ALU opcode `opc` until the class holds.
fn alu_case(rng: &mut Rng, s: &mut Sweep, opc: u8, class: &str) -> Result<(), String> {
    let op = opc >> 4;
    for _ in 0..100_000 {
        let d = generate::val64(rng);
        let mut x = generate::val64(rng);
        if !is_imm_form(opc) && matches!(op, 0x3 | 0x9) && rng.chance(1, 3) {
            let hi = rng.next() << 32;
            x = rng.pick(&[0u64, 1 << 32, 0xffff_ffff_0000_0000, hi]);
        }
        let imm = match opc {
            0x34 | 0x94 | 0x37 | 0x97 => match generate::imm32(rng) {
                0 => 1,
                v => v,
            },
            0x64 | 0x74 | 0xc4 => {
                let v = rng.below(32) as i32;
                rng.pick(&[0, 31, v])
            }
            0x67 | 0x77 | 0xc7 => {
                let v = rng.below(64) as i32;
                rng.pick(&[0, 63, v])
            }
            0xd4 | 0xdc => rng.pick(&[16, 32, 64]),
            _ => generate::imm32(rng),
        };
        let xv = operand(opc, imm, x);
        let res = alu_ref(opc, imm, d, xv);
        if alu_classes(opc, imm, d, xv, res).contains(&class) {
            s.asm.lddw(1, d);
            s.asm.lddw(2, x);
            s.asm.i(ins(opc, 1, 2, 0, imm));
            s.asm.exit();
            return Ok(());
        }
    }
    Err(format!("no operands found for {opc:#04x} {class}"))
}

/// Draw operands for jump `opc` with condition `want` and the class.
fn jump_operands(
    rng: &mut Rng,
    opc: u8,
    want: Option<bool>,
    class: Option<&str>,
) -> Result<(u64, u64, i32), String> {
    let op = opc >> 4;
    for _ in 0..100_000 {
        let d = generate::val64(rng);
        let mut x = generate::val64(rng);
        if rng.chance(1, 4) {
            // equal low halves, different high halves
            x = (d & 0xffff_ffff) | (generate::val64(rng) << 32);
        }
        let imm = if rng.chance(1, 4) {
            d as i32
        } else {
            generate::imm32(rng)
        };
        let xv = operand(opc, imm, x);
        let c = cond(op, d, xv, opc & 7 == 6);
        if want.is_some_and(|w| w != c) {
            continue;
        }
        if let Some(cl) = class {
            if !jump_operand_classes(opc, imm, d, xv).contains(&cl) {
                continue;
            }
        }
        return Ok((d, x, imm));
    }
    Err(format!("no operands found for {opc:#04x} {class:?}"))
}

fn jump_case(rng: &mut Rng, s: &mut Sweep, opc: u8, class: &str) -> Result<(), String> {
    let a = &mut s.asm;
    match class {
        "backward" => {
            // 0: ja +1; 1: exit; 2: ja -2 (to 1)
            a.i(ins(opc, 0, 0, 1, 0));
            a.exit();
            a.i(ins(opc, 0, 0, -2, 0));
        }
        "to-first-slot" => {
            // 0: if r9 == 1 goto end; 1: r9 = 1; set operands; J -> 0; end: exit
            let (d, x, imm) = jump_operands(rng, opc, Some(true), None)?;
            a.items.push(Item::Jmp {
                i: ins(0x15, 9, 0, 0, 1),
                target: Target::Label(5),
            });
            a.i(ins(0xb7, 9, 0, 0, 1));
            a.lddw(1, d);
            a.lddw(2, x);
            a.items.push(Item::Jmp {
                i: ins(opc, 1, 2, 0, imm),
                target: Target::Label(0),
            });
            a.exit();
        }
        _ => {
            // set operands; J +1; r0 = 1; exit
            let (want, cl) = match class {
                "taken" | "to-last-slot" | "forward" => (Some(true), None),
                "not-taken" => (Some(false), None),
                "any" => (None, None),
                c => (None, Some(c)),
            };
            let (d, x, imm) = if opc == 0x05 {
                (0, 0, 0)
            } else {
                jump_operands(rng, opc, want, cl)?
            };
            a.lddw(1, d);
            a.lddw(2, x);
            a.i(ins(opc, 1, 2, 1, imm));
            a.i(ins(0xb7, 0, 0, 0, 1));
            a.exit();
        }
    }
    Ok(())
}

fn mem_case(rng: &mut Rng, s: &mut Sweep, opc: u8, class: &str) -> Result<(), String> {
    let w = mem_width(opc);
    let store = opc & 7 != 1;
    let input_aligned = MM_INPUT_START + w * rng.below((INPUT_LEN - w) / w);
    let (base, off): (Option<u64>, i16) = match class {
        "any" | "in-bounds" => (Some(input_aligned), 0),
        "off-negative" => (Some(input_aligned), -8 * (1 + rng.below(64) as i16)),
        "unaligned" => (Some(MM_INPUT_START + 1 + rng.below(w - 1)), 0),
        "last-bytes" => (
            Some(if store {
                MM_INPUT_START + INPUT_LEN - w
            } else {
                RODATA_LEN as u64 - w
            }),
            0,
        ),
        // r10 + off, above the frame pointer (v3 frames have no gaps)
        "stack-above-fp" => (None, 8 * (1 + rng.below(8) as i16)),
        "unmapped" => (
            Some(rng.pick(&[
                HEAP_END + 8,
                MM_STACK_START - 16,
                TEXT_VADDR,
                MM_INPUT_START + 0x1000,
            ])),
            0,
        ),
        "straddle-end" => (Some(HEAP_END - w + 1 + rng.below(w - 1)), 0),
        "straddle-into-next" => (Some(RO_START - w + 1 + rng.below(w - 1)), 0),
        "read-only" => (Some(rng.pick(&[RO_START, RO_START + 8, 0])), 0),
        c => return Err(format!("no constructor for {opc:#04x} {c}")),
    };
    let a = &mut s.asm;
    let b = match base {
        Some(addr) => {
            a.lddw(5, addr.wrapping_sub(off as i64 as u64));
            5
        }
        None => 10,
    };
    a.lddw(2, rng.next());
    match opc & 7 {
        1 => a.i(ins(opc, 1, b, off, 0)),
        2 => a.i(ins(opc, b, 0, off, generate::imm32(rng))),
        _ => a.i(ins(opc, b, 2, off, 0)),
    };
    a.exit();
    Ok(())
}

fn call_case(
    rng: &mut Rng,
    s: &mut Sweep,
    loaders: &Loaders,
    opc: u8,
    class: &str,
) -> Result<(), String> {
    let a = &mut s.asm;
    let text = |slot: u64| TEXT_VADDR + 8 * slot;
    match (opc, class) {
        (0x85, "any" | "internal") | (0x95, "inner") => {
            // 0: call 2; 1: exit; 2: r0 = 7; 3: exit
            a.i(ins(0x85, 0, 1, 0, 1));
            a.exit();
            a.i(ins(0xb7, 0, 0, 0, 7));
            a.exit();
        }
        (0x95, "inner-restores-r6-r9") => {
            // 0: r6 = 1; 1: call 3; 2: exit; 3: r6..r9 = ...; exit
            a.i(ins(0xb7, 6, 0, 0, 1));
            a.i(ins(0x85, 0, 1, 0, 1));
            a.exit();
            let r = 6 + rng.below(4) as u8;
            a.i(ins(0xb7, r, 0, 0, 2 + rng.below(100) as i32));
            a.exit();
        }
        (0x95, _) => {
            a.i(ins(0xb7, 0, 0, 0, rng.next() as i32));
            a.exit();
        }
        (0x85, "target-before-start") => {
            a.i(ins(0x85, 0, 1, 0, rng.pick(&[-2, -5, i32::MIN])));
            a.exit();
        }
        (0x85, "target-past-end") => {
            a.i(ins(0x85, 0, 1, 0, rng.pick(&[1, 2, 1000, i32::MAX])));
            a.exit();
        }
        (0x85, "target-lddw-hi") => {
            // 0: call 3; 1: exit; 2-3: lddw; 4: exit
            a.i(ins(0x85, 0, 1, 0, 2));
            a.exit();
            a.lddw(3, rng.next());
            a.exit();
        }
        (0x85 | 0x8d, "depth-limit") => {
            // r1 = 100; f: if r1 == 0 goto ret; r1 -= 1; call f; ret: exit
            if opc == 0x8d {
                a.lddw(9, text(3));
            }
            a.i(ins(0xb7, 1, 0, 0, rng.pick(&[64, 65, 100])));
            let f = a.here();
            a.items.push(Item::Jmp {
                i: ins(0x15, 1, 0, 0, 0),
                target: Target::Label(f + 3),
            });
            a.i(ins(0x07, 1, 0, 0, -1));
            if opc == 0x8d {
                a.i(ins(0x8d, 9, 0, 0, 0));
            } else {
                a.items.push(Item::Call {
                    src: 1,
                    target: Target::Label(f),
                    delta: 0,
                });
            }
            a.exit();
        }
        (0x85, "src-not-0-or-1") => {
            a.i(ins(0x85, 0, 2 + rng.below(9) as u8, 0, 1));
            a.exit();
            a.exit();
        }
        (0x85, "unknown-syscall") => {
            let h = loop {
                let h = rng.next() as u32;
                if !crate::vm::is_registered(loaders, h) {
                    break h;
                }
            };
            a.syscall(h);
            a.exit();
        }
        (0x8d, "any" | "valid" | "unaligned" | "below-text" | "past-end") => {
            // 0-1: lddw r3, target; 2: callx r3; 3: exit; 4: r0 = 5; 5: exit
            let t = match class {
                "unaligned" => text(4) + 1 + rng.below(7),
                "below-text" => rng.pick(&[0, TEXT_VADDR - 8, TEXT_VADDR - 1]),
                "past-end" => rng.pick(&[text(6), text(1000), u64::MAX]),
                _ => text(4),
            };
            let r = rng.below(10) as u8;
            a.lddw(r, t);
            a.i(ins(0x8d, r, 0, 0, 0));
            a.exit();
            a.i(ins(0xb7, 0, 0, 0, 5));
            a.exit();
        }
        (0x8d, "target-lddw-hi") => {
            // 0-1: lddw r3, slot 5; 2: callx r3; 3: exit; 4-5: lddw; 6: exit
            a.lddw(3, text(5));
            a.i(ins(0x8d, 3, 0, 0, 0));
            a.exit();
            a.lddw(4, rng.next());
            a.exit();
        }
        (_, c) => return Err(format!("no constructor for {opc:#04x} {c}")),
    }
    Ok(())
}

/// `[s1, s2)` offsets into input and heap whose first differing byte
/// orders as `want` (`None`: equal), from the initial contents.
fn memcmp_args(
    rng: &mut Rng,
    regions: &[RegionSpec],
    want: std::cmp::Ordering,
) -> Option<(u64, u64, u64)> {
    let byte = |vaddr: u64| -> u8 {
        regions
            .iter()
            .find(|r| vaddr >= r.vaddr && vaddr < r.vaddr + r.len)
            .map_or(0, |r| {
                r.data.get((vaddr - r.vaddr) as usize).copied().unwrap_or(0)
            })
    };
    for _ in 0..10_000 {
        let n = 1 + rng.below(16);
        let s1 = MM_INPUT_START + rng.below(INPUT_LEN - n);
        let s2 = if want == std::cmp::Ordering::Equal {
            s1
        } else {
            MM_HEAP_START + rng.below(HEAP_LEN - n)
        };
        let o = (0..n)
            .map(|i| byte(s1 + i).cmp(&byte(s2 + i)))
            .find(|o| o.is_ne())
            .unwrap_or(std::cmp::Ordering::Equal);
        if o == want {
            return Some((s1, s2, n));
        }
    }
    None
}

fn sys_case(
    rng: &mut Rng,
    s: &mut Sweep,
    regions: &[RegionSpec],
    h: u32,
    class: &str,
) -> Result<(), String> {
    let stack_slot = STACK_TOP_FRAME - 4 * (1 + rng.below(8));
    let small = 1 + rng.below(32);
    let bogus = rng.pick(&[0u64, 0xdead, u64::MAX]);
    let budget = matches!(class, "exact-budget" | "over-budget");
    let c = if budget { "ok" } else { class };
    // r1..r4
    let args: [u64; 4] = match (h, c) {
        (SYS_MEMCPY | SYS_MEMMOVE, "ok") => [MM_INPUT_START, MM_HEAP_START, small, 0],
        (SYS_MEMCPY | SYS_MEMMOVE, "len-0") => [bogus, bogus, 0, 0],
        (SYS_MEMCPY, "overlap") | (SYS_MEMMOVE, "overlapping") => {
            let d = MM_INPUT_START + 16;
            [
                d,
                d + rng.pick(&[0u64, 1, 4, 15]) - rng.pick(&[0u64, 8]),
                16,
                0,
            ]
        }
        (SYS_MEMCPY | SYS_MEMMOVE, "dst-oob") => [HEAP_END - 4, MM_INPUT_START, 16, 0],
        (SYS_MEMCPY | SYS_MEMMOVE, "src-oob") => [MM_INPUT_START, HEAP_END - 4, 16, 0],
        (SYS_MEMCPY | SYS_MEMMOVE, "dst-read-only") => [RO_START, MM_INPUT_START, 8, 0],
        (SYS_MEMSET, "ok") => [MM_INPUT_START, rng.next(), small, 0],
        (SYS_MEMSET, "len-0") => [bogus, rng.next(), 0, 0],
        (SYS_MEMSET, "oob") => [HEAP_END - 4, rng.next(), 16, 0],
        (SYS_MEMSET, "read-only") => [rng.pick(&[RO_START, 0]), rng.next(), 8, 0],
        (SYS_MEMCMP, "ok" | "equal" | "less" | "greater") => {
            let want = match c {
                "less" => std::cmp::Ordering::Less,
                "greater" => std::cmp::Ordering::Greater,
                _ => std::cmp::Ordering::Equal,
            };
            let (s1, s2, n) = memcmp_args(rng, regions, want).ok_or("no memcmp operands found")?;
            [s1, s2, n, stack_slot]
        }
        (SYS_MEMCMP, "len-0") => [bogus, bogus, 0, stack_slot],
        (SYS_MEMCMP, "oob") => [HEAP_END - 4, MM_INPUT_START, 16, stack_slot],
        (SYS_MEMCMP, "result-misaligned") => [
            MM_INPUT_START,
            MM_HEAP_START,
            8,
            MM_INPUT_START + 32 + 1 + rng.below(3),
        ],
        (SYS_MEMCMP, "result-read-only") => [MM_INPUT_START, MM_HEAP_START, 8, RO_START],
        (SYS_REMAINING, "ok") => [0; 4],
        (SYS_RETURN_DATA, "ok") => [MM_INPUT_START, small, 0, 0],
        (SYS_RETURN_DATA, "len-0") => [bogus, 0, 0, 0],
        (SYS_RETURN_DATA, "len-max") => [MM_STACK_START, 1024, 0, 0],
        (SYS_RETURN_DATA, "too-long") => [MM_STACK_START, rng.pick(&[1025, 4096]), 0, 0],
        (SYS_RETURN_DATA, "oob") => [HEAP_END - 4, 16, 0, 0],
        (_, c) => {
            return Err(format!(
                "no constructor for {} {c}",
                syscall_name(h).unwrap_or("?")
            ))
        }
    };
    for (k, v) in args.iter().enumerate() {
        s.asm.lddw(1 + k as u8, *v);
    }
    let before = s.steps();
    s.asm.syscall(h);
    if h == SYS_MEMCMP {
        s.asm.i(ins(0x61, 0, 4, 0, 0));
    }
    s.asm.exit();
    let mut regs = [0u64; 11];
    regs[1..5].copy_from_slice(&args);
    let cost = sys_cost(h, &regs);
    s.cu = match class {
        "exact-budget" => Some(before + 1 + cost),
        "over-budget" => Some(before + cost),
        _ => None,
    };
    Ok(())
}

fn run_case(s: &mut Sweep, class: &str) -> Result<(), String> {
    for k in 0..5 {
        s.asm.i(ins(0x07, 0, 0, 0, k));
    }
    match class {
        "cu-exhausted" => {
            s.asm.exit();
            s.cu = Some(3);
        }
        "exit-at-zero-cu" => {
            s.asm.exit();
            s.cu = Some(6);
        }
        "execution-overrun" => {}
        c => return Err(format!("no constructor for run {c}")),
    }
    Ok(())
}

/// The number of sweep cases.
pub fn sweep_len() -> u64 {
    targets().len() as u64
}

/// Sweep case `k` (for target pair `k`) under `seed`: the text, rodata,
/// regions, registers and budget.
pub fn sweep(seed: u64, k: u64, loaders: &Loaders) -> Result<Case, String> {
    let t = targets();
    let (row, class) = t[k as usize];
    let mut rng = Rng::new(seed ^ k.wrapping_mul(0xa076_1d64_78bd_642f) ^ 0x0515_7ee9);
    rng.next();
    let (rodata, regions) = sweep_layout(&mut rng);
    let mut s = Sweep::new();
    match row {
        Row::Op(o) if is_alu(o) => alu_case(&mut rng, &mut s, o, class)?,
        Row::Op(o) if is_jump(o) => jump_case(&mut rng, &mut s, o, class)?,
        Row::Op(o) if matches!(o & 7, 1..=3) => mem_case(&mut rng, &mut s, o, class)?,
        Row::Op(0x18) => {
            let v = match class {
                "hi-nonzero" => generate::val64(&mut rng) | (1 + rng.below(u32::MAX as u64)) << 32,
                _ => 0x8000_0000 | rng.below(1 << 31),
            };
            s.asm.lddw(1, v);
            s.asm.exit();
        }
        Row::Op(o) => call_case(&mut rng, &mut s, loaders, o, class)?,
        Row::Sys(h) => sys_case(&mut rng, &mut s, &regions, h, class)?,
        Row::Run => run_case(&mut s, class)?,
    }
    let text = s.asm.assemble(&mut rng);
    let mut regs = [0u64; 11];
    regs[10] = STACK_TOP_FRAME;
    Ok(Case {
        name: format!("s{seed}-sweep{k}"),
        note: format!("sweep {row} {class}"),
        text,
        rodata,
        entry: 0,
        cu: s.cu.unwrap_or(10_000),
        regs,
        regions,
        full_mem: true,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn targets_are_distinct() {
        let t = targets();
        let set: BTreeSet<Pair> = t.iter().copied().collect();
        assert_eq!(set.len(), t.len());
    }

    #[test]
    fn opcode_set_matches_model_and_verifier() {
        let n = check_opcode_set(&crate::isa_path(), &crate::vm::loaders()).unwrap();
        assert_eq!(n, OPCODES.len());
    }

    #[test]
    fn lean_table_parse_sees_a_change() {
        let isa = "def mnemonic (opc : UInt8) : Option String :=\n  match opc.toNat with\n  | 0x18 => some \"lddw\"\n  | 0x07 => some \"add64_imm\"\n  | _ => none\n";
        let m = lean_opcodes(isa).unwrap();
        assert_eq!(m.len(), 2);
        assert_eq!(m[&0x07], "add64_imm");
    }

    #[test]
    fn verifier_probe_knows_v2_only_opcodes_are_invalid() {
        let l = crate::vm::loaders();
        assert_eq!(verifier_accepts(0x36, &l), Some(true)); // jge32_imm
                                                            // v2's lmul32_reg: class 6 is JMP32 in v3, and 0x8 is no condition
        assert_eq!(verifier_accepts(0x8e, &l), Some(false));
        assert_eq!(verifier_accepts(0x00, &l), Some(false));
    }

    #[test]
    fn every_sweep_case_builds() {
        let l = crate::vm::loaders();
        for k in 0..sweep_len() {
            sweep(1, k, &l).unwrap();
        }
    }
}
