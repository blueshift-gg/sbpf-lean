//! The runtime syscalls (`Sbpf/Syscalls/Runtime.lean`): `abort`,
//! `sol_panic_`, `sol_get_return_data`, `sol_get_stack_height`,
//! `sol_alloc_free_`, `sol_get_processed_sibling_instruction`.

use solana_sbpf::ebpf::{MM_HEAP_START, MM_INPUT_START, MM_STACK_START};

use super::{hash, Call, Charges, ErrKind, Group, RunState, SweepCtx, HEAP_END, RO_START};
use crate::{
    env::{self, Ix, Level, Tx},
    generate::{ptr, val64, Asm, Layout, Rng, STACK_TOP_FRAME, SYS_RETURN_DATA},
};

pub const ABORT: u32 = hash("abort");
pub const PANIC: u32 = hash("sol_panic_");
pub const GET_RETURN_DATA: u32 = hash("sol_get_return_data");
pub const STACK_HEIGHT: u32 = hash("sol_get_stack_height");
pub const ALLOC_FREE: u32 = hash("sol_alloc_free_");
pub const SIBLING: u32 = hash("sol_get_processed_sibling_instruction");

pub const GROUP: Group = Group {
    syscalls: &[
        ABORT,
        PANIC,
        GET_RETURN_DATA,
        STACK_HEIGHT,
        ALLOC_FREE,
        SIBLING,
    ],
    classes,
    charges,
    classify,
    sweep,
    random: Some(random),
};

fn classes(h: u32) -> Vec<&'static str> {
    match h {
        ABORT => vec!["fails"],
        PANIC => vec!["panics", "len-0", "invalid-utf8", "oob", "over-budget"],
        GET_RETURN_DATA => vec![
            "no-data",
            "len-0",
            "partial",
            "full",
            "longer",
            "dst-oob",
            "dst-read-only",
            "program-id-oob",
            "overlap",
            "exact-budget",
            "over-budget-base",
            "over-budget-copy",
        ],
        STACK_HEIGHT => vec!["top-level", "cpi", "exact-budget", "over-budget"],
        ALLOC_FREE => vec![
            "alloc",
            "aligned-up",
            "fills-heap",
            "size-0",
            "exhausted",
            "free",
            "bad-layout",
        ],
        _ => vec![
            "none",
            "found",
            "header-mismatch",
            "cpi-level",
            "header-oob",
            "header-read-only",
            "header-misaligned",
            "program-id-oob",
            "data-oob",
            "accounts-oob",
            "overlap",
            "exact-budget",
            "over-budget",
        ],
    }
}

fn charges(c: &Call, st: &RunState) -> Option<Charges> {
    Some(match c.h {
        ABORT | ALLOC_FREE => vec![],
        PANIC => vec![("over-budget", c.args[1])],
        GET_RETURN_DATA => {
            // the copy is charged only when something is copied
            let n = c.args[1].min(st.return_len?);
            let mut v = vec![("over-budget-base", 100)];
            if n > 0 {
                v.push(("over-budget-copy", (n + 32) / 250));
            }
            v
        }
        _ => vec![("over-budget", 100)],
    })
}

fn classify(c: &Call, st: &mut RunState) -> Vec<&'static str> {
    let mut out = Vec::new();
    let [a1, a2, a3, a4, a5] = c.args;
    match c.h {
        ABORT => {
            if c.failed(ErrKind::Abort) {
                out.push("fails");
            }
        }
        PANIC => {
            if c.failed(ErrKind::Panic) {
                out.push(if a2 == 0 { "len-0" } else { "panics" });
            } else if c.failed(ErrKind::InvalidString) {
                out.push("invalid-utf8");
            } else if c.failed(ErrKind::Access) {
                out.push("oob");
            }
        }
        GET_RETURN_DATA => {
            let Some(rd) = st.return_len else {
                return out;
            };
            let n = a2.min(rd);
            if c.ok() {
                out.push(if rd == 0 {
                    "no-data"
                } else if a2 == 0 {
                    "len-0"
                } else if a2 < rd {
                    "partial"
                } else if a2 == rd {
                    "full"
                } else {
                    "longer"
                });
            } else if c.failed(ErrKind::Overlap) {
                out.push("overlap");
            } else if c.failed(ErrKind::Access) {
                if c.fits(a1, n).is_none() {
                    out.push("dst-oob");
                } else if !c.writable(a1, n) {
                    out.push("dst-read-only");
                } else if !c.writable(a3, 32) {
                    out.push("program-id-oob");
                }
            }
        }
        STACK_HEIGHT => {
            if let Some(r0) = c.r0() {
                out.push(if r0 == 1 { "top-level" } else { "cpi" });
            }
        }
        ALLOC_FREE => {
            let Some(r0) = c.r0() else {
                st.heap_pos = None;
                return out;
            };
            if a1 > i64::MAX as u64 - 7 {
                out.push("bad-layout");
            } else if a2 != 0 {
                out.push("free");
            } else if r0 == 0 {
                out.push("exhausted");
            } else {
                out.push("alloc");
                if a1 == 0 {
                    out.push("size-0");
                }
                if let Some(pos) = st.heap_pos {
                    if r0 > MM_HEAP_START + pos {
                        out.push("aligned-up");
                    }
                }
                st.heap_pos = Some(r0 - MM_HEAP_START + a1);
                let heap = c
                    .env
                    .heap_size
                    .or_else(|| c.spans.iter().find(|g| g.0 == MM_HEAP_START).map(|g| g.1));
                if heap == st.heap_pos {
                    out.push("fills-heap");
                }
            }
        }
        _ => {
            if let Some(r0) = c.r0() {
                if r0 == 0 {
                    out.push("none");
                } else {
                    if c.env.stack_height() > 1 {
                        out.push("cpi-level");
                    }
                    // the header changed iff the lengths did not match
                    if let (Some(m0), Some(m1)) = (c.mem, c.after) {
                        out.push(if m0.bytes(a2, 16) == m1.bytes(a2, 16) {
                            "found"
                        } else {
                            "header-mismatch"
                        });
                    }
                }
            } else if c.failed(ErrKind::Overlap) {
                out.push("overlap");
            } else if c.failed(ErrKind::Unaligned) {
                out.push("header-misaligned");
            } else if c.failed(ErrKind::Access) {
                if c.fits(a2, 16).is_none() {
                    out.push("header-oob");
                } else if !c.writable(a2, 16) {
                    out.push("header-read-only");
                } else if let Some(m) = c.mem {
                    let dl = m.u64(a2).unwrap_or(0);
                    let al = m.u64(a2 + 8).unwrap_or(0);
                    if !c.writable(a3, 32) {
                        out.push("program-id-oob");
                    } else if dl > 0 && !c.writable(a4, dl) {
                        out.push("data-oob");
                    } else if al > 0 && !c.writable(a5, al.saturating_mul(34)) {
                        out.push("accounts-oob");
                    }
                }
            }
        }
    }
    out
}

/// A free stack area for the sweep's buffers (above the frame `r10` points
/// to; 16-aligned).
const BUF: u64 = MM_STACK_START + 4096 + 1024;

/// An instruction with `k` accounts and `d` bytes of data.
fn ix(rng: &mut Rng, program: u16, k: usize, d: usize) -> Ix {
    Ix {
        program,
        accounts: (0..k)
            .map(|_| (rng.below(4) as u16, rng.chance(1, 2), rng.chance(1, 2)))
            .collect(),
        data: rng.bytes(d),
        cpis: Vec::new(),
    }
}

/// A transaction whose current instruction has an earlier sibling
/// (`cpi`: at stack height 2) with `k` accounts and `d` bytes of data.
fn sibling_tx(rng: &mut Rng, cpi: bool, k: usize, d: usize) -> Tx {
    let accounts = (0..2).map(|_| super::key(rng)).collect();
    let sib = ix(rng, 2, k, d);
    if cpi {
        Tx {
            accounts,
            before: vec![ix(rng, 3, 1, 2)],
            after: 1,
            stack: vec![Level {
                ix: ix(rng, 3, 2, 3),
                done: vec![sib],
            }],
            current: Ix::default(),
        }
    } else {
        Tx {
            accounts,
            before: vec![sib],
            after: rng.below(2) as usize,
            stack: vec![],
            current: Ix::default(),
        }
    }
}

fn sweep(s: &mut SweepCtx, h: u32, class: &str) -> Result<(), String> {
    let budget = class == "exact-budget" || class.starts_with("over-budget");
    let mut args = [0u64; 5];
    match (h, class) {
        (ABORT, _) => args = [val64(s.rng), 0, 0, 0, 0],
        (PANIC, _) => {
            let n = 1 + s.rng.below(30);
            let msg: Vec<u8> = (0..n).map(|_| b'a' + s.rng.below(26) as u8).collect();
            s.put(MM_INPUT_START, &msg);
            args = [MM_INPUT_START, n, val64(s.rng), val64(s.rng), 0];
            match class {
                "len-0" => args[..2].copy_from_slice(&[s.rng.pick(&[0u64, u64::MAX]), 0]),
                "invalid-utf8" => s.put(MM_INPUT_START, &[0xc3]),
                "oob" => args[..2].copy_from_slice(&[HEAP_END - 4, 16]),
                _ => {}
            }
        }
        (GET_RETURN_DATA, _) => return sweep_return_data(s, class),
        (STACK_HEIGHT, _) => {
            if class == "cpi" {
                s.env.tx = env::random_tx(s.rng);
                if s.env.tx.stack.is_empty() {
                    s.env.tx.stack.push(Level::default());
                    s.env.tx.stack[0].ix.program = 2;
                    s.env.tx.accounts.push(super::key(s.rng));
                }
            }
        }
        (ALLOC_FREE, _) => return sweep_alloc(s, class),
        (_, _) => return sweep_sibling(s, class),
    }
    let charges = if budget { s.charges(h, args) } else { None };
    s.call(h, args, class, charges)
}

fn sweep_return_data(s: &mut SweepCtx, class: &str) -> Result<(), String> {
    // set the return data (input bytes), then get it into the stack
    let rd: u64 = match class {
        "no-data" => 0,
        "over-budget-copy" | "exact-budget" => 218 + s.rng.below(800),
        // more than the 4 bytes left before the heap's end, at most the
        // 32 bytes of the read-only region
        "dst-oob" | "dst-read-only" => 8 + s.rng.below(25),
        _ => 2 + s.rng.below(59),
    };
    let src = BUF + 2048;
    let data = s.rng.bytes(rd as usize);
    s.put(src, &data);
    s.asm.lddw(1, src);
    s.asm.lddw(2, rd);
    s.asm.syscall(SYS_RETURN_DATA);
    s.spent += 100 + rd / 250;
    let len = match class {
        "len-0" => 0,
        "partial" => 1 + s.rng.below(rd - 1),
        "full" | "exact-budget" | "over-budget-copy" => rd,
        "longer" => rd + 1 + s.rng.below(100),
        _ => rd,
    };
    let (dst, pid) = match class {
        "dst-oob" => (HEAP_END - 4, BUF),
        "dst-read-only" => (RO_START, BUF),
        "program-id-oob" => (BUF, s.rng.pick(&[RO_START, HEAP_END - 16, 0])),
        "overlap" => (BUF, BUF + s.rng.below(rd)),
        _ => (BUF, BUF + 1536),
    };
    let args = [dst, len, pid, 0, 0];
    // the copy charge is (min(len, rd) + 32) / 250
    let n = len.min(rd);
    let charges = vec![
        ("over-budget-base", 100),
        ("over-budget-copy", if n == 0 { 0 } else { (n + 32) / 250 }),
    ];
    s.call(GET_RETURN_DATA, args, class, Some(charges))
}

fn sweep_alloc(s: &mut SweepCtx, class: &str) -> Result<(), String> {
    // the sweep's heap is 64 bytes
    let first = |s: &mut SweepCtx, size: u64| {
        s.asm.lddw(1, size);
        s.asm.lddw(2, 0);
        s.asm.syscall(ALLOC_FREE);
    };
    let args = match class {
        "alloc" => [1 + s.rng.below(64), 0, 0, 0, 0],
        "fills-heap" => {
            let n = s.rng.below(3) * 8;
            if n > 0 {
                first(s, n);
            }
            [64 - n, 0, 0, 0, 0]
        }
        "size-0" => [0, 0, 0, 0, 0],
        "aligned-up" => {
            let n = 1 + s.rng.below(7);
            first(s, n);
            [1 + s.rng.below(8), 0, 0, 0, 0]
        }
        "exhausted" => {
            if s.rng.chance(1, 2) {
                first(s, 8);
            }
            [65 + s.rng.below(1000), 0, 0, 0, 0]
        }
        "free" => [s.rng.below(64), 1 + s.rng.below(u64::MAX - 1), 0, 0, 0],
        _ => [
            s.rng
                .pick(&[i64::MAX as u64 - 6, i64::MAX as u64, u64::MAX]),
            0,
            0,
            0,
            0,
        ],
    };
    s.call(ALLOC_FREE, args, class, None)
}

fn sweep_sibling(s: &mut SweepCtx, class: &str) -> Result<(), String> {
    let k = s.rng.below(3) as usize;
    let d = 2 + s.rng.below(5) as usize;
    let cpi = class == "cpi-level" || s.rng.chance(1, 3);
    s.env.tx = sibling_tx(s.rng, cpi, k, d);
    let hdr = BUF;
    let (pid, data, accs) = (BUF + 64, BUF + 128, BUF + 256);
    let (mut dl, mut al) = (d as u64, k as u64);
    let _ = MM_INPUT_START;
    if class == "header-mismatch" {
        dl += 1 + s.rng.below(3);
    }
    let mut index = 0u64;
    let (mut hdr_at, mut pid_at, mut data_at, mut accs_at) = (hdr, pid, data, accs);
    match class {
        "none" => index = 1 + s.rng.below(3),
        "header-oob" => hdr_at = HEAP_END - 8,
        "header-read-only" => hdr_at = RO_START,
        "header-misaligned" => hdr_at = hdr + 1 + s.rng.below(7),
        "program-id-oob" => pid_at = HEAP_END - 16,
        "data-oob" => data_at = HEAP_END - 1,
        "accounts-oob" => {
            // at least one account so the slice is translated
            s.env.tx = sibling_tx(s.rng, cpi, 1 + k, d);
            al = 1 + k as u64;
            accs_at = HEAP_END - 1;
        }
        "overlap" => data_at = pid_at + s.rng.below(32),
        _ => {}
    }
    if hdr_at != HEAP_END - 8 && hdr_at != RO_START {
        let mut b = dl.to_le_bytes().to_vec();
        b.extend(al.to_le_bytes());
        s.put(hdr_at, &b);
    } else if hdr_at == RO_START {
        s.put(RO_START, &[0; 16]);
    }
    let args = [index, hdr_at, pid_at, data_at, accs_at];
    let charges = s.charges(SIBLING, args);
    s.call(SIBLING, args, class, charges)
}

/// A random runtime call.
fn random(rng: &mut Rng, a: &mut Asm, lay: &Layout) {
    let scratch = STACK_TOP_FRAME - 512;
    match rng.below(8) {
        0 => {
            if rng.chance(1, 4) {
                a.syscall(ABORT);
            }
        }
        1 => {
            let n = rng.pick(&[0, 1, 9, 64]);
            a.lddw(1, ptr(rng, lay, n));
            a.lddw(2, n);
            a.syscall(PANIC);
        }
        2 | 3 => {
            let n = rng.pick(&[0, 1, 8, 31, 300, 1024, u64::MAX]);
            a.lddw(
                1,
                if rng.chance(2, 3) {
                    scratch
                } else {
                    ptr(rng, lay, 8)
                },
            );
            a.lddw(2, n);
            a.lddw(
                3,
                if rng.chance(2, 3) {
                    scratch - 64
                } else {
                    ptr(rng, lay, 32)
                },
            );
            a.syscall(GET_RETURN_DATA);
        }
        4 => a.syscall(STACK_HEIGHT),
        5 => {
            a.lddw(1, rng.pick(&[0, 1, 7, 8, 100, 4096, 40_000, u64::MAX]));
            a.lddw(2, if rng.chance(4, 5) { 0 } else { val64(rng) });
            a.syscall(ALLOC_FREE);
        }
        _ => {
            // a header with small lengths at `scratch`
            a.lddw(9, scratch);
            a.i(crate::generate::ins(0x7a, 9, 0, 0, rng.below(6) as i32));
            a.i(crate::generate::ins(0x7a, 9, 0, 8, rng.below(4) as i32));
            a.lddw(1, rng.below(4));
            a.lddw(
                2,
                if rng.chance(4, 5) {
                    scratch
                } else {
                    ptr(rng, lay, 16)
                },
            );
            a.lddw(3, scratch + 16);
            a.lddw(4, scratch + 64);
            a.lddw(
                5,
                if rng.chance(4, 5) {
                    scratch + 128
                } else {
                    scratch + 20
                },
            );
            a.syscall(SIBLING);
        }
    }
}
