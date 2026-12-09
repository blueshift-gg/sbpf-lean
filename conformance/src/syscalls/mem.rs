//! The memory syscalls and the two the builtins use besides them
//! (`Sbpf/Syscalls/Mem.lean`): `sol_memcpy_`, `sol_memmove_`,
//! `sol_memset_`, `sol_memcmp_`, `sol_remaining_compute_units`,
//! `sol_set_return_data`. Each charges its whole cost first.

use solana_sbpf::ebpf::{MM_HEAP_START, MM_INPUT_START, MM_STACK_START};

use super::{budget_classes, Call, Charges, ErrKind, Group, RunState, SweepCtx};
use crate::{
    coverage::{HEAP_END, HEAP_LEN, INPUT_LEN, RO_START},
    generate::{
        ins, mem_len, ptr, val64, Asm, Layout, Rng, STACK_TOP_FRAME, SYS_MEMCMP, SYS_MEMCPY,
        SYS_MEMMOVE, SYS_MEMSET, SYS_REMAINING, SYS_RETURN_DATA,
    },
    vm::RegionSpec,
};

pub const GROUP: Group = Group {
    syscalls: &[
        SYS_MEMCPY,
        SYS_MEMMOVE,
        SYS_MEMSET,
        SYS_MEMCMP,
        SYS_REMAINING,
        SYS_RETURN_DATA,
    ],
    classes,
    charges,
    classify,
    sweep,
    random: Some(random),
};

fn classes(h: u32) -> Vec<&'static str> {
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

/// The cost (Sbpf/Syscalls/Mem.lean, `Syscall.cost`), charged first.
fn cost(h: u32, args: &[u64; 5]) -> u64 {
    match h {
        SYS_REMAINING => 100,
        SYS_RETURN_DATA => args[1] / 250 + 100,
        _ => (args[2] / 250).max(10),
    }
}

fn charges(c: &Call, _: &RunState) -> Option<Charges> {
    Some(vec![("over-budget", cost(c.h, &c.args))])
}

fn classify(c: &Call, st: &mut RunState) -> Vec<&'static str> {
    let mut out = budget_classes(c, &charges(c, st).unwrap());
    if c.h == SYS_RETURN_DATA && c.ok() {
        st.return_len = Some(c.args[1]);
    }
    let charged = c.cu.is_some_and(|cu| cu >= cost(c.h, &c.args));
    if !charged {
        return out;
    }
    let faulted = !c.ok();
    let [r1, r2, r3, r4, _] = c.args;
    match c.h {
        SYS_MEMCPY | SYS_MEMMOVE => {
            let n = r3;
            let overlap = if r1 < r2 { r2 - r1 < n } else { r1 - r2 < n };
            let k = if n == 0 {
                (!faulted).then_some("len-0")
            } else if c.h == SYS_MEMCPY && overlap {
                faulted.then_some("overlap")
            } else if c.fits(r1, n).is_none() {
                faulted.then_some("dst-oob")
            } else if !c.writable(r1, n) {
                faulted.then_some("dst-read-only")
            } else if c.fits(r2, n).is_none() {
                faulted.then_some("src-oob")
            } else if faulted {
                None
            } else if overlap {
                Some("overlapping")
            } else {
                Some("ok")
            };
            out.extend(k);
        }
        SYS_MEMSET => {
            let n = r3;
            out.extend(if n == 0 {
                (!faulted).then_some("len-0")
            } else if c.fits(r1, n).is_none() {
                faulted.then_some("oob")
            } else if !c.writable(r1, n) {
                faulted.then_some("read-only")
            } else {
                (!faulted).then_some("ok")
            });
        }
        SYS_MEMCMP => {
            let n = r3;
            // `ldxw r0, [r4]` right after: the result.
            let text = c.text;
            let pc = c.trace[0][11] as usize;
            let next = text.get(8 * (pc + 1)..8 * (pc + 1) + 8);
            let cmp = (next.is_some_and(|i| i[0] == 0x61 && i[1] == 0x40 && i[2..4] == [0, 0]))
                .then(|| c.trace.get(2).map(|n| n[0] as u32 as i32))
                .flatten();
            let k = if n > 0 && (c.fits(r1, n).is_none() || c.fits(r2, n).is_none()) {
                faulted.then_some("oob")
            } else if let Some(r) = c.fits(r4, 4) {
                if !r.2 {
                    faulted.then_some("result-read-only")
                } else if (r4 - r.0) % 4 != 0 {
                    c.failed(ErrKind::Unaligned).then_some("result-misaligned")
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
            out.extend(k);
        }
        SYS_REMAINING => {
            if !faulted {
                out.push("ok");
            }
        }
        _ => {
            let n = r2;
            out.extend(if n > 1024 {
                faulted.then_some("too-long")
            } else if n == 0 {
                (!faulted).then_some("len-0")
            } else if c.fits(r1, n).is_none() {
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
    out
}

/// `[s1, s2)` offsets into input and heap whose first differing byte
/// orders as `want` (`Equal`: equal), from the initial contents.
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

fn sweep(s: &mut SweepCtx, h: u32, class: &str) -> Result<(), String> {
    let rng = &mut *s.rng;
    let stack_slot = STACK_TOP_FRAME - 4 * (1 + rng.below(8));
    let small = 1 + rng.below(32);
    let bogus = rng.pick(&[0u64, 0xdead, u64::MAX]);
    let budget = matches!(class, "exact-budget" | "over-budget");
    let c = if budget { "ok" } else { class };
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
            let (s1, s2, n) =
                memcmp_args(rng, &s.regions, want).ok_or("no memcmp operands found")?;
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
                super::name(h).unwrap_or("?")
            ))
        }
    };
    let args = [args[0], args[1], args[2], args[3], 0];
    for (k, v) in args.iter().enumerate().take(4) {
        s.asm.lddw(1 + k as u8, *v);
    }
    let before = s.steps();
    s.asm.syscall(h);
    if h == SYS_MEMCMP {
        s.asm.i(ins(0x61, 0, 4, 0, 0));
    }
    s.asm.exit();
    s.set_budget(before, class, Some(vec![("over-budget", cost(h, &args))]))
}

/// A random call of one of the six, with edge arguments.
fn random(rng: &mut Rng, a: &mut Asm, lay: &Layout) {
    match rng.below(7) {
        0 | 1 => {
            let n = mem_len(rng);
            let dst = ptr(rng, lay, n.min(64));
            let src = if rng.chance(1, 4) {
                dst.wrapping_add(rng.below(2 * n.min(16) + 1))
                    .wrapping_sub(n.min(16))
            } else {
                ptr(rng, lay, n.min(64))
            };
            a.lddw(1, dst);
            a.lddw(2, src);
            a.set(3, n);
            a.syscall(if rng.chance(1, 2) {
                SYS_MEMCPY
            } else {
                SYS_MEMMOVE
            });
        }
        2 => {
            let n = mem_len(rng);
            a.lddw(1, ptr(rng, lay, n.min(64)));
            a.set(2, val64(rng));
            a.set(3, n);
            a.syscall(SYS_MEMSET);
        }
        3 => {
            let n = mem_len(rng);
            let s1 = ptr(rng, lay, n.min(64));
            let s2 = if rng.chance(1, 4) {
                s1
            } else {
                ptr(rng, lay, n.min(64))
            };
            let res = match rng.below(3) {
                0 => STACK_TOP_FRAME - 4 * (1 + rng.below(8)),
                // anywhere in a writable region: the alignment rule is
                // relative to the region's start
                1 => {
                    let mut w: Vec<_> = lay
                        .spans()
                        .into_iter()
                        .filter(|s| s.2 && s.1 >= 4)
                        .collect();
                    let odd: Vec<_> = w.iter().copied().filter(|s| s.0 % 4 != 0).collect();
                    if !odd.is_empty() && rng.chance(2, 3) {
                        w = odd;
                    }
                    let (start, len, _) = w[rng.below(w.len() as u64) as usize];
                    start + rng.below(len - 3)
                }
                _ => ptr(rng, lay, 4),
            };
            a.lddw(1, s1);
            a.lddw(2, s2);
            a.set(3, n);
            a.lddw(4, res);
            a.syscall(SYS_MEMCMP);
        }
        4 | 5 => {
            a.syscall(SYS_REMAINING);
            if rng.chance(1, 2) {
                a.i(ins(0xbf, 6 + rng.below(4) as u8, 0, 0, 0));
            }
        }
        _ => {
            let n = match rng.below(4) {
                0 => rng.pick(&[0, 1, 8, 1023, 1024, 1025]),
                1 => mem_len(rng),
                _ => rng.below(40),
            };
            a.lddw(1, ptr(rng, lay, n.min(64)));
            a.set(2, n);
            a.syscall(SYS_RETURN_DATA);
        }
    }
}
