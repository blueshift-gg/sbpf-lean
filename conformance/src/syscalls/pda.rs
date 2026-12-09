//! The program-derived address (group B) syscalls (`Sbpf/Syscalls/Pda.lean`):
//! `sol_create_program_address` and `sol_try_find_program_address`. The
//! model hashes and decides "on the curve" itself; the sweep searches seeds
//! whose digest is on or off the curve (about half are each) so that both
//! outcomes, and a bump search that fails at 255, are exercised.

use solana_pubkey::Pubkey;
use solana_sbpf::ebpf::{MM_HEAP_START, MM_INPUT_START};

use super::{
    hash::{array, emit_bytes, slice_ok, slices, BUF, DATA, STACK_END},
    Call, Charges, ErrKind, Group, RunState, SweepCtx, HEAP_END, RO_START,
};
use crate::generate::{ptr, val64, Asm, Layout, Rng, STACK_TOP_FRAME};

pub const CREATE: u32 = super::hash("sol_create_program_address");
pub const FIND: u32 = super::hash("sol_try_find_program_address");

pub const GROUP: Group = Group {
    syscalls: &[CREATE, FIND],
    classes,
    charges,
    classify,
    sweep,
    random: Some(random),
};

const COST: u64 = 1500;
const MAX_SEEDS: u64 = 16;
const MAX_SEED_LEN: u64 = 32;

fn classes(h: u32) -> Vec<&'static str> {
    let mut c = vec![
        "ok",
        "no-seeds",
        "empty-seed",
        "max-seed-len",
        "too-many-seeds",
        "seed-too-long",
        "seeds-oob",
        "seeds-misaligned",
        "seed-oob",
        "program-id-oob",
        "address-oob",
        "address-read-only",
        "exact-budget",
    ];
    if h == CREATE {
        c.extend(["on-curve", "max-seeds", "over-budget"]);
    } else {
        c.extend([
            "bump-below-255",
            "no-bump",
            "bump-oob",
            "bump-read-only",
            "overlap",
            "over-budget-base",
            "over-budget-retry",
        ]);
    }
    c
}

/// The seeds and program id of a call, if they translate (`Err(())`: some
/// input fails; `Ok(None)`: memory unknown).
#[allow(clippy::type_complexity)]
fn inputs(c: &Call) -> Result<Option<(Vec<Vec<u8>>, [u8; 32])>, ()> {
    let [seeds, n, pid, ..] = c.args;
    let f = slices(c, seeds, n)?;
    if n > MAX_SEEDS {
        return Err(());
    }
    let Some(f) = f else { return Ok(None) };
    let Some(m) = c.mem else { return Ok(None) };
    let mut out = Vec::new();
    for (p, l) in f {
        if l > MAX_SEED_LEN || !slice_ok(c, p, l) {
            return Err(());
        }
        let Some(b) = m.bytes(p, l) else {
            return Ok(None);
        };
        out.push(b);
    }
    if c.fits(pid, 32).is_none() {
        return Err(());
    }
    Ok(m.bytes(pid, 32).map(|k| (out, k.try_into().unwrap())))
}

/// The address of `seeds` under `pid`, if off the curve.
fn derive(seeds: &[Vec<u8>], pid: &[u8; 32]) -> Option<[u8; 32]> {
    let s: Vec<&[u8]> = seeds.iter().map(|s| s.as_slice()).collect();
    Pubkey::create_program_address(&s, &Pubkey::new_from_array(*pid))
        .ok()
        .map(|a| a.to_bytes())
}

/// The bump `sol_try_find_program_address` finds (255 down to 1).
fn find(seeds: &[Vec<u8>], pid: &[u8; 32]) -> Option<u8> {
    (1..=255u8).rev().find(|b| {
        let mut s = seeds.to_vec();
        s.push(vec![*b]);
        derive(&s, pid).is_some()
    })
}

fn charges(c: &Call, _: &RunState) -> Option<Charges> {
    if c.h == CREATE {
        return Some(vec![("over-budget", COST)]);
    }
    let mut v = vec![("over-budget-base", COST)];
    if let Ok(i) = inputs(c) {
        let (seeds, pid) = i?;
        let retries = match find(&seeds, &pid) {
            Some(b) => 255 - b as usize,
            None => 255,
        };
        v.extend(std::iter::repeat_n(("over-budget-retry", COST), retries));
    }
    Some(v)
}

fn classify(c: &Call, _: &mut RunState) -> Vec<&'static str> {
    let mut out = Vec::new();
    let [seeds, n, pid, addr, bump] = c.args;
    let inp = inputs(c);
    match c.outcome {
        super::Outcome::Ok(r0) => {
            match (c.h, r0) {
                (CREATE, Some(0)) => out.push("ok"),
                (CREATE, Some(1)) => out.push("on-curve"),
                (_, Some(0)) => {
                    if let Ok(Some((s, p))) = &inp {
                        out.push(if find(s, p) == Some(255) {
                            "ok"
                        } else {
                            "bump-below-255"
                        });
                    }
                }
                (_, Some(1)) => out.push("no-bump"),
                _ => {}
            }
            if n == 0 {
                out.push("no-seeds");
            }
            if c.h == CREATE && n == MAX_SEEDS {
                out.push("max-seeds");
            }
            if let Ok(Some((s, _))) = &inp {
                if s.iter().any(|s| s.is_empty()) {
                    out.push("empty-seed");
                }
                if s.iter().any(|s| s.len() == 32) {
                    out.push("max-seed-len");
                }
            }
        }
        super::Outcome::Fail(k) => {
            let arr = slices(c, seeds, n);
            match k {
                ErrKind::Other if arr.is_ok() => out.push(if n > MAX_SEEDS {
                    "too-many-seeds"
                } else {
                    "seed-too-long"
                }),
                ErrKind::Unaligned => out.push("seeds-misaligned"),
                ErrKind::Overlap => out.push("overlap"),
                ErrKind::Access => {
                    if arr.is_err() {
                        out.push("seeds-oob");
                    } else if let Ok(Some(f)) = &arr {
                        if f.iter().any(|&(p, l)| !slice_ok(c, p, l)) {
                            out.push("seed-oob");
                        } else if c.fits(pid, 32).is_none() {
                            out.push("program-id-oob");
                        } else if c.h == FIND && read_only(c, bump) {
                            out.push("bump-read-only");
                        } else if c.h == FIND && c.fits(bump, 1).is_none() {
                            out.push("bump-oob");
                        } else if read_only(c, addr) {
                            out.push("address-read-only");
                        } else {
                            out.push("address-oob");
                        }
                    }
                }
                _ => {}
            }
        }
    }
    out
}

/// Does `a` lie in a read-only region?
pub fn read_only(c: &Call, a: u64) -> bool {
    super::region_of(c.spans, a).is_some_and(|r| !r.2 && a - r.0 < r.1)
}

/// Where the sweep puts the program id, the address and the bump.
const PID: u64 = MM_INPUT_START;
const ADDR: u64 = MM_INPUT_START + 32;
const BUMP: u64 = MM_HEAP_START + 8;

/// Random seeds: `n` of them, lengths up to 32.
fn rand_seeds(rng: &mut Rng, n: u64) -> Vec<Vec<u8>> {
    (0..n)
        .map(|_| {
            let any = rng.below(33);
            let l = rng.pick(&[0, 1, 5, 31, 32, any]);
            rng.bytes(l as usize)
        })
        .collect()
}

fn sweep(s: &mut SweepCtx, h: u32, class: &str) -> Result<(), String> {
    let budget = class == "exact-budget" || class.starts_with("over-budget");
    let c = if budget { "ok" } else { class };
    let n = match c {
        "no-seeds" => 0,
        "max-seeds" | "no-bump" => MAX_SEEDS,
        "too-many-seeds" => MAX_SEEDS + 1 + s.rng.below(4),
        _ => 1 + s.rng.below(4),
    };
    // search for seeds and a program id with the outcome the class needs
    let want = |seeds: &[Vec<u8>], pid: &[u8; 32]| -> bool {
        match (h, c, class) {
            (CREATE, "on-curve", _) => derive(seeds, pid).is_none(),
            (CREATE, _, _) => derive(seeds, pid).is_some(),
            (_, "bump-below-255", _) | (_, _, "over-budget-retry") => {
                find(seeds, pid).is_some_and(|b| b < 255)
            }
            (_, "ok", _) => find(seeds, pid) == Some(255),
            _ => true,
        }
    };
    let (mut seeds, mut pid);
    loop {
        pid = super::key(s.rng);
        seeds = rand_seeds(s.rng, n);
        match c {
            "empty-seed" => seeds[0].clear(),
            "max-seed-len" => seeds[0] = s.rng.bytes(32),
            _ => {}
        }
        if n > MAX_SEEDS || want(&seeds, &pid) {
            break;
        }
    }
    s.put(PID, &pid);
    // the seed data from `DATA` on (32 bytes apart), the array at `BUF`
    let mut sl: Vec<(u64, u64)> = Vec::new();
    for (i, seed) in seeds.iter().enumerate() {
        let at = DATA + 32 * i as u64;
        s.put(at, seed);
        sl.push((at, seed.len() as u64));
    }
    if c == "seed-too-long" {
        let i = s.rng.below(n) as usize;
        sl[i].1 = s.rng.pick(&[33, 34, 64, u64::MAX]);
    }
    if c == "seed-oob" {
        let i = s.rng.below(n) as usize;
        sl[i] = (HEAP_END - 4, 16);
    }
    let arr = array(&sl);
    let seeds_addr = match c {
        "seeds-oob" => HEAP_END - 8,
        "seeds-misaligned" => BUF + 1 + s.rng.below(7),
        _ => BUF,
    };
    if c != "seeds-oob" && !arr.is_empty() {
        s.put(seeds_addr, &arr);
    }
    let pid_addr = if c == "program-id-oob" {
        s.rng
            .pick(&[HEAP_END - 16, RO_START + 8, MM_INPUT_START + 0x1000])
    } else {
        PID
    };
    let addr = match c {
        "address-oob" => s
            .rng
            .pick(&[HEAP_END - 16, STACK_END - 16, MM_INPUT_START + 0x1000]),
        "address-read-only" => RO_START,
        _ => ADDR,
    };
    let bump = match c {
        "bump-oob" => s.rng.pick(&[HEAP_END, MM_INPUT_START + 0x1000]),
        "bump-read-only" => {
            let (r, o) = (s.rng.below(32), s.rng.below(16));
            s.rng.pick(&[RO_START + r, o])
        }
        "overlap" => ADDR + s.rng.below(32),
        _ => BUMP,
    };
    let args = [seeds_addr, n, pid_addr, addr, bump];
    if !budget {
        // a bump search may charge up to 256 * 1500
        s.cu = Some(1_400_000);
    }
    let charges = s.charges(h, args);
    s.call(h, args, class, charges)
}

/// A random PDA call: up to 4 seeds (sometimes 16 or 17, lengths up to 33)
/// at `scratch` over the frame below it, the program id there too or
/// anywhere, the outputs anywhere.
fn random(rng: &mut Rng, a: &mut Asm, lay: &Layout) {
    let h = rng.pick(&[CREATE, FIND]);
    let scratch = STACK_TOP_FRAME - 512;
    let n = match rng.below(10) {
        0 => rng.pick(&[16, 17]),
        _ => rng.below(5),
    };
    let mut sl = Vec::new();
    for i in 0..n {
        sl.push(match rng.below(8) {
            0 => (ptr(rng, lay, 8), rng.pick(&[0, 1, 32, 33])),
            _ => (
                scratch + 320 + rng.below(64),
                rng.pick(&[0, 1, 32, 33, i % 34]),
            ),
        });
    }
    let arr = array(&sl);
    if !arr.is_empty() {
        emit_bytes(a, scratch, &arr);
    }
    // the program id: random bytes near the seed data
    let pid = scratch + 288 + 8 * rng.below(4);
    emit_bytes(a, pid, &rng.bytes(32));
    let addr = if rng.chance(9, 10) {
        scratch
    } else {
        ptr(rng, lay, 16)
    };
    let count = if rng.chance(19, 20) { n } else { val64(rng) };
    let pid = if rng.chance(9, 10) {
        pid
    } else {
        ptr(rng, lay, 32)
    };
    let out = if rng.chance(1, 2) {
        scratch + 400 + rng.below(64)
    } else {
        ptr(rng, lay, 32)
    };
    let bump = if rng.chance(1, 2) {
        scratch + 480 + rng.below(32)
    } else {
        ptr(rng, lay, 1)
    };
    a.lddw(1, addr);
    a.lddw(2, count);
    a.lddw(3, pid);
    a.lddw(4, out);
    a.lddw(5, bump);
    a.syscall(h);
}
