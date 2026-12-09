//! The sysvar and epoch-stake syscalls (`Sbpf/Syscalls/Sysvar.lean`): the
//! typed getters `sol_get_{clock,epoch_schedule,rent,epoch_rewards}_sysvar`
//! and `sol_get_last_restart_slot`, `sol_get_sysvar`, `sol_get_epoch_stake`.

use solana_sbpf::ebpf::{MM_INPUT_START, MM_STACK_START};
use solana_sdk_ids::sysvar;

use super::{hash, Call, Charges, ErrKind, Group, RunState, SweepCtx, HEAP_END, RO_START};
use crate::{
    env::{self, Hex},
    generate::{ptr, val64, Asm, Layout, Rng, STACK_TOP_FRAME},
};

pub const CLOCK: u32 = hash("sol_get_clock_sysvar");
pub const EPOCH_SCHEDULE: u32 = hash("sol_get_epoch_schedule_sysvar");
pub const RENT: u32 = hash("sol_get_rent_sysvar");
pub const LAST_RESTART: u32 = hash("sol_get_last_restart_slot");
pub const EPOCH_REWARDS: u32 = hash("sol_get_epoch_rewards_sysvar");
pub const GET_SYSVAR: u32 = hash("sol_get_sysvar");
pub const EPOCH_STAKE: u32 = hash("sol_get_epoch_stake");

pub const GROUP: Group = Group {
    syscalls: &[
        CLOCK,
        EPOCH_SCHEDULE,
        RENT,
        LAST_RESTART,
        EPOCH_REWARDS,
        GET_SYSVAR,
        EPOCH_STAKE,
    ],
    classes,
    charges,
    classify,
    sweep,
    random: Some(random),
};

/// A typed getter: the sysvar (`env::SYSVARS` name), the in-memory size
/// and alignment of its type.
fn typed(h: u32) -> Option<(&'static str, u64, u64)> {
    Some(match h {
        CLOCK => ("clock", 40, 8),
        EPOCH_SCHEDULE => ("epoch_schedule", 40, 8),
        RENT => ("rent", 24, 8),
        LAST_RESTART => ("last_restart_slot", 8, 8),
        EPOCH_REWARDS => ("epoch_rewards", 96, 16),
        _ => return None,
    })
}

/// The sysvar ids `sol_get_sysvar` knows, by `env::SYSVARS` name.
fn ids() -> Vec<(&'static str, [u8; 32])> {
    vec![
        ("clock", sysvar::clock::ID.to_bytes()),
        ("epoch_schedule", sysvar::epoch_schedule::ID.to_bytes()),
        ("epoch_rewards", sysvar::epoch_rewards::ID.to_bytes()),
        ("rent", sysvar::rent::ID.to_bytes()),
        ("slot_hashes", sysvar::slot_hashes::ID.to_bytes()),
        ("stake_history", sysvar::stake_history::ID.to_bytes()),
        (
            "last_restart_slot",
            sysvar::last_restart_slot::ID.to_bytes(),
        ),
    ]
}

fn classes(h: u32) -> Vec<&'static str> {
    let mut c: Vec<&'static str> = match h {
        GET_SYSVAR => vec![
            "ok",
            "len-0",
            "to-end",
            "absent",
            "unknown-id",
            "out-of-range",
            "raw-only",
            "input-region",
            "dst-oob",
            "dst-read-only",
            "id-oob",
            "offset-overflow",
        ],
        EPOCH_STAKE => vec!["total", "vote", "unknown-vote", "oob"],
        _ => vec![
            "ok",
            "absent",
            "input-region",
            "oob",
            "read-only",
            "misaligned",
        ],
    };
    c.extend(["exact-budget", "over-budget"]);
    c
}

fn charges(c: &Call, _: &RunState) -> Option<Charges> {
    let [a1, _, _, a4, _] = c.args;
    Some(vec![(
        "over-budget",
        match c.h {
            GET_SYSVAR => 100 + (a4 / 250).max(10),
            EPOCH_STAKE => {
                if a1 == 0 {
                    100
                } else {
                    110
                }
            }
            h => 100 + typed(h).unwrap().1,
        },
    )])
}

fn classify(c: &Call, _: &mut RunState) -> Vec<&'static str> {
    let mut out = Vec::new();
    let [a1, a2, _, a4, _] = c.args;
    match c.h {
        GET_SYSVAR => {
            let id = c.mem.and_then(|m| m.bytes(a1, 32));
            let known = id
                .as_ref()
                .and_then(|id| ids().into_iter().find(|(_, k)| k[..] == id[..]));
            match c.r0() {
                Some(0) => {
                    out.push("ok");
                    if a4 == 0 {
                        out.push("len-0");
                    }
                    if matches!(known, Some(("slot_hashes" | "stake_history", _))) {
                        out.push("raw-only");
                    }
                    let data_len = known
                        .and_then(|(n, _)| c.env.sysvars.get(n))
                        .map(|d| d.0.len() as u64);
                    if data_len == Some(c.args[2].saturating_add(a4)) {
                        out.push("to-end");
                    }
                }
                Some(1) => out.push("out-of-range"),
                Some(2) if id.is_some() => out.push(if known.is_some() {
                    "absent"
                } else {
                    "unknown-id"
                }),
                _ => {}
            }
            if c.failed(ErrKind::InvalidPointer) {
                out.push("input-region");
            } else if c.failed(ErrKind::ArithmeticOverflow) {
                out.push("offset-overflow");
            } else if c.failed(ErrKind::Access) {
                out.push(if a4 > 0 && c.fits(a2, a4).is_none() {
                    "dst-oob"
                } else if a4 > 0 && !c.writable(a2, a4) {
                    "dst-read-only"
                } else {
                    "id-oob"
                });
            }
        }
        EPOCH_STAKE => {
            if c.ok() {
                if a1 == 0 {
                    out.push("total");
                } else if let Some(k) = c.mem.and_then(|m| m.bytes(a1, 32)) {
                    out.push(if c.env.vote_stakes.iter().any(|(v, _)| v[..] == k[..]) {
                        "vote"
                    } else {
                        "unknown-vote"
                    });
                }
            } else if c.failed(ErrKind::Access) {
                out.push("oob");
            }
        }
        h => {
            let (_, size, _) = typed(h).unwrap();
            if c.ok() {
                out.push("ok");
            } else if c.failed(ErrKind::UnsupportedSysvar) {
                out.push("absent");
            } else if c.failed(ErrKind::InvalidPointer) {
                out.push("input-region");
            } else if c.failed(ErrKind::Unaligned) {
                out.push("misaligned");
            } else if c.failed(ErrKind::Access) {
                out.push(if c.fits(a1, size).is_some_and(|r| !r.2) {
                    "read-only"
                } else {
                    "oob"
                });
            }
        }
    }
    out
}

/// A free stack area for the sweep's buffers (16-aligned).
const BUF: u64 = MM_STACK_START + 4096 + 1024;

fn sweep(s: &mut SweepCtx, h: u32, class: &str) -> Result<(), String> {
    let budget = class == "exact-budget" || class.starts_with("over-budget");
    let c = if budget { "ok" } else { class };
    let args = match h {
        GET_SYSVAR => sweep_get_sysvar(s, c)?,
        EPOCH_STAKE => {
            let k = super::key(s.rng);
            let other = super::key(s.rng);
            s.env.vote_stakes = vec![(other, val64(s.rng)), (k, 1 + s.rng.below(1 << 40))];
            s.env.epoch_stake = val64(s.rng);
            s.put(MM_INPUT_START, &k);
            match c {
                "ok" | "total" => [0, 0, 0, 0, 0],
                "vote" => [MM_INPUT_START, 0, 0, 0, 0],
                "unknown-vote" => {
                    let u = super::key(s.rng);
                    s.put(MM_INPUT_START, &u);
                    [MM_INPUT_START, 0, 0, 0, 0]
                }
                _ => [
                    s.rng.pick(&[HEAP_END - 16, MM_INPUT_START + 48]),
                    0,
                    0,
                    0,
                    0,
                ],
            }
        }
        _ => {
            let (name, size, align) = typed(h).unwrap();
            if c != "absent" {
                let d = env::sysvar_data(s.rng, name);
                s.env.sysvars.insert(name.to_string(), Hex(d));
            }
            // other sysvars too, sometimes
            for n in env::SYSVARS {
                if *n != name && s.rng.chance(1, 2) {
                    let d = env::sysvar_data(s.rng, n);
                    s.env.sysvars.insert(n.to_string(), Hex(d));
                }
            }
            let dst = match c {
                "input-region" => MM_INPUT_START + 16 * s.rng.below(2),
                "oob" => s.rng.pick(&[super::HEAP_END - 4, MM_STACK_START - 16]),
                "read-only" => {
                    let mut ro = s.rodata.clone();
                    ro.resize(128, 0);
                    s.rodata = ro;
                    16 * s.rng.below((128 - size) / 16 + 1)
                }
                "misaligned" => BUF + 1 + s.rng.below(align - 1),
                _ => BUF,
            };
            [dst, 0, 0, 0, 0]
        }
    };
    let charges = s.charges(h, args);
    s.call(h, args, class, charges)
}

fn sweep_get_sysvar(s: &mut SweepCtx, c: &str) -> Result<[u64; 5], String> {
    let mut names: Vec<&str> = env::SYSVARS.to_vec();
    if c == "raw-only" {
        names = vec!["slot_hashes", "stake_history"];
    }
    let name = s.rng.pick(&names);
    for n in env::SYSVARS {
        if (*n == name && c != "absent") || (*n != name && s.rng.chance(1, 2)) {
            let d = env::sysvar_data(s.rng, n);
            s.env.sysvars.insert(n.to_string(), Hex(d));
        }
    }
    let ids = ids();
    let id = if c == "unknown-id" {
        super::key(s.rng)
    } else {
        ids.iter().find(|(n, _)| *n == name).unwrap().1
    };
    s.put(MM_INPUT_START, &id);
    let data_len = s.env.sysvars.get(name).map_or(0, |d| d.0.len() as u64);
    let (mut off, mut len) = if data_len > 0 {
        let off = s.rng.below(data_len);
        (off, s.rng.below(data_len - off + 1))
    } else {
        (0, s.rng.below(16))
    };
    let mut dst = BUF;
    let mut id_at = MM_INPUT_START;
    match c {
        "len-0" => len = 0,
        "to-end" => len = data_len - off,
        "out-of-range" => {
            len = 1 + s.rng.below(16);
            off = data_len.saturating_sub(len) + 1 + s.rng.below(8);
        }
        "input-region" => dst = MM_INPUT_START + 32,
        "dst-oob" => {
            dst = HEAP_END - 1;
            len = len.max(2);
        }
        "dst-read-only" => {
            dst = 0;
            len = len.clamp(1, 16);
        }
        "id-oob" => id_at = s.rng.pick(&[HEAP_END - 16, RO_START + 8]),
        "offset-overflow" => {
            len = 1 + s.rng.below(8);
            off = u64::MAX - s.rng.below(len);
        }
        _ => {}
    }
    Ok([id_at, dst, off, len, 0])
}

/// Store the 32 bytes `k` at `addr` (`lddw`/`stxdw`).
fn emit_key(a: &mut Asm, addr: u64, k: &[u8; 32]) {
    a.lddw(9, addr);
    for (i, w) in k.chunks(8).enumerate() {
        a.lddw(0, u64::from_le_bytes(w.try_into().unwrap()));
        a.i(crate::generate::ins(0x7b, 9, 0, 8 * i as i16, 0));
    }
}

/// A random sysvar or epoch-stake call.
fn random(rng: &mut Rng, a: &mut Asm, lay: &Layout) {
    // an area in the entry frame, 16-aligned
    let scratch = STACK_TOP_FRAME - 512;
    match rng.below(4) {
        0 | 1 => {
            let h = rng.pick(&[CLOCK, EPOCH_SCHEDULE, RENT, LAST_RESTART, EPOCH_REWARDS]);
            let dst = match rng.below(4) {
                0 => ptr(rng, lay, 16),
                1 => scratch + rng.below(16),
                _ => scratch,
            };
            a.lddw(1, dst);
            a.syscall(h);
        }
        2 => {
            let ids = ids();
            let id = if rng.chance(5, 6) {
                ids[rng.below(ids.len() as u64) as usize].1
            } else {
                super::key(rng)
            };
            emit_key(a, scratch - 64, &id);
            a.lddw(
                1,
                if rng.chance(9, 10) {
                    scratch - 64
                } else {
                    ptr(rng, lay, 32)
                },
            );
            a.lddw(
                2,
                if rng.chance(4, 5) {
                    scratch
                } else {
                    ptr(rng, lay, 8)
                },
            );
            a.lddw(3, rng.pick(&[0, 1, 8, 40, u64::MAX]));
            a.lddw(4, rng.pick(&[0, 1, 8, 17, 40, 81, 200, 4096]));
            a.syscall(GET_SYSVAR);
        }
        _ => {
            let k = super::key(rng);
            if rng.chance(1, 2) {
                emit_key(a, scratch - 64, &k);
            }
            a.lddw(
                1,
                match rng.below(3) {
                    0 => 0,
                    1 => scratch - 64,
                    _ => ptr(rng, lay, 32),
                },
            );
            a.syscall(EPOCH_STAKE);
        }
    }
}
