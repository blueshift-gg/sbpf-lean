//! The logging syscalls (`Sbpf/Syscalls/Log.lean`): `sol_log_`,
//! `sol_log_64_`, `sol_log_pubkey`, `sol_log_compute_units_`,
//! `sol_log_data`. Their messages are compared byte for byte (`difftest`);
//! the classes make sure every path and the log collector's limit run.

use solana_sbpf::ebpf::{MM_INPUT_START, MM_STACK_START};

use super::{hash, log_replay, Call, Charges, ErrKind, Group, RunState, SweepCtx, HEAP_END};
use crate::generate::{ins, ptr, val64, Asm, Layout, Rng, STACK_TOP_FRAME};

pub const LOG: u32 = hash("sol_log_");
pub const LOG64: u32 = hash("sol_log_64_");
pub const LOG_PUBKEY: u32 = hash("sol_log_pubkey");
pub const LOG_CU: u32 = hash("sol_log_compute_units_");
pub const LOG_DATA: u32 = hash("sol_log_data");

pub const GROUP: Group = Group {
    syscalls: &[LOG, LOG64, LOG_PUBKEY, LOG_CU, LOG_DATA],
    classes,
    charges,
    classify,
    sweep,
    random: Some(random),
};

fn classes(h: u32) -> Vec<&'static str> {
    let mut c: Vec<&'static str> = match h {
        LOG => vec![
            "ok",
            "len-0",
            "multibyte",
            "long",
            "oob",
            "invalid-utf8",
            "truncates",
            "at-limit",
            "below-limit",
            "dropped",
            "unlimited",
        ],
        LOG64 => vec!["ok", "zero", "u64-max"],
        LOG_PUBKEY => vec!["ok", "leading-zeros", "oob"],
        LOG_CU => vec!["ok"],
        _ => {
            return vec![
                "ok",
                "no-fields",
                "empty-field",
                "many-fields",
                "fields-oob",
                "fields-misaligned",
                "fields-too-long",
                "field-oob",
                "exact-budget",
                "over-budget-base",
                "over-budget-fields",
                "over-budget-bytes",
            ]
        }
    };
    c.extend(["exact-budget", "over-budget"]);
    c
}

const ISIZE_MAX: u64 = i64::MAX as u64;

/// The `VmSlice<u8>`s of a `sol_log_data` call, if they translate
/// (`Err(())`: they do not; `Ok(None)`: memory unknown).
fn fields(c: &Call) -> Result<Option<Vec<(u64, u64)>>, ()> {
    let [addr, n, ..] = c.args;
    if n == 0 {
        return Ok(Some(Vec::new()));
    }
    let bytes = n.saturating_mul(16);
    if bytes > ISIZE_MAX {
        return Err(());
    }
    let Some(r) = c.fits(addr, bytes) else {
        return Err(());
    };
    if (addr - r.0) % 8 != 0 {
        return Err(());
    }
    let Some(m) = c.mem else { return Ok(None) };
    Ok(Some(
        (0..n)
            .map(|i| {
                (
                    m.u64(addr + 16 * i).unwrap(),
                    m.u64(addr + 16 * i + 8).unwrap(),
                )
            })
            .collect(),
    ))
}

fn charges(c: &Call, _: &RunState) -> Option<Charges> {
    Some(match c.h {
        LOG => vec![("over-budget", c.args[1].max(100))],
        LOG_DATA => {
            let mut v = vec![("over-budget-base", 100)];
            match fields(c) {
                Err(()) => {}
                Ok(None) => return None,
                Ok(Some(f)) => {
                    v.push(("over-budget-fields", 100u64.saturating_mul(f.len() as u64)));
                    v.push((
                        "over-budget-bytes",
                        f.iter().fold(0u64, |t, (_, l)| t.saturating_add(*l)),
                    ));
                }
            }
            v
        }
        _ => vec![("over-budget", 100)],
    })
}

fn base64_len(n: u64) -> u64 {
    n.div_ceil(3) * 4
}

/// The length of the message a successful call logs, when known.
fn message_len(c: &Call) -> Option<u64> {
    let [a1, a2, ..] = c.args;
    match c.h {
        LOG => Some(13 + a2),
        LOG64 => Some(
            13 + 8
                + c.args
                    .iter()
                    .map(|v| format!("{v:#x}").len() as u64)
                    .sum::<u64>(),
        ),
        LOG_PUBKEY => {
            let k: [u8; 32] = c.mem?.bytes(a1, 32)?.try_into().ok()?;
            Some(13 + solana_pubkey::Pubkey::new_from_array(k).to_string().len() as u64)
        }
        LOG_CU => Some(37 + c.cu?.checked_sub(100)?.to_string().len() as u64),
        _ => {
            let f = fields(c).ok()??;
            let enc: u64 = f.iter().map(|(_, l)| base64_len(*l)).sum();
            Some(14 + enc + (f.len() as u64).saturating_sub(1))
        }
    }
}

fn classify(c: &Call, st: &mut RunState) -> Vec<&'static str> {
    let mut out = Vec::new();
    let [a1, a2, ..] = c.args;
    if c.ok() {
        let r = log_replay(st, c.env, message_len(c));
        if c.h == LOG {
            match r {
                Some("at-limit") => out.extend(["at-limit", "truncates"]),
                Some("accepted") | None => {}
                Some(r) => out.push(r),
            }
        }
    }
    match c.h {
        LOG => {
            if c.ok() {
                out.push("ok");
                if a2 == 0 {
                    out.push("len-0");
                }
                if a2 > 100 {
                    out.push("long");
                }
                if c.mem
                    .and_then(|m| m.bytes(a1, a2.min(4096)))
                    .is_some_and(|b| b.iter().any(|x| *x >= 0x80))
                {
                    out.push("multibyte");
                }
            } else if c.failed(ErrKind::Access) {
                out.push("oob");
            } else if c.failed(ErrKind::InvalidString) {
                out.push("invalid-utf8");
            }
        }
        LOG64 => {
            if c.ok() {
                out.push("ok");
                if c.args.contains(&0) {
                    out.push("zero");
                }
                if c.args.contains(&u64::MAX) {
                    out.push("u64-max");
                }
            }
        }
        LOG_PUBKEY => {
            if c.ok() {
                out.push("ok");
                if c.mem.and_then(|m| m.byte(a1)) == Some(0) {
                    out.push("leading-zeros");
                }
            } else if c.failed(ErrKind::Access) {
                out.push("oob");
            }
        }
        LOG_CU => {
            if c.ok() {
                out.push("ok");
            }
        }
        _ => {
            let f = fields(c);
            if c.ok() {
                out.push("ok");
                if a2 == 0 {
                    out.push("no-fields");
                }
                if a2 >= 3 {
                    out.push("many-fields");
                }
                if let Ok(Some(f)) = &f {
                    if f.iter().any(|(_, l)| *l == 0) {
                        out.push("empty-field");
                    }
                }
            } else if c.failed(ErrKind::InvalidLength) && a2.saturating_mul(16) > ISIZE_MAX {
                out.push("fields-too-long");
            } else if c.failed(ErrKind::Unaligned) {
                out.push("fields-misaligned");
            } else if c.failed(ErrKind::Access) {
                out.push(if f.is_err() {
                    "fields-oob"
                } else {
                    "field-oob"
                });
            }
        }
    }
    out
}

/// Printable ASCII.
fn ascii(rng: &mut Rng, n: usize) -> Vec<u8> {
    (0..n).map(|_| 0x20 + rng.below(0x5f) as u8).collect()
}

/// A free stack area for the sweep's buffers (above the frame `r10` points
/// to; 16-aligned).
pub const BUF: u64 = MM_STACK_START + 4096 + 512;

fn sweep(s: &mut SweepCtx, h: u32, class: &str) -> Result<(), String> {
    let budget = class == "exact-budget" || class.starts_with("over-budget");
    let c = if budget { "ok" } else { class };
    let bogus = s.rng.pick(&[0u64, 0xdead, u64::MAX]);
    let mut args = [0u64; 5];
    match (h, c) {
        (LOG, "ok" | "unlimited" | "truncates" | "at-limit" | "below-limit" | "dropped") => {
            let n = 1 + s.rng.below(40) as usize;
            let msg = ascii(s.rng, n);
            s.put(MM_INPUT_START, &msg);
            args[..2].copy_from_slice(&[MM_INPUT_START, n as u64]);
            match c {
                "unlimited" => s.env.log_limit = None,
                "truncates" => s.env.log_limit = Some(13 + s.rng.below(n as u64 + 1)),
                "at-limit" => s.env.log_limit = Some(13 + n as u64),
                "below-limit" => s.env.log_limit = Some(14 + n as u64),
                "dropped" => {
                    // the first call truncates, the second is dropped
                    s.env.log_limit = Some(13 + n as u64);
                    s.asm.lddw(1, MM_INPUT_START);
                    s.asm.lddw(2, n as u64);
                    s.asm.syscall(LOG);
                    s.spent += 100;
                }
                _ => {}
            }
        }
        (LOG, "len-0") => args[..2].copy_from_slice(&[bogus, 0]),
        (LOG, "multibyte") => {
            let msg = "h\u{e9}llo \u{20ac} \u{1f600}".as_bytes();
            s.put(MM_INPUT_START, msg);
            args[..2].copy_from_slice(&[MM_INPUT_START, msg.len() as u64]);
        }
        (LOG, "long") => {
            let n = 101 + s.rng.below(300) as usize;
            let msg = ascii(s.rng, n);
            s.put(BUF, &msg);
            args[..2].copy_from_slice(&[BUF, n as u64]);
        }
        (LOG, "oob") => args[..2].copy_from_slice(&[HEAP_END - 4, 16]),
        (LOG, "invalid-utf8") => {
            let bad: &[&[u8]] = &[
                &[0xff],
                &[b'a', 0xc0, 0x80],
                &[0xed, 0xa0, 0x80],
                &[0xe2, 0x82],
            ];
            let b = s.rng.pick(bad);
            s.put(MM_INPUT_START, b);
            args[..2].copy_from_slice(&[MM_INPUT_START, b.len() as u64]);
        }
        (LOG64, "ok" | "zero" | "u64-max") => {
            for a in args.iter_mut() {
                *a = val64(s.rng);
            }
            let k = s.rng.below(5) as usize;
            match c {
                "zero" => args[k] = 0,
                "u64-max" => args[k] = u64::MAX,
                _ => {}
            }
        }
        (LOG_PUBKEY, "ok" | "leading-zeros") => {
            let mut k = super::key(s.rng);
            if c == "leading-zeros" {
                let z = 1 + s.rng.below(32) as usize;
                k[..z].fill(0);
            }
            s.put(MM_INPUT_START + 8, &k);
            args[0] = MM_INPUT_START + 8;
        }
        (LOG_PUBKEY, "oob") => args[0] = s.rng.pick(&[HEAP_END - 16, 0, MM_INPUT_START + 48]),
        (LOG_CU, "ok") => {}
        (LOG_DATA, _) => return sweep_data(s, c, class),
        (_, c) => {
            return Err(format!(
                "no constructor for {} {c}",
                super::name(h).unwrap_or("?")
            ))
        }
    }
    let charges = s.charges(h, args);
    s.call(h, args, class, charges)
}

fn sweep_data(s: &mut SweepCtx, c: &str, class: &str) -> Result<(), String> {
    let n: u64 = match (c, class) {
        ("no-fields", _) => 0,
        ("many-fields", _) => 3 + s.rng.below(3),
        ("empty-field" | "field-oob", _) => 1 + s.rng.below(3),
        (_, "over-budget-fields" | "over-budget-bytes") => 1 + s.rng.below(3),
        _ => s.rng.below(4),
    };
    let mut slices = Vec::new();
    let mut at = MM_INPUT_START;
    for i in 0..n {
        let len = if c == "empty-field" && i == 0 {
            0
        } else if class == "over-budget-bytes" {
            1 + s.rng.below(12)
        } else {
            s.rng.below(13)
        };
        let ptr = if c == "field-oob" && i + 1 == n.max(1) {
            HEAP_END - 4
        } else {
            at
        };
        let len = if c == "field-oob" && i + 1 == n.max(1) {
            16
        } else {
            len
        };
        if ptr == at {
            let data = s.rng.bytes(len as usize);
            s.put(at, &data);
            at += len;
        }
        slices.push((ptr, len));
    }
    if c == "field-oob" && n == 0 {
        slices.push((HEAP_END - 4, 16));
    }
    let array: Vec<u8> = slices
        .iter()
        .flat_map(|(p, l)| [p.to_le_bytes(), l.to_le_bytes()].concat())
        .collect();
    let (addr, count) = match c {
        "fields-oob" => (HEAP_END - 8, 2),
        "fields-too-long" => (BUF, s.rng.pick(&[1u64 << 59, 1 << 60, u64::MAX])),
        "fields-misaligned" => {
            let a = BUF + 1 + s.rng.below(7);
            s.put(a, &array);
            (a, slices.len() as u64)
        }
        _ => {
            s.put(BUF, &array);
            (BUF, slices.len() as u64)
        }
    };
    if c == "fields-misaligned" && count == 0 {
        // a misaligned empty array is never translated
        s.put(BUF + 1, &[0; 16]);
        return s.call(LOG_DATA, [BUF + 1, 1, 0, 0, 0], class, None);
    }
    let args = [addr, count, 0, 0, 0];
    let charges = s.charges(LOG_DATA, args);
    s.call(LOG_DATA, args, class, charges)
}

/// Emit stores of `bytes` (a multiple of 8 long) at `addr`.
fn emit_bytes(a: &mut Asm, addr: u64, bytes: &[u8]) {
    a.lddw(9, addr);
    for (k, w) in bytes.chunks(8).enumerate() {
        a.lddw(0, u64::from_le_bytes(w.try_into().unwrap()));
        a.i(ins(0x7b, 9, 0, 8 * k as i16, 0));
    }
}

/// A random logging call.
fn random(rng: &mut Rng, a: &mut Asm, lay: &Layout) {
    // A scratch area in the entry frame.
    let scratch = STACK_TOP_FRAME - 256;
    match rng.below(6) {
        0 | 1 => {
            let (addr, n) = if rng.chance(1, 2) {
                let n = 8 * (1 + rng.below(4));
                let mut b = ascii(rng, n as usize);
                if rng.chance(1, 4) {
                    b[rng.below(n) as usize] = 0x80 | rng.below(0x80) as u8;
                }
                emit_bytes(a, scratch, &b);
                (scratch, rng.below(n + 1))
            } else {
                let n = rng.pick(&[0, 1, 5, 64, 101, 4096]);
                (ptr(rng, lay, n.min(64)), n)
            };
            a.lddw(1, addr);
            a.lddw(2, n);
            a.syscall(LOG);
        }
        2 => {
            for r in 1..=5 {
                a.lddw(r, val64(rng));
            }
            a.syscall(LOG64);
        }
        3 => {
            a.lddw(1, ptr(rng, lay, 32));
            a.syscall(LOG_PUBKEY);
        }
        4 => a.syscall(LOG_CU),
        _ => {
            // `n` slices at `scratch` over `scratch + 128` or anywhere.
            let n = rng.below(4);
            let mut array = Vec::new();
            for _ in 0..n {
                let (p, l) = if rng.chance(2, 3) {
                    (scratch + 128 + rng.below(32), rng.below(32))
                } else {
                    (ptr(rng, lay, 8), rng.pick(&[0, 1, 8, 300]))
                };
                array.extend(p.to_le_bytes());
                array.extend(l.to_le_bytes());
            }
            if !array.is_empty() {
                emit_bytes(a, scratch, &array);
            }
            let addr = if rng.chance(4, 5) {
                scratch
            } else {
                ptr(rng, lay, 16)
            };
            a.lddw(1, addr);
            a.lddw(2, if rng.chance(9, 10) { n } else { val64(rng) });
            a.syscall(LOG_DATA);
        }
    }
}
