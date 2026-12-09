//! The hash (group B) syscalls (`Sbpf/Syscalls/Hash.lean`): `sol_sha256`,
//! `sol_keccak256`, `sol_blake3`, `sol_sha512` (`SyscallHash<H>`). The model
//! computes the digests itself; the difftest compares the written bytes, the
//! staged charges (base, then one charge per slice) and the log of the
//! too-many-slices failure. The group needs no environment.

use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use solana_sbpf::ebpf::{MM_HEAP_START, MM_INPUT_START, MM_STACK_START};

use super::{hash, Call, Charges, ErrKind, Group, RunState, SweepCtx, HEAP_END, RO_START};
use crate::{
    generate::{ins, ptr, val64, Asm, Layout, Rng, STACK_TOP_FRAME},
    vm::Ctx2,
};

/// The group's part of a case's environment (`Sbpf.HashEnv`): none.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct HashEnv {}

impl HashEnv {
    pub fn is_default(&self) -> bool {
        *self == Self::default()
    }
}

/// Configure the `InvokeContext` for `env` (nothing to do).
pub fn configure(_ic: &mut Ctx2, _env: &HashEnv) -> Result<(), String> {
    Ok(())
}

/// The model's `env.hash` object.
pub fn model_env(_env: &HashEnv) -> Value {
    json!({})
}

pub const SHA256: u32 = hash("sol_sha256");
pub const KECCAK256: u32 = hash("sol_keccak256");
pub const BLAKE3: u32 = hash("sol_blake3");
pub const SHA512: u32 = hash("sol_sha512");

pub const GROUP: Group = Group {
    syscalls: &[SHA256, KECCAK256, BLAKE3, SHA512],
    classes,
    charges,
    classify,
    sweep,
    random: Some(random),
};

/// `sha256_max_slices`.
pub const MAX_SLICES: u64 = 20_000;
const BASE: u64 = 85;
const ISIZE_MAX: u64 = i64::MAX as u64;

/// The digest length.
pub fn out_len(h: u32) -> u64 {
    if h == SHA512 {
        64
    } else {
        32
    }
}

fn classes(_: u32) -> Vec<&'static str> {
    vec![
        "ok",
        "no-slices",
        "empty-slice",
        "many-slices",
        "long",
        "in-place",
        "too-many-slices",
        "result-oob",
        "result-read-only",
        "slices-oob",
        "slices-misaligned",
        "slice-oob",
        "exact-budget",
        "over-budget-base",
        "over-budget-slice",
    ]
}

/// The `n` `VmSlice<u8>`s at `addr`, if the array translates (16 bytes
/// each, align 8; an empty array is never translated). `Err(())`: it does
/// not; `Ok(None)`: memory unknown.
pub(super) fn slices(c: &Call, addr: u64, n: u64) -> Result<Option<Vec<(u64, u64)>>, ()> {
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
    Ok((0..n)
        .map(|i| Some((m.u64(addr + 16 * i)?, m.u64(addr + 16 * i + 8)?)))
        .collect())
}

/// Does a `u8` slice `(p, l)` translate (an empty one always does)?
pub fn slice_ok(c: &Call, p: u64, l: u64) -> bool {
    l == 0 || c.fits(p, l).is_some()
}

fn charges(c: &Call, _: &RunState) -> Option<Charges> {
    let [vals, n, res, ..] = c.args;
    if n > MAX_SLICES {
        return Some(Vec::new());
    }
    let mut v = vec![("over-budget-base", BASE)];
    if !c.writable(res, out_len(c.h)) {
        return Some(v);
    }
    let Ok(f) = slices(c, vals, n) else {
        return Some(v);
    };
    for (p, l) in f? {
        if !slice_ok(c, p, l) {
            break;
        }
        v.push(("over-budget-slice", 10u64.max(l / 2)));
    }
    Some(v)
}

fn classify(c: &Call, _: &mut RunState) -> Vec<&'static str> {
    let mut out = Vec::new();
    let [vals, n, res, ..] = c.args;
    let len = out_len(c.h);
    let f = slices(c, vals, n);
    if c.ok() {
        out.push("ok");
        if n == 0 {
            out.push("no-slices");
        }
        if n >= 3 {
            out.push("many-slices");
        }
        if let Ok(Some(f)) = &f {
            if f.iter().any(|(_, l)| *l == 0) {
                out.push("empty-slice");
            }
            if f.iter().map(|(_, l)| *l).sum::<u64>() > 2048 {
                out.push("long");
            }
            if f.iter()
                .any(|&(p, l)| l > 0 && p < res + len && res < p + l)
            {
                out.push("in-place");
            }
        }
    } else if n > MAX_SLICES && c.failed(ErrKind::Other) {
        out.push("too-many-slices");
    } else if c.failed(ErrKind::Access) {
        if super::pda::read_only(c, res) {
            out.push("result-read-only");
        } else if c.fits(res, len).is_none() {
            out.push("result-oob");
        } else if f.is_err() {
            out.push("slices-oob");
        } else {
            out.push("slice-oob");
        }
    } else if c.failed(ErrKind::Unaligned) && c.writable(res, len) {
        out.push("slices-misaligned");
    }
    out
}

/// A free stack area for the sweep's buffers (above the frame `r10` points
/// to; 16-aligned): the slice array at `BUF`, the data from `DATA` on.
pub const BUF: u64 = MM_STACK_START + 4096 + 512;
pub const DATA: u64 = BUF + 512;
/// The end of the sweep's stack.
pub const STACK_END: u64 = MM_STACK_START + 8192;

/// Lay out `slices` (`(ptr, len)`) as a `VmSlice<u8>` array.
pub fn array(slices: &[(u64, u64)]) -> Vec<u8> {
    slices
        .iter()
        .flat_map(|(p, l)| [p.to_le_bytes(), l.to_le_bytes()].concat())
        .collect()
}

fn sweep(s: &mut SweepCtx, h: u32, class: &str) -> Result<(), String> {
    let budget = class == "exact-budget" || class.starts_with("over-budget");
    let c = if budget { "ok" } else { class };
    let len = out_len(h);
    let n: u64 = match (c, class) {
        ("no-slices", _) => 0,
        ("many-slices", _) => 3 + s.rng.below(3),
        ("long", _) => 2 + s.rng.below(3),
        (_, "over-budget-slice") => 1 + s.rng.below(3),
        ("empty-slice" | "in-place" | "slice-oob" | "slices-misaligned" | "slices-oob", _) => {
            1 + s.rng.below(3)
        }
        _ => s.rng.below(4),
    };
    // the data: one buffer every slice points into (a slice may repeat it)
    let data_len = if c == "long" {
        1100 + s.rng.below(500)
    } else {
        64 + s.rng.below(200)
    };
    let data = s.rng.bytes(data_len as usize);
    s.put(DATA, &data);
    let mut sl = Vec::new();
    for i in 0..n {
        let (p, l) = if c == "long" {
            (DATA, data_len - s.rng.below(64))
        } else if c == "empty-slice" && i == 0 {
            (s.rng.pick(&[0, DATA, 0xdead]), 0)
        } else if c == "slice-oob" && i + 1 == n {
            (HEAP_END - 4, 16)
        } else if class == "over-budget-slice" {
            let o = s.rng.below(32);
            (DATA + o, 1 + s.rng.below(data_len - o))
        } else {
            let o = s.rng.below(data_len);
            (DATA + o, s.rng.below(data_len - o + 1))
        };
        sl.push((p, l));
    }
    let res = match c {
        "in-place" => sl[0].0,
        "result-oob" => s
            .rng
            .pick(&[HEAP_END - 8, MM_INPUT_START + 0x1000, STACK_END - 4]),
        "result-read-only" => s.rng.pick(&[RO_START, 0, RO_START + 8]),
        _ => s.rng.pick(&[MM_INPUT_START, MM_HEAP_START, BUF - 128]),
    };
    if c == "in-place" {
        // make the first slice cover the result
        sl[0].1 = sl[0].1.max(len);
    }
    let arr = array(&sl);
    let (addr, count) = match c {
        "too-many-slices" => (
            BUF,
            s.rng
                .pick(&[MAX_SLICES + 1, MAX_SLICES + 2, 1 << 40, u64::MAX]),
        ),
        "slices-oob" => (HEAP_END - 8, n.max(2)),
        "slices-misaligned" => {
            let a = BUF + 1 + s.rng.below(7);
            s.put(a, &arr);
            (a, n)
        }
        _ => {
            if !arr.is_empty() {
                s.put(BUF, &arr);
            }
            (BUF, n)
        }
    };
    let args = [addr, count, res, 0, 0];
    let charges = s.charges(h, args);
    s.call(h, args, class, charges)
}

/// Emit stores of `bytes` (a multiple of 8 long) at `addr`.
pub fn emit_bytes(a: &mut Asm, addr: u64, bytes: &[u8]) {
    a.lddw(9, addr);
    for (k, w) in bytes.chunks(8).enumerate() {
        a.lddw(0, u64::from_le_bytes(w.try_into().unwrap()));
        a.i(ins(0x7b, 9, 0, 8 * k as i16, 0));
    }
}

/// A random hash call: up to 4 slices at `scratch` over the frame below it,
/// anywhere, or long ones over the stack.
fn random(rng: &mut Rng, a: &mut Asm, lay: &Layout) {
    let h = rng.pick(&[SHA256, KECCAK256, BLAKE3, SHA512]);
    let scratch = STACK_TOP_FRAME - 256;
    let n = rng.below(5);
    let mut arr = Vec::new();
    for _ in 0..n {
        let (p, l) = match rng.below(6) {
            0..=2 => (scratch + 128 + rng.below(64), rng.below(64)),
            3 => (
                MM_STACK_START + rng.below(256),
                rng.pick(&[135, 136, 137, 1024, 1025, 3000]),
            ),
            4 => (MM_STACK_START, rng.below(4000)),
            _ => (ptr(rng, lay, 8), rng.pick(&[0, 1, 8, 64, 300])),
        };
        arr.extend(p.to_le_bytes());
        arr.extend(l.to_le_bytes());
    }
    if !arr.is_empty() {
        emit_bytes(a, scratch, &arr);
    }
    let addr = if rng.chance(9, 10) {
        scratch
    } else {
        ptr(rng, lay, 16)
    };
    let count = match rng.below(20) {
        0 => rng.pick(&[MAX_SLICES + 1, u64::MAX]),
        1 => val64(rng),
        _ => n,
    };
    let res = if rng.chance(1, 2) {
        scratch + 128 + rng.below(64)
    } else {
        ptr(rng, lay, out_len(h))
    };
    a.lddw(1, addr);
    a.lddw(2, count);
    a.lddw(3, res);
    a.syscall(h);
}
