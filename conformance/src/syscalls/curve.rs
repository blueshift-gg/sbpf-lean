//! The curve and big-integer (group C) syscalls (`Sbpf/Syscalls/Curve.lean`):
//! `sol_secp256k1_recover`, `sol_curve_validate_point`, `sol_curve_group_op`,
//! `sol_curve_multiscalar_mul`, `sol_curve_decompress`,
//! `sol_curve_pairing_map`, `sol_alt_bn128_group_op`,
//! `sol_alt_bn128_compression`, `sol_big_mod_exp`, `sol_poseidon`.
//!
//! The model computes everything itself: big-integer exponentiation,
//! Curve25519, secp256k1, bn254 (incl. the pairing), BLS12-381 and Poseidon
//! (`Sbpf/Syscalls/Curve/*.lean`). A case's environment therefore needs
//! nothing of its own (`CurveEnv` is empty); the crates the syscalls run are
//! used here only to build valid inputs.
//!
//! The classes name, per syscall, each curve / operation / byte order with
//! its result (`-ok`: `r0 = 0`, `-invalid`: `r0 = 1`), the unknown ids, each
//! translation that can fail (`<role>-oob`, `-read-only`, `-misaligned`, in
//! the order the syscall translates), each length error, and the budget
//! classes.

use std::{
    collections::BTreeSet,
    sync::{Mutex, OnceLock},
};

use num_bigint::BigUint;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use solana_bls12_381_syscall as bls;
use solana_bn254::{
    compression::prelude as bnc,
    versioned::{self as bnv, Endianness as BnEndianness},
};
use solana_curve25519::{edwards, ristretto, scalar::PodScalar};
use solana_sbpf::ebpf::MM_STACK_START;

use super::{hash, Call, Charges, ErrKind, Group, Mem, RunState, SweepCtx, HEAP_END};
use crate::{
    difftest::hexser,
    generate::{ins, ptr, Asm, Layout, Rng, STACK_TOP_FRAME},
    vm::Ctx2,
};

/// The group's part of a case's environment (`Sbpf.CurveEnv`): nothing (see
/// the module doc).
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct CurveEnv {}

impl CurveEnv {
    pub fn is_default(&self) -> bool {
        *self == Self::default()
    }
}

/// Configure the `InvokeContext` for `env` (nothing to configure).
pub fn configure(_ic: &mut Ctx2, _env: &CurveEnv) -> Result<(), String> {
    Ok(())
}

/// The model's `env.curve` object (empty).
pub fn model_env(_env: &CurveEnv) -> Value {
    json!({})
}

fn arr<const N: usize>(b: &[u8]) -> Option<[u8; N]> {
    b.try_into().ok()
}

/* ------------------------------------------------------------------------ */
/* Syscalls, ids, costs.                                                    */
/* ------------------------------------------------------------------------ */

pub const SECP: u32 = hash("sol_secp256k1_recover");
pub const VALIDATE: u32 = hash("sol_curve_validate_point");
pub const GROUP_OP: u32 = hash("sol_curve_group_op");
pub const MSM: u32 = hash("sol_curve_multiscalar_mul");
pub const DECOMPRESS: u32 = hash("sol_curve_decompress");
pub const PAIRING_MAP: u32 = hash("sol_curve_pairing_map");
pub const BN_GROUP: u32 = hash("sol_alt_bn128_group_op");
pub const BN_COMP: u32 = hash("sol_alt_bn128_compression");
pub const MODEXP: u32 = hash("sol_big_mod_exp");
pub const POSEIDON: u32 = hash("sol_poseidon");

pub const GROUP: Group = Group {
    syscalls: &[
        SECP,
        VALIDATE,
        GROUP_OP,
        MSM,
        DECOMPRESS,
        PAIRING_MAP,
        BN_GROUP,
        BN_COMP,
        MODEXP,
        POSEIDON,
    ],
    classes,
    charges,
    classify,
    sweep,
    random: Some(random),
};

/// Curve ids of `sol_curve_*`: label, point size, (validate, add, sub, mul)
/// costs.
fn curve(id: u64) -> Option<(&'static str, u64, [u64; 4])> {
    Some(match id {
        0 => ("edwards", 32, [159, 473, 475, 2177]),
        1 => ("ristretto", 32, [169, 521, 519, 2208]),
        5 => ("g1-le", 96, [1565, 128, 129, 4627]),
        0x85 => ("g1-be", 96, [1565, 128, 129, 4627]),
        6 => ("g2-le", 192, [1968, 203, 204, 8255]),
        0x86 => ("g2-be", 192, [1968, 203, 204, 8255]),
        _ => return None,
    })
}

const CURVES: [u64; 6] = [0, 1, 5, 0x85, 6, 0x86];
const OPS: [&str; 3] = ["add", "sub", "mul"];

/// `sol_alt_bn128_group_op` operations: label, output size.
fn bn_op(op: u64) -> Option<(&'static str, u64)> {
    Some(match op {
        0 => ("g1-add-be", 64),
        0x80 => ("g1-add-le", 64),
        4 => ("g2-add-be", 128),
        0x84 => ("g2-add-le", 128),
        2 => ("g1-mul-be", 64),
        0x82 => ("g1-mul-le", 64),
        6 => ("g2-mul-be", 128),
        0x86 => ("g2-mul-le", 128),
        3 => ("pairing-be", 32),
        0x83 => ("pairing-le", 32),
        _ => return None,
    })
}

const BN_OPS: [u64; 10] = [0, 0x80, 4, 0x84, 2, 0x82, 6, 0x86, 3, 0x83];

fn bn_cost(op: u64, size: u64) -> u64 {
    match op & 0x7f {
        0 => 334,
        4 => 535,
        2 => 3840,
        6 => 15670,
        _ => 36364u64
            .saturating_add(12121u64.saturating_mul((size / 192).saturating_sub(1)))
            .saturating_add(85)
            .saturating_add(size)
            .saturating_add(32),
    }
}

/// `sol_alt_bn128_compression` operations: label, input size, output size,
/// cost.
fn comp_op(op: u64) -> Option<(&'static str, u64, u64, u64)> {
    Some(match op {
        0 => ("g1-compress-be", 64, 32, 130),
        0x80 => ("g1-compress-le", 64, 32, 130),
        1 => ("g1-decompress-be", 32, 64, 498),
        0x81 => ("g1-decompress-le", 32, 64, 498),
        2 => ("g2-compress-be", 128, 64, 186),
        0x82 => ("g2-compress-le", 128, 64, 186),
        3 => ("g2-decompress-be", 64, 128, 13710),
        0x83 => ("g2-decompress-le", 64, 128, 13710),
        _ => return None,
    })
}

const COMP_OPS: [u64; 8] = [0, 0x80, 1, 0x81, 2, 0x82, 3, 0x83];

/// An interned class name.
fn cls(s: String) -> &'static str {
    static NAMES: OnceLock<Mutex<BTreeSet<&'static str>>> = OnceLock::new();
    let mut names = NAMES.get_or_init(Default::default).lock().unwrap();
    if let Some(n) = names.get(s.as_str()) {
        return n;
    }
    let n: &'static str = Box::leak(s.into_boxed_str());
    names.insert(n);
    n
}

fn classes(h: u32) -> Vec<&'static str> {
    let mut c: Vec<&'static str> = Vec::new();
    match h {
        SECP => c.extend([
            "ok",
            "bad-recovery-id",
            "recovery-id-over-u8",
            "bad-signature",
            "unrecoverable",
            "result-oob",
            "result-read-only",
            "hash-oob",
            "signature-oob",
        ]),
        VALIDATE => {
            for id in CURVES {
                let l = curve(id).unwrap().0;
                c.extend([cls(format!("{l}-ok")), cls(format!("{l}-invalid"))]);
            }
            c.extend(["unknown-curve", "point-oob"]);
            c.extend(BLS_POINT_KINDS.iter().map(|k| cls(format!("bls-{k}"))));
        }
        GROUP_OP => {
            for id in CURVES {
                let l = curve(id).unwrap().0;
                for op in OPS {
                    c.extend([
                        cls(format!("{l}-{op}-ok")),
                        cls(format!("{l}-{op}-invalid")),
                    ]);
                }
            }
            c.extend([
                "unknown-curve",
                "unknown-op-25519",
                "unknown-op-bls",
                "left-oob",
                "right-oob",
                "result-oob",
                "result-read-only",
                "bls-identity",
                "bls-torsion-add",
                "bls-x-zero-add",
                "bls-torsion-mul",
                "bls-scalar-noncanonical",
                "bls-sub-identity-left",
                "bls-double",
                "bls-inverse",
            ]);
        }
        MSM => c.extend([
            "edwards-ok",
            "edwards-invalid",
            "ristretto-ok",
            "ristretto-invalid",
            "empty",
            "too-long",
            "unknown-curve",
            "scalars-oob",
            "points-oob",
            "result-oob",
        ]),
        DECOMPRESS => {
            for l in ["g1-le", "g1-be", "g2-le", "g2-be"] {
                c.extend([cls(format!("{l}-ok")), cls(format!("{l}-invalid"))]);
            }
            c.extend(["unknown-curve", "point-oob", "result-oob"]);
            c.extend(BLS_COMP_KINDS.iter().map(|k| cls(format!("bls-{k}"))));
        }
        PAIRING_MAP => c.extend([
            "le-ok",
            "be-ok",
            "invalid",
            "empty",
            "too-many",
            "unknown-curve",
            "g1-oob",
            "g2-oob",
            "result-oob",
            "max",
            "identity",
            "torsion",
        ]),
        BN_GROUP => {
            for op in BN_OPS {
                let l = bn_op(op).unwrap().0;
                c.extend([cls(format!("{l}-ok")), cls(format!("{l}-invalid"))]);
            }
            c.extend([
                "g1-add-be-short",
                "g1-mul-be-short",
                "pairing-empty",
                "pairing-one",
                "pairing-identity",
                "pairing-many",
                "unknown-op",
                "result-oob",
                "input-oob",
            ]);
        }
        BN_COMP => {
            for op in COMP_OPS {
                let l = comp_op(op).unwrap().0;
                c.extend([cls(format!("{l}-ok")), cls(format!("{l}-invalid"))]);
            }
            c.extend([
                "identity",
                "bad-length",
                "unknown-op",
                "result-oob",
                "input-oob",
            ]);
        }
        MODEXP => c.extend([
            "ok",
            "exponent-zero",
            "exponent-one",
            "long-exponent",
            "wide",
            "invalid-modulus",
            "too-long",
            "params-oob",
            "params-misaligned",
            "exponent-oob",
            "base-oob",
            "modulus-oob",
            "result-oob",
            "over-budget-op",
        ]),
        _ => c.extend([
            "be-ok",
            "le-ok",
            "invalid",
            "empty",
            "bad-params",
            "bad-endianness",
            "too-many",
            "result-oob",
            "vals-oob",
            "vals-misaligned",
            "val-oob",
            "bad-length",
            "too-large",
            "max-value",
        ]),
    }
    if h == POSEIDON {
        c.extend((1..=12).map(|n| cls(format!("n{n}-ok"))));
    }
    c.extend(["exact-budget", "over-budget"]);
    c
}

/* ------------------------------------------------------------------------ */
/* Charges and classification.                                              */
/* ------------------------------------------------------------------------ */

/// `BigModExpParams` at `a`.
fn params(m: &Mem, a: u64) -> Option<[u64; 6]> {
    let mut p = [0; 6];
    for (i, x) in p.iter_mut().enumerate() {
        *x = m.u64(a + 8 * i as u64)?;
    }
    Some(p)
}

/// `big_mod_exp_operation_cost` (sys/lib.rs:2286-2366).
pub fn modexp_cost(base_len: u64, modulus_len: u64, exp: &[u8]) -> u64 {
    let len = base_len.max(modulus_len) as u128;
    let mc = if len <= 64 {
        len * len
    } else {
        len * len / 4 + 96 * len - 3072
    };
    let is_one = exp.first() == Some(&1) && exp[1..].iter().all(|b| *b == 0);
    let hb = |b: &[u8]| {
        b.iter()
            .enumerate()
            .rev()
            .find(|(_, x)| **x != 0)
            .map_or(0, |(i, x)| i as u64 * 8 + 7 - x.leading_zeros() as u64)
    };
    let adj = if exp.len() <= 32 {
        hb(exp)
    } else {
        (exp.len() as u64 - 32) * 8 + hb(&exp[exp.len() - 32..])
    };
    let oc = if is_one {
        mc * 15
    } else {
        mc * adj.max(75) as u128
    };
    (oc.div_ceil(189)) as u64
}

fn charges(c: &Call, _: &RunState) -> Option<Charges> {
    let [a1, a2, a3, a4, _] = c.args;
    let one = |n: u64| Some(vec![("over-budget", n)]);
    match c.h {
        SECP => one(25_000),
        VALIDATE => curve(a1).map_or(Some(vec![]), |(_, _, k)| one(k[0])),
        GROUP_OP => match curve(a1) {
            Some((_, _, k)) if a2 < 3 => one(k[1 + a2 as usize]),
            _ => Some(vec![]),
        },
        MSM => {
            if a4 > 512 {
                return Some(vec![]);
            }
            match a1 {
                0 => one(2273u64.saturating_add(758u64.saturating_mul(a4.saturating_sub(1)))),
                1 => one(2303u64.saturating_add(788u64.saturating_mul(a4.saturating_sub(1)))),
                _ => Some(vec![]),
            }
        }
        DECOMPRESS => match a1 {
            5 | 0x85 => one(2100),
            6 | 0x86 => one(3050),
            _ => Some(vec![]),
        },
        PAIRING_MAP => match a1 {
            4 | 0x84 => one(25445u64.saturating_add(13023u64.saturating_mul(a2.saturating_sub(1)))),
            _ => Some(vec![]),
        },
        BN_GROUP => bn_op(a1).map_or(Some(vec![]), |_| one(bn_cost(a1, a3))),
        BN_COMP => comp_op(a1).map_or(Some(vec![]), |o| one(o.3)),
        MODEXP => {
            let mut v = vec![("over-budget", 422)];
            let m = c.mem?;
            if c.fits(a1, 48).is_none() || a1 % 8 != 0 {
                return Some(v);
            }
            let p = params(&m, a1)?;
            if p[1] > 512 || p[3] > 512 || p[5] > 512 {
                return Some(v);
            }
            if p[3] > 0 && c.fits(p[2], p[3]).is_none() {
                return Some(v);
            }
            let e = m.bytes(p[2], p[3])?;
            v.push(("over-budget-op", modexp_cost(p[1], p[5], &e)));
            Some(v)
        }
        _ => {
            if a1 != 0 || a2 > 1 || a4 > 12 {
                Some(vec![])
            } else {
                one(61 * a4 * a4 + 542)
            }
        }
    }
}

/// One translation of a call, in source order.
struct Tr {
    role: &'static str,
    addr: u64,
    len: u64,
    write: bool,
    align: u64,
}

fn tr(role: &'static str, addr: u64, len: u64, write: bool) -> Tr {
    Tr {
        role,
        addr,
        len,
        write,
        align: 1,
    }
}

/// The class of the first translation of `trs` that fails, judged on the
/// regions (`Access`/`Unaligned`).
fn failed_tr(c: &Call, trs: &[Tr]) -> Option<&'static str> {
    for t in trs {
        if t.len == 0 {
            continue;
        }
        let r = c.fits(t.addr, t.len);
        let kind = match r {
            None => "oob",
            Some(r) if t.write && !r.2 => "read-only",
            Some(_) if t.addr % t.align != 0 => "misaligned",
            _ => continue,
        };
        return Some(cls(format!("{}-{kind}", t.role)));
    }
    None
}

/// The class of a translation failure, if the call failed as one.
fn access_class(c: &Call, trs: &[Tr]) -> Option<&'static str> {
    if c.failed(ErrKind::Access) || c.failed(ErrKind::Unaligned) {
        failed_tr(c, trs)
    } else {
        None
    }
}

const SECP_N: [u8; 32] = [
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfe,
    0xba, 0xae, 0xdc, 0xe6, 0xaf, 0x48, 0xa0, 0x3b, 0xbf, 0xd2, 0x5e, 0x8c, 0xd0, 0x36, 0x41, 0x41,
];

fn classify(c: &Call, _: &mut RunState) -> Vec<&'static str> {
    let [a1, a2, a3, a4, a5] = c.args;
    let mut out = Vec::new();
    let r0 = c.r0();
    match c.h {
        SECP => {
            let trs = [
                tr("result", a4, 64, true),
                tr("hash", a1, 32, false),
                tr("signature", a3, 64, false),
            ];
            out.extend(access_class(c, &trs));
            match r0 {
                Some(0) => out.push("ok"),
                Some(2) => out.push(if a2 > 255 {
                    "recovery-id-over-u8"
                } else {
                    "bad-recovery-id"
                }),
                Some(3) => {
                    if let Some(sig) = c.mem.and_then(|m| m.bytes(a3, 64)) {
                        let over = sig[..32] >= SECP_N[..] || sig[32..] >= SECP_N[..];
                        out.push(if over {
                            "bad-signature"
                        } else {
                            "unrecoverable"
                        });
                    }
                }
                _ => {}
            }
        }
        VALIDATE => match curve(a1) {
            None => {
                if c.failed(ErrKind::Other) {
                    out.push("unknown-curve")
                }
            }
            Some((l, n, _)) => {
                out.extend(access_class(c, &[tr("point", a2, n, false)]));
                match r0 {
                    Some(0) => out.push(cls(format!("{l}-ok"))),
                    Some(1) => out.push(cls(format!("{l}-invalid"))),
                    _ => {}
                }
            }
        },
        GROUP_OP => match curve(a1) {
            None => {
                if c.failed(ErrKind::Other) {
                    out.push("unknown-curve")
                }
            }
            Some((l, n, _)) => {
                if a2 > 2 {
                    if c.failed(ErrKind::Other) {
                        out.push(if a1 < 2 {
                            "unknown-op-25519"
                        } else {
                            "unknown-op-bls"
                        });
                    }
                } else {
                    let ln = if a2 == 2 { 32 } else { n };
                    let trs = [
                        tr("left", a3, ln, false),
                        tr("right", a4, n, false),
                        tr("result", a5, n, true),
                    ];
                    out.extend(access_class(c, &trs));
                    let op = OPS[a2 as usize];
                    match r0 {
                        Some(0) => out.push(cls(format!("{l}-{op}-ok"))),
                        Some(1) => out.push(cls(format!("{l}-{op}-invalid"))),
                        _ => {}
                    }
                }
            }
        },
        MSM => {
            if c.failed(ErrKind::InvalidLength) && a4 > 512 {
                out.push("too-long");
            } else if a1 > 1 {
                if c.failed(ErrKind::Other) {
                    out.push("unknown-curve");
                }
            } else {
                let trs = [
                    tr("scalars", a2, 32 * a4, false),
                    tr("points", a3, 32 * a4, false),
                    tr("result", a5, 32, true),
                ];
                out.extend(access_class(c, &trs));
                let l = if a1 == 0 { "edwards" } else { "ristretto" };
                match r0 {
                    Some(0) if a4 == 0 => out.push("empty"),
                    Some(0) => out.push(cls(format!("{l}-ok"))),
                    Some(1) => out.push(cls(format!("{l}-invalid"))),
                    _ => {}
                }
            }
        }
        DECOMPRESS => match curve(a1).filter(|_| a1 >= 5) {
            None => {
                if c.failed(ErrKind::Other) {
                    out.push("unknown-curve")
                }
            }
            Some((l, n, _)) => {
                let trs = [tr("point", a2, n / 2, false), tr("result", a3, n, true)];
                out.extend(access_class(c, &trs));
                match r0 {
                    Some(0) => out.push(cls(format!("{l}-ok"))),
                    Some(1) => out.push(cls(format!("{l}-invalid"))),
                    _ => {}
                }
            }
        },
        PAIRING_MAP => {
            if a1 != 4 && a1 != 0x84 {
                if c.failed(ErrKind::Other) {
                    out.push("unknown-curve");
                }
            } else {
                let trs = [
                    tr("g1", a3, a2.saturating_mul(96), false),
                    tr("g2", a4, a2.saturating_mul(192), false),
                    tr("result", a5, 576, true),
                ];
                out.extend(access_class(c, &trs));
                match r0 {
                    Some(0) if a2 == 0 => out.push("empty"),
                    Some(0) => out.push(if a1 == 4 { "le-ok" } else { "be-ok" }),
                    Some(1) if a2 > 8 => out.push("too-many"),
                    Some(1) => out.push("invalid"),
                    _ => {}
                }
            }
        }
        BN_GROUP => match bn_op(a1) {
            None => {
                if c.failed(ErrKind::Other) {
                    out.push("unknown-op")
                }
            }
            Some((l, n)) => {
                let trs = [tr("result", a4, n, true), tr("input", a2, a3, false)];
                out.extend(access_class(c, &trs));
                match r0 {
                    Some(0) => {
                        out.push(cls(format!("{l}-ok")));
                        if (a1 == 0 && a3 < 128) || (a1 == 2 && a3 < 96) {
                            out.push(if a1 == 0 {
                                "g1-add-be-short"
                            } else {
                                "g1-mul-be-short"
                            });
                        }
                        if a1 & 0x7f == 3 {
                            if a3 == 0 {
                                out.push("pairing-empty");
                            }
                            let one = c.after.and_then(|m| m.bytes(a4, 32)).is_some_and(|b| {
                                let k = if a1 == 3 { 31 } else { 0 };
                                b.iter().enumerate().all(|(i, x)| *x == (i == k) as u8)
                            });
                            if one && a3 > 0 {
                                out.push("pairing-one");
                            }
                        }
                    }
                    Some(1) => out.push(cls(format!("{l}-invalid"))),
                    _ => {}
                }
            }
        },
        BN_COMP => match comp_op(a1) {
            None => {
                if c.failed(ErrKind::Other) {
                    out.push("unknown-op")
                }
            }
            Some((l, inl, n, _)) => {
                let trs = [tr("result", a4, n, true), tr("input", a2, a3, false)];
                out.extend(access_class(c, &trs));
                let zero = c
                    .mem
                    .and_then(|m| m.bytes(a2, a3))
                    .is_some_and(|b| b.iter().all(|x| *x == 0));
                match r0 {
                    Some(0) if zero => out.push("identity"),
                    Some(0) => out.push(cls(format!("{l}-ok"))),
                    Some(1) if a3 != inl => out.push("bad-length"),
                    Some(1) => out.push(cls(format!("{l}-invalid"))),
                    _ => {}
                }
            }
        },
        MODEXP => {
            if c.failed(ErrKind::Unaligned) && c.fits(a1, 48).is_some() {
                out.push("params-misaligned");
            } else if c.failed(ErrKind::Access) && c.fits(a1, 48).is_none() {
                out.push("params-oob");
            }
            let Some(p) = c.mem.and_then(|m| params(&m, a1)) else {
                return out;
            };
            if c.failed(ErrKind::InvalidLength) && (p[1] > 512 || p[3] > 512 || p[5] > 512) {
                out.push("too-long");
            }
            let trs = [
                tr("exponent", p[2], p[3], false),
                tr("base", p[0], p[1], false),
                tr("modulus", p[4], p[5], false),
                tr("result", a2, p[5], true),
            ];
            if c.fits(a1, 48).is_some() {
                out.extend(access_class(c, &trs));
            }
            if c.failed(ErrKind::Other) {
                out.push("invalid-modulus");
            }
            if r0 == Some(0) {
                out.push("ok");
                let e = c.mem.and_then(|m| m.bytes(p[2], p[3])).unwrap_or_default();
                if e.iter().all(|x| *x == 0) {
                    out.push("exponent-zero");
                }
                if e.first() == Some(&1) && e[1..].iter().all(|x| *x == 0) {
                    out.push("exponent-one");
                }
                if p[3] > 32 {
                    out.push("long-exponent");
                }
                if p[1].max(p[5]) > 64 {
                    out.push("wide");
                }
            }
        }
        _ => {
            if a1 != 0 {
                if c.failed(ErrKind::Other) {
                    out.push("bad-params");
                }
            } else if a2 > 1 {
                if c.failed(ErrKind::Other) {
                    out.push("bad-endianness");
                }
            } else if a4 > 12 {
                if c.failed(ErrKind::InvalidLength) {
                    out.push("too-many");
                }
            } else {
                let mut trs = vec![
                    tr("result", a5, 32, true),
                    Tr {
                        role: "vals",
                        addr: a3,
                        len: 16 * a4,
                        write: false,
                        align: 8,
                    },
                ];
                if let Some(m) = c.mem {
                    for i in 0..a4 {
                        if let (Some(p), Some(l)) = (m.u64(a3 + 16 * i), m.u64(a3 + 16 * i + 8)) {
                            trs.push(tr("val", p, l, false));
                        }
                    }
                }
                out.extend(access_class(c, &trs));
                match r0 {
                    Some(0) => out.push(if a2 == 0 { "be-ok" } else { "le-ok" }),
                    Some(1) if a4 == 0 => out.push("empty"),
                    Some(1) => out.push("invalid"),
                    _ => {}
                }
            }
        }
    }
    out.extend(edge_classes(c));
    out
}

/* ------------------------------------------------------------------------ */
/* Edge classes of BLS12-381, the bn254 pairing and Poseidon, judged on the */
/* inputs (field arithmetic with `num-bigint`).                             */
/* ------------------------------------------------------------------------ */

const BLS_P: &str = "1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab";
const BLS_R: &str = "73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001";
/// The bn254 group order (Poseidon's field).
const BN_R: &str = "30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001";

/// The kinds of an uncompressed BLS12-381 input (`bls_kind`) that
/// `sol_curve_validate_point` classes name (`bls-<kind>`).
const BLS_POINT_KINDS: [&str; 7] = [
    "identity",
    "zero",
    "flags",
    "noncanonical",
    "x-zero",
    "off-curve",
    "torsion",
];

/// The kinds of a compressed BLS12-381 input (`bls_comp_kind`) that
/// `sol_curve_decompress` classes name (`bls-<kind>`).
const BLS_COMP_KINDS: [&str; 7] = [
    "identity",
    "no-flag",
    "bad-infinity",
    "noncanonical",
    "x-zero",
    "off-curve",
    "torsion",
];

fn big(b: &[u8]) -> BigUint {
    BigUint::from_bytes_be(b)
}

fn big_hex(h: &str) -> BigUint {
    big(&unhex(h))
}

/// Is `a` a square mod the BLS12-381 `p` (0 included)?
fn fp_square(a: &BigUint) -> bool {
    let p = big_hex(BLS_P);
    let a = a % &p;
    a == BigUint::ZERO || a.modpow(&((&p - 1u32) >> 1), &p) == BigUint::from(1u32)
}

/// `x³ + b` on G1 (`b = 4`) or G2 (`b = 4 + 4u`; `x = (c0, c1)`) is a square.
fn rhs_square(x0: &BigUint, x1: &BigUint, g2: bool) -> bool {
    let p = big_hex(BLS_P);
    if !g2 {
        return fp_square(&((x0 * x0 % &p * x0 + 4u32) % &p));
    }
    // (x0 + x1 u)² = (x0² - x1²) + 2 x0 x1 u; times x again; plus 4 + 4u
    let s0 = (x0 * x0 + &p * &p - x1 * x1) % &p;
    let s1 = (x0 * x1 * 2u32) % &p;
    let c0 = (&s0 * x0 + &p * &p - &s1 * x1 + 4u32) % &p;
    let c1 = (&s0 * x1 + &s1 * x0 + 4u32) % &p;
    // a square in F_p² iff its norm is a square in F_p
    fp_square(&((&c0 * &c0 + &c1 * &c1) % &p))
}

/// The big-endian (Zcash) form of BLS12-381 bytes in byte order `be`.
fn bls_be(b: &[u8], g2: bool, be: bool) -> Vec<u8> {
    if be {
        b.to_vec()
    } else {
        bls_le(b, g2)
    }
}

/// The kind of an uncompressed BLS12-381 point (big-endian bytes).
fn bls_kind(b: &[u8], g2: bool) -> &'static str {
    let p = big_hex(BLS_P);
    if b.iter().all(|x| *x == 0) {
        return "zero";
    }
    if b[0] & 0xe0 != 0 {
        let inf = b[0] == 0x40 && b[1..].iter().all(|x| *x == 0);
        return if inf { "identity" } else { "flags" };
    }
    if b.chunks(48).any(|c| big(c) >= p) {
        return "noncanonical";
    }
    if !g2 && b[..48].iter().all(|x| *x == 0) {
        return "x-zero";
    }
    let v = bls::Version::V0;
    let en = bls::Endianness::BE;
    let (on, valid) = if g2 {
        let q = bls::PodG2Point(arr(b).unwrap());
        let mut id = [0u8; 192];
        id[0] = 0x40;
        (
            bls::bls12_381_g2_addition_unchecked(v, &q, &bls::PodG2Point(id), en).is_some(),
            bls::bls12_381_g2_point_validation(bls::Version::V0, &q, en),
        )
    } else {
        let q = bls::PodG1Point(arr(b).unwrap());
        let mut id = [0u8; 96];
        id[0] = 0x40;
        (
            bls::bls12_381_g1_addition_unchecked(v, &q, &bls::PodG1Point(id), en).is_some(),
            bls::bls12_381_g1_point_validation(bls::Version::V0, &q, en),
        )
    };
    match (on, valid) {
        (false, _) => "off-curve",
        (true, false) => "torsion",
        _ => "valid",
    }
}

/// The kind of a compressed BLS12-381 point (big-endian bytes).
fn bls_comp_kind(b: &[u8], g2: bool) -> &'static str {
    let p = big_hex(BLS_P);
    if b[0] & 0x80 == 0 {
        return "no-flag";
    }
    if b[0] & 0x40 != 0 {
        let inf = b[0] & 0x3f == 0 && b[1..].iter().all(|x| *x == 0);
        return if inf { "identity" } else { "bad-infinity" };
    }
    let mut hi = b[..48].to_vec();
    hi[0] &= 0x1f;
    let (x0, x1) = if g2 {
        (big(&b[48..96]), big(&hi))
    } else {
        (big(&hi), BigUint::ZERO)
    };
    if x0 >= p || x1 >= p {
        return "noncanonical";
    }
    if !g2 && x0 == BigUint::ZERO {
        return "x-zero";
    }
    if rhs_square(&x0, &x1, g2) {
        "on-curve"
    } else {
        "off-curve"
    }
}

/// The input-dependent classes of BLS12-381, the bn254 pairing and Poseidon.
fn edge_classes(c: &Call) -> Vec<&'static str> {
    let [a1, a2, a3, a4, _] = c.args;
    let mut out = Vec::new();
    let (Some(m), Some(r0)) = (c.mem, c.r0()) else {
        return out;
    };
    let bls = |id: u64| blsg(id);
    match c.h {
        VALIDATE => {
            if let Some((g2, be)) = bls(a1) {
                let n = if g2 { 192 } else { 96 };
                if let Some(b) = m.bytes(a2, n) {
                    let k = bls_kind(&bls_be(&b, g2, be), g2);
                    let ok = k == "identity";
                    if k != "valid" && (r0 == 0) == ok {
                        out.push(cls(format!("bls-{k}")));
                    }
                }
            }
        }
        GROUP_OP => {
            let Some((g2, be)) = bls(a1) else {
                return out;
            };
            let n = if g2 { 192 } else { 96 };
            let right = m.bytes(a4, n).map(|b| bls_be(&b, g2, be));
            let Some(right) = right else {
                return out;
            };
            let rk = bls_kind(&right, g2);
            if a2 == 2 {
                let Some(k) = m.bytes(a3, 32) else {
                    return out;
                };
                let kv = if be {
                    big(&k)
                } else {
                    big(&k.iter().rev().copied().collect::<Vec<_>>())
                };
                if rk == "torsion" && r0 == 1 {
                    out.push("bls-torsion-mul");
                }
                if rk == "valid" && kv >= big_hex(BLS_R) && r0 == 1 {
                    out.push("bls-scalar-noncanonical");
                }
            } else if a2 < 2 && r0 == 1 && !g2 {
                // (0, ±2) is on G1's curve; add and sub still reject it
                let left = m.bytes(a3, n).map(|b| bls_be(&b, g2, be));
                if left.is_some_and(|l| bls_kind(&l, g2) == "x-zero") || rk == "x-zero" {
                    out.push("bls-x-zero-add");
                }
            } else if a2 < 2 && r0 == 0 {
                let Some(left) = m.bytes(a3, n).map(|b| bls_be(&b, g2, be)) else {
                    return out;
                };
                let lk = bls_kind(&left, g2);
                if lk == "torsion" || rk == "torsion" {
                    out.push("bls-torsion-add");
                }
                if lk == "identity" || rk == "identity" {
                    out.push("bls-identity");
                }
                if a2 == 1 && lk == "identity" {
                    out.push("bls-sub-identity-left");
                }
                if a2 == 0 && left == right && lk == "valid" {
                    out.push("bls-double");
                }
                let res = c.after.and_then(|f| f.bytes(c.args[4], n));
                let res_id = res.is_some_and(|b| bls_kind(&bls_be(&b, g2, be), g2) == "identity");
                if res_id && lk != "identity" && rk != "identity" {
                    out.push("bls-inverse");
                }
            }
        }
        DECOMPRESS => {
            if let Some((g2, be)) = bls(a1) {
                let n = if g2 { 96 } else { 48 };
                if let Some(b) = m.bytes(a2, n) {
                    let k = bls_comp_kind(&bls_be(&b, g2, be), g2);
                    match (k, r0) {
                        ("identity", 0) => out.push("bls-identity"),
                        ("on-curve", 1) => out.push("bls-torsion"),
                        ("on-curve" | "identity", _) => {}
                        (k, 1) => out.push(cls(format!("bls-{k}"))),
                        _ => {}
                    }
                }
            }
        }
        PAIRING_MAP => {
            if (a1 == 4 || a1 == 0x84) && a2 <= 8 {
                let be = a1 == 0x84;
                let (Some(g1s), Some(g2s)) = (m.bytes(a3, 96 * a2), m.bytes(a4, 192 * a2)) else {
                    return out;
                };
                let kinds: Vec<&str> = g1s
                    .chunks(96)
                    .map(|b| bls_kind(&bls_be(b, false, be), false))
                    .chain(
                        g2s.chunks(192)
                            .map(|b| bls_kind(&bls_be(b, true, be), true)),
                    )
                    .collect();
                if r0 == 0 && a2 == 8 {
                    out.push("max");
                }
                if r0 == 0 && kinds.contains(&"identity") {
                    out.push("identity");
                }
                if r0 == 1 && kinds.contains(&"torsion") {
                    out.push("torsion");
                }
            }
        }
        BN_GROUP => {
            if a1 & 0x7f == 3 && a1 < 0x100 && r0 == 0 && a3 > 0 {
                let Some(input) = m.bytes(a2, a3) else {
                    return out;
                };
                if a3 >= 4 * 192 {
                    out.push("pairing-many");
                }
                let zero = |b: &[u8]| b.iter().all(|x| *x == 0);
                if input
                    .chunks(192)
                    .any(|ch| zero(&ch[..64]) || zero(&ch[64..]))
                {
                    out.push("pairing-identity");
                }
            }
        }
        POSEIDON => {
            if a1 != 0 || a2 > 1 || a4 > 12 {
                return out;
            }
            if r0 == 0 && a4 > 0 {
                out.push(cls(format!("n{a4}-ok")));
            }
            let vals: Option<Vec<Vec<u8>>> = (0..a4)
                .map(|i| {
                    let p = m.u64(a3 + 16 * i)?;
                    let l = m.u64(a3 + 16 * i + 8)?;
                    m.bytes(p, l)
                })
                .collect();
            let Some(vals) = vals else {
                return out;
            };
            let value = |v: &Vec<u8>| {
                if a2 == 0 {
                    big(v)
                } else {
                    big(&v.iter().rev().copied().collect::<Vec<_>>())
                }
            };
            let q = big_hex(BN_R);
            if r0 == 1 && vals.iter().any(|v| v.len() != 32) {
                out.push("bad-length");
            }
            if r0 == 1 && vals.iter().all(|v| v.len() == 32) && vals.iter().any(|v| value(v) >= q) {
                out.push("too-large");
            }
            if r0 == 0 && vals.iter().any(|v| value(v) == &q - 1u32) {
                out.push("max-value");
            }
        }
        _ => {}
    }
    out
}

/// A BLS12-381 G1 / G2 curve id: `(g2, be)`.
fn blsg(id: u64) -> Option<(bool, bool)> {
    match id {
        5 => Some((false, false)),
        0x85 => Some((false, true)),
        6 => Some((true, false)),
        0x86 => Some((true, true)),
        _ => None,
    }
}

/* ------------------------------------------------------------------------ */
/* Valid inputs, computed with the crates.                                  */
/* ------------------------------------------------------------------------ */

const ED_BASE: [u8; 32] = [
    0x58, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
    0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
];
const RIST_BASE: [u8; 32] = [
    0xe2, 0xf2, 0xae, 0x0a, 0x6a, 0xbc, 0x4e, 0x71, 0xa8, 0x84, 0xa9, 0x61, 0xc5, 0x00, 0x51, 0x5f,
    0x58, 0xe3, 0x0b, 0x6a, 0xa5, 0x82, 0xdd, 0x8d, 0xb6, 0xa6, 0x59, 0x45, 0xe0, 0x8d, 0x2d, 0x76,
];

/// A canonical Curve25519 scalar.
fn ed_scalar(rng: &mut Rng) -> [u8; 32] {
    let mut s: [u8; 32] = rng.bytes(32).try_into().unwrap();
    s[31] &= 0x0f;
    s
}

/// A valid point of curve 0 (Edwards: sometimes any decodable encoding,
/// torsion included) or 1 (Ristretto).
fn ed_point(rng: &mut Rng, rist: bool) -> [u8; 32] {
    if !rist && rng.chance(1, 3) {
        loop {
            let p: [u8; 32] = rng.bytes(32).try_into().unwrap();
            if edwards::validate_edwards(&edwards::PodEdwardsPoint(p)) {
                return p;
            }
        }
    }
    let s = PodScalar(ed_scalar(rng));
    if rist {
        ristretto::multiply_ristretto(&s, &ristretto::PodRistrettoPoint(RIST_BASE))
            .unwrap()
            .0
    } else {
        edwards::multiply_edwards(&s, &edwards::PodEdwardsPoint(ED_BASE))
            .unwrap()
            .0
    }
}

/// An encoding that does not decode on curve 0 / 1.
fn ed_bad(rng: &mut Rng, rist: bool) -> [u8; 32] {
    loop {
        let p: [u8; 32] = rng.bytes(32).try_into().unwrap();
        let ok = if rist {
            ristretto::validate_ristretto(&ristretto::PodRistrettoPoint(p))
        } else {
            edwards::validate_edwards(&edwards::PodEdwardsPoint(p))
        };
        if !ok {
            return p;
        }
    }
}

fn unhex(s: &str) -> Vec<u8> {
    hexser::decode(s).unwrap()
}

/// The BLS12-381 generators, compressed (big-endian, Zcash format).
const BLS_G1: &str = "97f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb";
const BLS_G2: &str = "93e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8";

/// Big-endian BLS12-381 bytes (a point or a compressed point) in the
/// little-endian encoding: every 48-byte field reversed, and `c0`/`c1`
/// swapped in G2.
fn bls_le(b: &[u8], g2: bool) -> Vec<u8> {
    let mut v = b.to_vec();
    for ch in v.chunks_mut(48) {
        ch.reverse();
    }
    if g2 {
        for ch in v.chunks_mut(96) {
            let (a, b) = ch.split_at_mut(48);
            a.swap_with_slice(b);
        }
    }
    v
}

/// A BLS12-381 scalar valid in both byte orders.
fn bls_scalar(rng: &mut Rng) -> Vec<u8> {
    let mut s = rng.bytes(32);
    s[0] = 0;
    s[31] = 0;
    s
}

/// A BLS12-381 point (`g2`) as `(uncompressed, compressed)`, both in the
/// byte order `be`.
fn bls_point(rng: &mut Rng, g2: bool, be: bool) -> (Vec<u8>, Vec<u8>) {
    let en = bls::Endianness::BE;
    let s = bls::PodScalar(bls_scalar(rng).try_into().unwrap());
    let (p, gen_c) = if g2 {
        let g = bls::bls12_381_g2_decompress(
            bls::Version::V0,
            &bls::PodG2Compressed(arr(&unhex(BLS_G2)).unwrap()),
            en,
        )
        .unwrap();
        (
            bls::bls12_381_g2_multiplication(bls::Version::V0, &g, &s, en)
                .unwrap()
                .0
                .to_vec(),
            96,
        )
    } else {
        let g = bls::bls12_381_g1_decompress(
            bls::Version::V0,
            &bls::PodG1Compressed(arr(&unhex(BLS_G1)).unwrap()),
            en,
        )
        .unwrap();
        (
            bls::bls12_381_g1_multiplication(bls::Version::V0, &g, &s, en)
                .unwrap()
                .0
                .to_vec(),
            48,
        )
    };
    // the compressed form: x with the compression flag and the sign that
    // decompresses back to p
    let mut comp = p[..gen_c].to_vec();
    comp[0] |= 0x80;
    let back = |c: &[u8]| {
        if g2 {
            bls::bls12_381_g2_decompress(
                bls::Version::V0,
                &bls::PodG2Compressed(arr(c).unwrap()),
                en,
            )
            .map(|q| q.0.to_vec())
        } else {
            bls::bls12_381_g1_decompress(
                bls::Version::V0,
                &bls::PodG1Compressed(arr(c).unwrap()),
                en,
            )
            .map(|q| q.0.to_vec())
        }
    };
    if back(&comp).as_deref() != Some(&p[..]) {
        comp[0] |= 0x20;
    }
    if be {
        (p, comp)
    } else {
        (bls_le(&p, g2), bls_le(&comp, g2))
    }
}

/// Random bytes that are not a valid BLS12-381 point.
fn bls_bad(rng: &mut Rng, n: usize) -> Vec<u8> {
    let mut b = rng.bytes(n);
    b[0] &= 0x1f;
    b
}

/// Points on the BLS12-381 curves outside the prime-order subgroups
/// (uncompressed, big-endian; found with `x = 5`, resp. `x = 1 + u`, the
/// first `x` whose `x³ + b` is a square and whose point `r·P ≠ O`).
const BLS_G1_TORSION: &str = "0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050d3c6da1211ebe797bc0790f1e6e7d669b180a8e59196825506d2bb2185f53715df092c8a7ceb64843ea7df67dbad60d";
const BLS_G2_TORSION: &str = "0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011934ffa59d993a4bcbe529440126a8af9f7bff4bc127e15ab9f75688bf07e7157d06cb8933608b225495cba14be0d33d02066bca274eb64b2410222895b74acec54cf001baf6c7aeeff616820743dce87eddb1700e7a2d717dc4cea5582195e1";

/// The identity, uncompressed, big-endian.
fn bls_identity(g2: bool) -> Vec<u8> {
    let mut b = vec![0u8; if g2 { 192 } else { 96 }];
    b[0] = 0x40;
    b
}

/// An uncompressed BLS12-381 point of `kind` (`bls_kind`, or "valid") in
/// byte order `be`.
fn bls_input(rng: &mut Rng, g2: bool, be: bool, kind: &str) -> Vec<u8> {
    let n = if g2 { 192 } else { 96 };
    let valid = bls_point(rng, g2, true).0;
    let b = match kind {
        "identity" => bls_identity(g2),
        "zero" => vec![0; n],
        "flags" => {
            let mut b = valid;
            b[0] |= rng.pick(&[0x80, 0x20, 0x40, 0xa0]);
            b
        }
        "noncanonical" => {
            let mut b = valid;
            let k = rng.below(n as u64 / 48) as usize;
            b[48 * k..48 * k + 48].copy_from_slice(&unhex(BLS_P));
            b
        }
        "x-zero" => {
            let mut b = vec![0u8; 96];
            b[95] = 2;
            b
        }
        "off-curve" => {
            let mut b = valid;
            b[n - 1] ^= 1 + rng.below(255) as u8;
            b
        }
        "torsion" => {
            let t = unhex(if g2 { BLS_G2_TORSION } else { BLS_G1_TORSION });
            let v = bls::Version::V0;
            let en = bls::Endianness::BE;
            if g2 {
                bls::bls12_381_g2_addition_unchecked(
                    v,
                    &bls::PodG2Point(arr(&t).unwrap()),
                    &bls::PodG2Point(arr(&valid).unwrap()),
                    en,
                )
                .unwrap()
                .0
                .to_vec()
            } else {
                bls::bls12_381_g1_addition_unchecked(
                    v,
                    &bls::PodG1Point(arr(&t).unwrap()),
                    &bls::PodG1Point(arr(&valid).unwrap()),
                    en,
                )
                .unwrap()
                .0
                .to_vec()
            }
        }
        _ => valid,
    };
    bls_be(&b, g2, be)
}

/// A compressed BLS12-381 point of `kind` (`bls_comp_kind`, or "valid") in
/// byte order `be`.
fn bls_comp_input(rng: &mut Rng, g2: bool, be: bool, kind: &str) -> Vec<u8> {
    let n = if g2 { 96 } else { 48 };
    let mut b = match kind {
        "identity" => {
            let mut b = vec![0u8; n];
            b[0] = 0xc0;
            b
        }
        "no-flag" => {
            let mut b = bls_point(rng, g2, true).1;
            b[0] &= 0x7f;
            b
        }
        "bad-infinity" => {
            let mut b = vec![0u8; n];
            b[0] = 0xc0;
            if rng.chance(1, 2) {
                b[0] |= 0x20;
            } else {
                let k = 1 + rng.below(n as u64 - 1) as usize;
                b[k] = 1;
            }
            b
        }
        "noncanonical" => {
            let mut b = bls_point(rng, g2, true).1;
            let k = rng.below(n as u64 / 48) as usize;
            let flags = b[0] & 0xe0;
            b[48 * k..48 * k + 48].copy_from_slice(&unhex(BLS_P));
            b[0] |= flags;
            b
        }
        "x-zero" => {
            let mut b = vec![0u8; 48];
            b[0] = 0x80 | rng.pick(&[0, 0x20]);
            b
        }
        "off-curve" => loop {
            let mut b = rng.bytes(n);
            for k in 0..n / 48 {
                b[48 * k] &= 0x0f;
            }
            let x0 = big(&b[n - 48..]);
            let x1 = if g2 { big(&b[..48]) } else { BigUint::ZERO };
            if !rhs_square(&x0, &x1, g2) {
                b[0] |= 0x80;
                break b;
            }
        },
        "torsion" => {
            let p = bls_input(rng, g2, true, "torsion");
            let mut b = p[..n].to_vec();
            b[0] |= 0x80 | rng.pick(&[0, 0x20]);
            b
        }
        _ => bls_point(rng, g2, true).1,
    };
    if !be {
        b = bls_le(&b, g2);
    }
    b
}

const BN_G2: &str = "198e9393920d483a7260bfb731fb5d25f1aa493335a9e71297e485b7aef312c21800deef121f1e76426a00665e5c4479674322d4f75edadd46debd5cd992f6ed090689d0585ff075ec9e99ad690c3395bc4b313370b38ef355acdadcd122975b12c85ea5db8c6deb4aab71808dcb408fe3d1e7690c43d37b4ce6cc0166fa7daa";

/// Reverse every `k`-byte chunk (big-endian ↔ little-endian on bn254).
fn rev_chunks(b: &[u8], k: usize) -> Vec<u8> {
    b.chunks(k).flat_map(|c| c.iter().rev().copied()).collect()
}

fn bn_scalar(rng: &mut Rng) -> Vec<u8> {
    let mut k = rng.bytes(32);
    k[0] &= 0x1f;
    k
}

/// A bn254 G1 point (big-endian): `k·(1, 2)`.
fn bn_g1(rng: &mut Rng) -> Vec<u8> {
    let mut input = vec![0; 64];
    input[31] = 1;
    input[63] = 2;
    input.extend(bn_scalar(rng));
    bnv::alt_bn128_versioned_g1_multiplication(
        bnv::VersionedG1Multiplication::V1,
        &input,
        BnEndianness::BE,
    )
    .unwrap()
}

/// A bn254 G2 point (big-endian) in the subgroup: `k·G2`.
fn bn_g2(rng: &mut Rng) -> Vec<u8> {
    let mut input = unhex(BN_G2);
    input.extend(bn_scalar(rng));
    bnv::alt_bn128_versioned_g2_multiplication(
        bnv::VersionedG2Multiplication::V0,
        &input,
        BnEndianness::BE,
    )
    .unwrap()
}

/// A bn254 G2 point (big-endian) on the curve, almost surely outside the
/// subgroup.
fn bn_g2_twist(rng: &mut Rng) -> Vec<u8> {
    loop {
        let mut x = rng.bytes(64);
        x[0] &= 0x1f;
        x[32] &= 0x1f;
        if let Ok(p) = bnc::alt_bn128_g2_decompress_be(&x) {
            return p.to_vec();
        }
    }
}

/// 32-byte big-endian `p - y` (bn254), for `-P`.
fn bn_neg_y(y: &[u8]) -> Vec<u8> {
    let p = unhex("30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd47");
    let mut out = vec![0u8; 32];
    let mut borrow = 0i16;
    for i in (0..32).rev() {
        let d = p[i] as i16 - y[i] as i16 - borrow;
        borrow = (d < 0) as i16;
        out[i] = d.rem_euclid(256) as u8;
    }
    out
}

/* ------------------------------------------------------------------------ */
/* The sweep.                                                               */
/* ------------------------------------------------------------------------ */

/// Sweep buffers on the 8 KiB stack.
const A: u64 = MM_STACK_START + 0x100;
const B: u64 = MM_STACK_START + 0xc00;
const RES: u64 = MM_STACK_START + 0x1400;
const PARAMS: u64 = MM_STACK_START + 0x1700;
/// An unmapped address (in the gap after the heap).
const OOB: u64 = HEAP_END + 8;

fn budget(class: &str) -> bool {
    class == "exact-budget" || class.starts_with("over-budget")
}

/// A read-only area of `n` bytes (the rodata, grown).
fn ro(s: &mut SweepCtx, n: usize) -> u64 {
    if s.rodata.len() < n {
        s.rodata.resize(n, 0);
    }
    0
}

fn sweep(s: &mut SweepCtx, h: u32, class: &str) -> Result<(), String> {
    let c = if budget(class) && class != "over-budget-op" {
        "ok"
    } else {
        class
    };
    let args = match h {
        SECP => sweep_secp(s, c),
        VALIDATE => sweep_validate(s, c),
        GROUP_OP => sweep_group(s, c),
        MSM => sweep_msm(s, c),
        DECOMPRESS => sweep_decompress(s, c),
        PAIRING_MAP => sweep_pairing_map(s, c),
        BN_GROUP => sweep_bn_group(s, c),
        BN_COMP => sweep_bn_comp(s, c),
        MODEXP => sweep_modexp(s, c),
        _ => sweep_poseidon(s, c),
    }
    .ok_or_else(|| {
        format!(
            "no constructor for {} {class}",
            super::name(h).unwrap_or("?")
        )
    })?;
    if !budget(class) {
        // several operations cost more than the sweep's default budget
        s.cu = Some(2_000_000);
    }
    let charges = s.charges(h, args);
    s.call(h, args, class, charges)
}

fn secp_sig(rng: &mut Rng, ok: bool) -> ([u8; 32], u8, [u8; 64]) {
    loop {
        let hash: [u8; 32] = rng.bytes(32).try_into().unwrap();
        let mut sig: [u8; 64] = rng.bytes(64).try_into().unwrap();
        sig[0] &= 0x7f;
        sig[32] &= 0x7f;
        let id = rng.below(4) as u8;
        let rec = libsecp256k1::Message::parse_slice(&hash)
            .ok()
            .zip(libsecp256k1::Signature::parse_standard_slice(&sig).ok())
            .zip(libsecp256k1::RecoveryId::parse(id).ok())
            .map(|((m, s), r)| libsecp256k1::recover(&m, &s, &r).is_ok());
        if rec == Some(ok) {
            return (hash, id, sig);
        }
    }
}

fn sweep_secp(s: &mut SweepCtx, c: &str) -> Option<[u64; 5]> {
    let (hash, id, mut sig) = secp_sig(s.rng, c != "unrecoverable");
    let mut id = id as u64;
    let (mut ha, mut sa, mut res) = (A, B, RES);
    match c {
        "ok" | "unrecoverable" => {}
        "bad-recovery-id" => id = 4 + s.rng.below(252),
        "recovery-id-over-u8" => id = 256 + s.rng.below(1 << 20),
        "bad-signature" => {
            let k = s.rng.pick(&[0usize, 32]);
            sig[k..k + 32].copy_from_slice(&SECP_N);
            sig[k + 31] = sig[k + 31].wrapping_add(s.rng.below(2) as u8);
        }
        "result-oob" => res = OOB,
        "result-read-only" => res = ro(s, 64),
        "hash-oob" => ha = OOB,
        "signature-oob" => sa = OOB,
        _ => return None,
    }
    s.put(A, &hash);
    s.put(B, &sig);
    Some([ha, id, sa, res, 0])
}

/// The curve id and result of a `<label>-ok|invalid` class.
fn split_class<'a>(c: &'a str, labels: &[&'a str]) -> Option<(&'a str, &'a str)> {
    labels.iter().find_map(|l| {
        c.strip_prefix(l)
            .and_then(|r| r.strip_prefix('-'))
            .map(|r| (*l, r))
    })
}

fn curve_of(label: &str) -> u64 {
    CURVES
        .into_iter()
        .find(|id| curve(*id).unwrap().0 == label)
        .unwrap()
}

/// A valid (or invalid) point of curve `id`.
fn point(rng: &mut Rng, id: u64, ok: bool) -> Vec<u8> {
    match id {
        0 | 1 => {
            if ok {
                ed_point(rng, id == 1).to_vec()
            } else {
                ed_bad(rng, id == 1).to_vec()
            }
        }
        _ => {
            let g2 = id & 0x7f == 6;
            if ok {
                bls_point(rng, g2, id & 0x80 != 0).0
            } else {
                bls_bad(rng, if g2 { 192 } else { 96 })
            }
        }
    }
}

fn scalar(rng: &mut Rng, id: u64, ok: bool) -> Vec<u8> {
    if id < 2 {
        if ok {
            ed_scalar(rng).to_vec()
        } else {
            let mut s = rng.bytes(32);
            s[31] |= 0xf0;
            s
        }
    } else {
        bls_scalar(rng)
    }
}

fn labels() -> Vec<&'static str> {
    CURVES.iter().map(|id| curve(*id).unwrap().0).collect()
}

fn sweep_validate(s: &mut SweepCtx, c: &str) -> Option<[u64; 5]> {
    let c = if c == "ok" { "edwards-ok" } else { c };
    match c {
        "unknown-curve" => Some([
            s.rng.pick(&[2, 3, 4, 7, 0x80, 0x81, 0x84, 1 << 40]),
            A,
            0,
            0,
            0,
        ]),
        "point-oob" => Some([s.rng.pick(&CURVES), OOB, 0, 0, 0]),
        _ => {
            if let Some(k) = c.strip_prefix("bls-") {
                let id = if k == "x-zero" {
                    s.rng.pick(&[5, 0x85])
                } else {
                    s.rng.pick(&[5, 0x85, 6, 0x86])
                };
                let (g2, be) = blsg(id)?;
                let p = bls_input(s.rng, g2, be, k);
                s.put(A, &p);
                return Some([id, A, 0, 0, 0]);
            }
            let (l, r) = split_class(c, &labels())?;
            let id = curve_of(l);
            let p = point(s.rng, id, r == "ok");
            s.put(A, &p);
            Some([id, A, 0, 0, 0])
        }
    }
}

fn sweep_group(s: &mut SweepCtx, c: &str) -> Option<[u64; 5]> {
    let c = if c == "ok" { "edwards-add-ok" } else { c };
    let (mut l, mut r, mut res) = (A, B, RES);
    let (id, op, ok) = match c {
        "unknown-curve" => {
            return Some([s.rng.pick(&[2, 3, 4, 7, 0x80, 0x84]), 0, A, B, RES]);
        }
        "unknown-op-25519" => return Some([s.rng.below(2), 3 + s.rng.below(100), A, B, RES]),
        "unknown-op-bls" => {
            return Some([
                s.rng.pick(&[5, 6, 0x85, 0x86]),
                3 + s.rng.below(100),
                A,
                B,
                RES,
            ])
        }
        "left-oob" => {
            l = OOB;
            (s.rng.pick(&CURVES), 0, true)
        }
        "right-oob" => {
            r = OOB;
            (s.rng.pick(&CURVES), 1, true)
        }
        "result-oob" => {
            res = OOB;
            (0, 0, true)
        }
        "result-read-only" => {
            res = ro(s, 32);
            (1, 2, true)
        }
        _ if c.starts_with("bls-") => {
            let id = s.rng.pick(&[5, 0x85, 6, 0x86]);
            let (g2, be) = blsg(id)?;
            let pt = |s: &mut SweepCtx, k: &str| bls_input(s.rng, g2, be, k);
            let side = s.rng.chance(1, 2);
            let (op, left, right) = match c {
                "bls-identity" => {
                    let (x, y) = (pt(s, "identity"), pt(s, "valid"));
                    let (x, y) = if side { (x, y) } else { (y, x) };
                    (s.rng.below(2), x, y)
                }
                "bls-torsion-add" => {
                    let (x, y) = (pt(s, "torsion"), pt(s, "valid"));
                    let (x, y) = if side { (x, y) } else { (y, x) };
                    (s.rng.below(2), x, y)
                }
                "bls-x-zero-add" => {
                    let id = s.rng.pick(&[5, 0x85]);
                    let be = id == 0x85;
                    let (x, y) = (
                        bls_input(s.rng, false, be, "x-zero"),
                        bls_input(s.rng, false, be, "valid"),
                    );
                    let (x, y) = if side { (x, y) } else { (y, x) };
                    s.put(A, &x);
                    s.put(B, &y);
                    return Some([id, s.rng.below(2), A, B, RES]);
                }
                "bls-torsion-mul" => (2, bls_scalar(s.rng), pt(s, "torsion")),
                "bls-scalar-noncanonical" => {
                    let mut r = unhex(BLS_R);
                    if s.rng.chance(1, 2) {
                        r = vec![0xff; 32];
                    }
                    if !be {
                        r.reverse();
                    }
                    (2, r, pt(s, "valid"))
                }
                "bls-sub-identity-left" => (1, pt(s, "identity"), pt(s, "valid")),
                "bls-double" | "bls-inverse" => {
                    let p = pt(s, "valid");
                    (if c == "bls-double" { 0 } else { 1 }, p.clone(), p)
                }
                _ => return None,
            };
            s.put(A, &left);
            s.put(B, &right);
            return Some([id, op, A, B, RES]);
        }
        _ => {
            let (lab, rest) = split_class(c, &labels())?;
            let (op, res) = rest.split_once('-')?;
            let op = OPS.iter().position(|o| *o == op)? as u64;
            (curve_of(lab), op, res == "ok")
        }
    };
    // one invalid input: which one, at random
    let bad_left = !ok && s.rng.chance(1, 2);
    let left = if op == 2 {
        scalar(s.rng, id, !(bad_left && id < 2))
    } else {
        point(s.rng, id, !bad_left)
    };
    let right = point(s.rng, id, ok || (bad_left && id < 2));
    s.put(A, &left);
    s.put(B, &right);
    Some([id, op, l, r, res])
}

fn sweep_msm(s: &mut SweepCtx, c: &str) -> Option<[u64; 5]> {
    let c = if c == "ok" { "edwards-ok" } else { c };
    let mut n = 1 + s.rng.below(4);
    let id = if c.starts_with("ristretto") {
        1
    } else if c.starts_with("edwards") {
        0
    } else {
        s.rng.below(2)
    };
    let (mut sa, mut pa, mut res) = (A, B, RES);
    let mut sc: Vec<u8> = Vec::new();
    let mut pt: Vec<u8> = Vec::new();
    for _ in 0..n {
        sc.extend(ed_scalar(s.rng));
        pt.extend(ed_point(s.rng, id == 1));
    }
    match c {
        "edwards-ok" | "ristretto-ok" => {}
        "edwards-invalid" | "ristretto-invalid" => {
            let k = s.rng.below(n) as usize;
            if s.rng.chance(1, 2) {
                sc[32 * k + 31] |= 0xf0;
            } else {
                pt[32 * k..32 * k + 32].copy_from_slice(&ed_bad(s.rng, id == 1));
            }
        }
        "empty" => n = 0,
        "too-long" => n = 513 + s.rng.below(1 << 30),
        "unknown-curve" => return Some([s.rng.pick(&[2, 4, 5, 6]), A, B, n, RES]),
        "scalars-oob" => sa = OOB,
        "points-oob" => pa = OOB,
        "result-oob" => res = OOB,
        _ => return None,
    }
    s.put(A, &sc);
    s.put(B, &pt);
    Some([id, sa, pa, n, res])
}

fn sweep_decompress(s: &mut SweepCtx, c: &str) -> Option<[u64; 5]> {
    let c = if c == "ok" { "g1-le-ok" } else { c };
    let (mut pa, mut res) = (A, RES);
    let (id, ok) = match c {
        "unknown-curve" => return Some([s.rng.pick(&[0, 1, 4, 7, 0x84]), A, RES, 0, 0]),
        "point-oob" => {
            pa = OOB;
            (s.rng.pick(&[5, 6, 0x85, 0x86]), true)
        }
        "result-oob" => {
            res = OOB;
            (s.rng.pick(&[5, 6, 0x85, 0x86]), true)
        }
        _ if c.starts_with("bls-") => {
            let k = &c[4..];
            let id = if k == "x-zero" {
                s.rng.pick(&[5, 0x85])
            } else {
                s.rng.pick(&[5, 0x85, 6, 0x86])
            };
            let (g2, be) = blsg(id)?;
            let b = bls_comp_input(s.rng, g2, be, k);
            s.put(A, &b);
            return Some([id, A, RES, 0, 0]);
        }
        _ => {
            let (l, r) = split_class(c, &["g1-le", "g1-be", "g2-le", "g2-be"])?;
            (curve_of(l), r == "ok")
        }
    };
    let g2 = id & 0x7f == 6;
    let comp = if ok {
        bls_point(s.rng, g2, id & 0x80 != 0).1
    } else {
        bls_bad(s.rng, if g2 { 96 } else { 48 })
    };
    s.put(A, &comp);
    Some([id, pa, res, 0, 0])
}

fn sweep_pairing_map(s: &mut SweepCtx, c: &str) -> Option<[u64; 5]> {
    let c = if c == "ok" { "le-ok" } else { c };
    let be = c == "be-ok" || (c != "le-ok" && s.rng.chance(1, 2));
    let mut n = 1 + s.rng.below(2);
    let (mut g1a, mut g2a, mut res) = (A, B, RES);
    match c {
        "le-ok" | "be-ok" | "invalid" | "identity" | "torsion" => {}
        "max" => n = 8,
        "empty" => n = 0,
        "too-many" => n = 9,
        "unknown-curve" => return Some([s.rng.pick(&[0, 1, 5, 6, 0x85]), 1, A, B, RES]),
        "g1-oob" => g1a = OOB,
        "g2-oob" => g2a = OOB,
        "result-oob" => res = OOB,
        _ => return None,
    }
    let mut g1s = Vec::new();
    let mut g2s = Vec::new();
    for _ in 0..n {
        g1s.extend(bls_point(s.rng, false, be).0);
        g2s.extend(bls_point(s.rng, true, be).0);
    }
    if c == "invalid" || c == "identity" || c == "torsion" {
        let kind = if c == "invalid" { None } else { Some(c) };
        let k = s.rng.below(n) as usize;
        if s.rng.chance(1, 2) {
            let p = match kind {
                Some(kind) => bls_input(s.rng, false, be, kind),
                None => bls_bad(s.rng, 96),
            };
            g1s[96 * k..96 * k + 96].copy_from_slice(&p);
        } else {
            let p = match kind {
                Some(kind) => bls_input(s.rng, true, be, kind),
                None => bls_bad(s.rng, 192),
            };
            g2s[192 * k..192 * k + 192].copy_from_slice(&p);
        }
    }
    s.put(A, &g1s);
    s.put(B, &g2s);
    Some([if be { 0x84 } else { 4 }, n, g1a, g2a, res])
}

/// A valid big-endian input of a bn254 group operation (`op & 0x7f`).
fn bn_input(rng: &mut Rng, op: u64) -> Vec<u8> {
    match op & 0x7f {
        0 => [bn_g1(rng), bn_g1(rng)].concat(),
        4 => {
            let t = rng.chance(1, 2);
            let p = if t { bn_g2_twist(rng) } else { bn_g2(rng) };
            [p, bn_g2(rng)].concat()
        }
        2 => [bn_g1(rng), bn_scalar(rng)].concat(),
        6 => [bn_g2(rng), bn_scalar(rng)].concat(),
        _ => {
            let n = 1 + rng.below(2);
            (0..n)
                .flat_map(|_| [bn_g1(rng), bn_g2(rng)].concat())
                .collect()
        }
    }
}

/// Big-endian bn254 group-op input to the byte order of `op`.
fn bn_to(op: u64, be_input: &[u8]) -> Vec<u8> {
    if op & 0x80 == 0 {
        return be_input.to_vec();
    }
    match op & 0x7f {
        0 => rev_chunks(be_input, 32),
        4 => rev_chunks(be_input, 64),
        2 => rev_chunks(be_input, 32),
        6 => [
            rev_chunks(&be_input[..128], 64),
            rev_chunks(&be_input[128..], 32),
        ]
        .concat(),
        _ => be_input
            .chunks(192)
            .flat_map(|ch| [rev_chunks(&ch[..64], 32), rev_chunks(&ch[64..], 64)].concat())
            .collect(),
    }
}

fn sweep_bn_group(s: &mut SweepCtx, c: &str) -> Option<[u64; 5]> {
    let c = if c == "ok" { "g1-add-be-ok" } else { c };
    let (mut ia, mut res) = (A, RES);
    let (op, input) = match c {
        "unknown-op" => {
            let op = s.rng.pick(&[1, 5, 7, 0x81, 0x85, 0x100, 1 << 33]);
            (op, s.rng.bytes(64))
        }
        "g1-add-be-short" => {
            // P + O with O's zero bytes cut off (the padding restores them)
            let k = 64 + s.rng.below(64) as usize;
            (
                0,
                bn_g1(s.rng)[..]
                    .iter()
                    .copied()
                    .chain(std::iter::repeat(0))
                    .take(k)
                    .collect(),
            )
        }
        "g1-mul-be-short" => {
            // a scalar whose low-order (last) bytes are zero, cut off
            let mut k = bn_scalar(s.rng);
            k[16..].iter_mut().for_each(|b| *b = 0);
            let i = [bn_g1(s.rng), k].concat();
            (2, i[..80 + s.rng.below(16) as usize].to_vec())
        }
        "pairing-empty" => (s.rng.pick(&[3, 0x83]), Vec::new()),
        "pairing-identity" | "pairing-many" => {
            let n = if c == "pairing-many" {
                4 + s.rng.below(3)
            } else {
                1 + s.rng.below(3)
            };
            let mut i: Vec<u8> = (0..n)
                .flat_map(|_| [bn_g1(s.rng), bn_g2(s.rng)].concat())
                .collect();
            if c == "pairing-identity" {
                let k = 192 * s.rng.below(n) as usize;
                let (a, l) = if s.rng.chance(1, 2) {
                    (0, 64)
                } else {
                    (64, 128)
                };
                i[k + a..k + a + l].iter_mut().for_each(|b| *b = 0);
            }
            let op = s.rng.pick(&[3, 0x83]);
            (op, bn_to(op, &i))
        }
        "pairing-one" => {
            let p = bn_g1(s.rng);
            let q = bn_g2(s.rng);
            let neg = [p[..32].to_vec(), bn_neg_y(&p[32..])].concat();
            let i = [p, q.clone(), neg, q].concat();
            let op = s.rng.pick(&[3, 0x83]);
            (op, bn_to(op, &i))
        }
        "result-oob" => {
            res = OOB;
            (0x80, bn_to(0x80, &bn_input(s.rng, 0)))
        }
        "input-oob" => {
            ia = OOB;
            (0, bn_input(s.rng, 0))
        }
        _ => {
            let labels: Vec<_> = BN_OPS.iter().map(|o| bn_op(*o).unwrap().0).collect();
            let (l, r) = split_class(c, &labels)?;
            let op = *BN_OPS.iter().find(|o| bn_op(**o).unwrap().0 == l)?;
            let mut i = bn_to(op, &bn_input(s.rng, op));
            if r == "invalid" {
                match s.rng.below(3) {
                    // a length error
                    0 => i.push(0),
                    // a point off the curve or a coordinate out of range
                    _ => {
                        let k = s.rng.below(i.len().min(64) as u64) as usize;
                        i[k] ^= 1 + s.rng.below(255) as u8;
                    }
                }
                if op & 0x7f == 6 && s.rng.chance(1, 2) {
                    // on the curve, outside the subgroup
                    i = bn_to(op, &[bn_g2_twist(s.rng), bn_scalar(s.rng)].concat());
                }
            }
            (op, i)
        }
    };
    s.put(A, &input);
    Some([op, ia, input.len() as u64, res, 0])
}

fn sweep_bn_comp(s: &mut SweepCtx, c: &str) -> Option<[u64; 5]> {
    let c = if c == "ok" { "g1-compress-be-ok" } else { c };
    let (mut ia, mut res) = (A, RES);
    let (op, input) = match c {
        "unknown-op" => (s.rng.pick(&[4, 5, 0x84, 0x100]), s.rng.bytes(64)),
        "identity" => {
            let op = s.rng.pick(&COMP_OPS);
            (op, vec![0; comp_op(op).unwrap().1 as usize])
        }
        "bad-length" => {
            let op = s.rng.pick(&COMP_OPS);
            let n = comp_op(op).unwrap().1;
            {
                let k = (n + 1 + s.rng.below(8)) as usize;
                (op, s.rng.bytes(k))
            }
        }
        "result-oob" => {
            res = OOB;
            (0, bn_g1(s.rng))
        }
        "input-oob" => {
            ia = OOB;
            (0, bn_g1(s.rng))
        }
        _ => {
            let labels: Vec<_> = COMP_OPS.iter().map(|o| comp_op(*o).unwrap().0).collect();
            let (l, r) = split_class(c, &labels)?;
            let op = *COMP_OPS.iter().find(|o| comp_op(**o).unwrap().0 == l)?;
            let le = op & 0x80 != 0;
            let g2 = op & 0x7f >= 2;
            let p = if g2 { bn_g2(s.rng) } else { bn_g1(s.rng) };
            let compress = op & 1 == 0;
            let mut i = if compress {
                p
            } else if g2 {
                bnc::alt_bn128_g2_compress_be(&p).unwrap().to_vec()
            } else {
                bnc::alt_bn128_g1_compress_be(&p).unwrap().to_vec()
            };
            if le {
                i = rev_chunks(&i, if g2 { 64 } else { 32 });
            }
            if r == "invalid" {
                // a coordinate out of range or both flags set (compress); an x
                // without a curve point (decompress)
                let top = if le {
                    if g2 {
                        63
                    } else {
                        31
                    }
                } else {
                    0
                };
                if compress || s.rng.chance(1, 2) {
                    i[top] |= 0xc0;
                } else {
                    loop {
                        let mut x = s.rng.bytes(i.len());
                        x[top] &= 0x1f;
                        let bad = match (g2, le) {
                            (false, false) => bnc::alt_bn128_g1_decompress_be(&x).is_err(),
                            (false, true) => bnc::alt_bn128_g1_decompress_le(&x).is_err(),
                            (true, false) => bnc::alt_bn128_g2_decompress_be(&x).is_err(),
                            (true, true) => bnc::alt_bn128_g2_decompress_le(&x).is_err(),
                        };
                        if bad {
                            i = x;
                            break;
                        }
                    }
                }
            } else if s.rng.chance(1, 4) && compress {
                // the infinity flag on a well-formed point
                i[if le {
                    if g2 {
                        127
                    } else {
                        63
                    }
                } else if g2 {
                    64
                } else {
                    32
                }] |= 0x40;
            }
            (op, i)
        }
    };
    s.put(A, &input);
    Some([op, ia, input.len() as u64, res, 0])
}

fn sweep_modexp(s: &mut SweepCtx, c: &str) -> Option<[u64; 5]> {
    let rng = &mut *s.rng;
    let mut bl = 1 + rng.below(32);
    let mut el = 1 + rng.below(32);
    let mut ml = 1 + rng.below(32);
    match c {
        "long-exponent" => el = 33 + rng.below(200),
        "wide" => {
            bl = 65 + rng.below(400);
            ml = 65 + rng.below(400);
        }
        _ => {}
    }
    let base = rng.bytes(bl as usize);
    let mut exp = rng.bytes(el as usize);
    let mut modulus = rng.bytes(ml as usize);
    modulus[0] |= 1;
    if modulus[0] == 1 && modulus[1..].iter().all(|b| *b == 0) {
        modulus[0] = 3;
    }
    match c {
        "exponent-zero" => exp.iter_mut().for_each(|b| *b = 0),
        "exponent-one" => {
            exp.iter_mut().for_each(|b| *b = 0);
            exp[0] = 1;
        }
        "invalid-modulus" => {
            if rng.chance(1, 2) {
                modulus[0] &= 0xfe;
            } else {
                modulus.iter_mut().for_each(|b| *b = 0);
                modulus[0] = rng.below(2) as u8;
            }
        }
        _ => {}
    }
    let (b_at, e_at, m_at) = (A, A + 0x300, A + 0x600);
    let mut p = [b_at, bl, e_at, el, m_at, ml];
    let (mut pa, mut res) = (PARAMS, RES);
    match c {
        "too-long" => p[1 + 2 * rng.below(3) as usize] = 513 + rng.below(1 << 20),
        "params-oob" => pa = OOB,
        "params-misaligned" => pa = PARAMS + 1 + rng.below(7),
        "exponent-oob" => p[2] = OOB,
        "base-oob" => p[0] = OOB,
        "modulus-oob" => p[4] = OOB,
        "result-oob" => res = OOB,
        _ => {}
    }
    s.put(b_at, &base);
    s.put(e_at, &exp);
    s.put(m_at, &modulus);
    let pb: Vec<u8> = p.iter().flat_map(|x| x.to_le_bytes()).collect();
    s.put(PARAMS, &pb);
    if pa != PARAMS && pa != OOB {
        s.put(pa, &pb);
    }
    Some([pa, res, 0, 0, 0])
}

fn sweep_poseidon(s: &mut SweepCtx, c: &str) -> Option<[u64; 5]> {
    let c = if c == "ok" { "be-ok" } else { c };
    let rng = &mut *s.rng;
    let mut n = 1 + rng.below(3);
    let mut endian = rng.below(2);
    let mut params = 0;
    let (mut va, mut res) = (PARAMS, RES);
    let mut vals: Vec<Vec<u8>> = (0..12)
        .map(|_| {
            // light-poseidon takes 32-byte inputs below the modulus
            let mut v = rng.bytes(32);
            let k = v.len();
            v[0] &= 0x1f;
            v[k - 1] &= 0x1f;
            v
        })
        .collect();
    let mut val_at: Vec<u64> = (0..12).map(|i| A + 64 * i).collect();
    let q = unhex(BN_R);
    let to = |v: &[u8], e: u64| {
        let mut v = v.to_vec();
        if e == 1 {
            v.reverse();
        }
        v
    };
    match c {
        _ if c.starts_with('n') && c.ends_with("-ok") => {
            n = c[1..c.len() - 3].parse().ok()?;
        }
        "bad-length" => {
            let k = rng.below(n) as usize;
            let l = rng.pick(&[0usize, 1, 31, 33, 64]);
            vals[k] = rng.bytes(l);
            if l > 0 {
                vals[k][0] = 0;
            }
        }
        "too-large" => vals[rng.below(n) as usize] = to(&q, endian),
        "max-value" => {
            let mut m = q.clone();
            m[31] -= 1;
            vals[rng.below(n) as usize] = to(&m, endian);
        }
        "be-ok" => endian = 0,
        "le-ok" => endian = 1,
        "invalid" => vals[rng.below(n) as usize] = vec![0xff; 32],
        "empty" => n = 0,
        "bad-params" => params = 1 + rng.below(1 << 40),
        "bad-endianness" => endian = 2 + rng.below(1 << 40),
        "too-many" => n = 13 + rng.below(1 << 20),
        "result-oob" => res = OOB,
        "vals-oob" => va = OOB,
        "vals-misaligned" => va = PARAMS + 4,
        "val-oob" => val_at[rng.below(n) as usize] = OOB,
        _ => return None,
    }
    let mut desc = Vec::new();
    for i in 0..12 {
        s.put(A + 64 * i as u64, &vals[i]);
        desc.extend(val_at[i].to_le_bytes());
        desc.extend((vals[i].len() as u64).to_le_bytes());
    }
    s.put(if va == PARAMS + 4 { va } else { PARAMS }, &desc);
    Some([params, endian, va, n, res])
}

/* ------------------------------------------------------------------------ */
/* Random calls.                                                            */
/* ------------------------------------------------------------------------ */

/// Store `bytes` at `addr` (`lddw`/`stxdw`, 8 bytes at a time, the last
/// chunk zero-padded).
fn emit_bytes(a: &mut Asm, addr: u64, bytes: &[u8]) {
    a.lddw(9, addr);
    for (i, w) in bytes.chunks(8).enumerate() {
        let mut b = [0u8; 8];
        b[..w.len()].copy_from_slice(w);
        a.lddw(0, u64::from_le_bytes(b));
        a.i(ins(0x7b, 9, 0, 8 * i as i16, 0));
    }
}

/// A random kind of BLS12-381 input of G1 / G2 (`g2`), mostly valid.
fn bls_random_kind(rng: &mut Rng, comp: bool, g2: bool) -> &'static str {
    if rng.chance(2, 3) {
        return "valid";
    }
    let k = if comp {
        rng.pick(&BLS_COMP_KINDS)
    } else {
        rng.pick(&BLS_POINT_KINDS)
    };
    // `x = 0` is a G1 case
    if g2 && k == "x-zero" {
        "valid"
    } else {
        k
    }
}

/// A random call of the group's syscalls: inputs stored in the entry frame,
/// valid most of the time; pointers sometimes random. The BLS12-381 and
/// pairing calls use the lower part of the frame (`big`), for their larger
/// inputs.
fn random(rng: &mut Rng, a: &mut Asm, lay: &Layout) {
    let base = STACK_TOP_FRAME - 1024;
    let (inp, inp2, res) = (base, base + 256, base + 768);
    let big = STACK_TOP_FRAME - 4096 + 64;
    if rng.chance(1, 3) {
        random_heavy(rng, a, lay, big);
        return;
    }
    let p = |rng: &mut Rng, good: u64, n: u64| {
        if rng.chance(7, 8) {
            good
        } else {
            ptr(rng, lay, n)
        }
    };
    let (h, args) = match rng.below(8) {
        0 => {
            let id = rng.pick(&[0, 1, 0, 1, 5, 0x85, 9]);
            let ok = rng.chance(2, 3);
            let pt = if id < 2 || id == 9 {
                point(rng, id.min(1), ok)
            } else {
                point(rng, id, ok)
            };
            emit_bytes(a, inp, &pt);
            (VALIDATE, [id, p(rng, inp, 32), 0, 0, 0])
        }
        1 => {
            let id = rng.below(2);
            let op = rng.pick(&[0, 1, 2, 2, 3]);
            let l = if op == 2 {
                {
                    let ok = rng.chance(5, 6);
                    scalar(rng, id, ok)
                }
            } else {
                {
                    let ok = rng.chance(5, 6);
                    point(rng, id, ok)
                }
            };
            emit_bytes(a, inp, &l);
            let ok = rng.chance(5, 6);
            emit_bytes(a, inp2, &point(rng, id, ok));
            (
                GROUP_OP,
                [id, op, p(rng, inp, 32), p(rng, inp2, 32), p(rng, res, 32)],
            )
        }
        2 => {
            let id = rng.below(2);
            let n = rng.below(3);
            let mut sc = Vec::new();
            let mut pt = Vec::new();
            for _ in 0..n {
                sc.extend(ed_scalar(rng));
                pt.extend(ed_point(rng, id == 1));
            }
            emit_bytes(a, inp, &sc);
            emit_bytes(a, inp2, &pt);
            (
                MSM,
                [id, p(rng, inp, 64), p(rng, inp2, 64), n, p(rng, res, 32)],
            )
        }
        3 => {
            let op = rng.pick(&[0, 0x80, 2, 0x82]);
            let mut i = bn_to(op, &bn_input(rng, op));
            if rng.chance(1, 4) {
                let k = rng.below(i.len() as u64) as usize;
                i[k] ^= 1;
            }
            emit_bytes(a, inp, &i);
            let len = if rng.chance(7, 8) {
                i.len() as u64
            } else {
                rng.below(200)
            };
            (BN_GROUP, [op, p(rng, inp, len), len, p(rng, res, 64), 0])
        }
        4 => {
            let op = rng.pick(&[0, 0x80, 1, 0x81, 2, 0x82]);
            let g2 = op & 0x7f == 2;
            let pnt = if g2 { bn_g2(rng) } else { bn_g1(rng) };
            let mut i = if op & 0x7f == 1 {
                bnc::alt_bn128_g1_compress_be(&pnt).unwrap().to_vec()
            } else {
                pnt
            };
            if op & 0x80 != 0 {
                i = rev_chunks(&i, if g2 { 64 } else { 32 });
            }
            if rng.chance(1, 4) {
                let k = rng.below(i.len() as u64) as usize;
                i[k] ^= 0x40;
            }
            emit_bytes(a, inp, &i);
            (
                BN_COMP,
                [op, p(rng, inp, 64), i.len() as u64, p(rng, res, 64), 0],
            )
        }
        5 => {
            let (bl, el, ml) = (1 + rng.below(16), rng.below(16), 1 + rng.below(16));
            let mut m = rng.bytes(ml as usize);
            m[0] |= if rng.chance(7, 8) { 1 } else { 0 };
            emit_bytes(a, inp, &rng.bytes(bl as usize));
            emit_bytes(a, inp + 64, &rng.bytes(el as usize));
            emit_bytes(a, inp + 128, &m);
            let params = [inp, bl, inp + 64, el, inp + 128, ml];
            let pb: Vec<u8> = params.iter().flat_map(|x| x.to_le_bytes()).collect();
            emit_bytes(a, inp2, &pb);
            (MODEXP, [p(rng, inp2, 48), p(rng, res, 16), 0, 0, 0])
        }
        6 => {
            let n = rng.below(3);
            let mut desc = Vec::new();
            for i in 0..n {
                let k = if rng.chance(7, 8) { 32 } else { 31 };
                let mut v = rng.bytes(k);
                let k = v.len();
                v[0] &= 0x1f;
                v[k - 1] &= 0x1f;
                emit_bytes(a, inp + 32 * i, &v);
                desc.extend((inp + 32 * i).to_le_bytes());
                desc.extend((v.len() as u64).to_le_bytes());
            }
            emit_bytes(a, inp2, &desc);
            let e = if rng.chance(7, 8) { rng.below(2) } else { 2 };
            (POSEIDON, [0, e, p(rng, inp2, 32), n, p(rng, res, 32)])
        }
        _ => {
            let ok = rng.chance(3, 4);
            let (hash, id, sig) = secp_sig(rng, ok);
            emit_bytes(a, inp, &hash);
            emit_bytes(a, inp2, &sig);
            (
                SECP,
                [
                    p(rng, inp, 32),
                    id as u64,
                    p(rng, inp2, 64),
                    p(rng, res, 64),
                    0,
                ],
            )
        }
    };
    for (k, v) in args.iter().enumerate() {
        a.lddw(1 + k as u8, *v);
    }
    a.syscall(h);
}

/// A random BLS12-381 operation, pairing or wide Poseidon call, its inputs
/// from `big` on (under 3 KiB).
fn random_heavy(rng: &mut Rng, a: &mut Asm, lay: &Layout, big: u64) {
    let (x, y, res) = (big, big + 800, big + 2000);
    let p = |rng: &mut Rng, good: u64, n: u64| {
        if rng.chance(9, 10) {
            good
        } else {
            ptr(rng, lay, n)
        }
    };
    let id = rng.pick(&[5, 0x85, 6, 0x86]);
    let (g2, be) = blsg(id).unwrap();
    let n = if g2 { 192 } else { 96 };
    let (h, args) = match rng.below(6) {
        0 => {
            let k = bls_random_kind(rng, false, g2);
            emit_bytes(a, x, &bls_input(rng, g2, be, k));
            (VALIDATE, [id, p(rng, x, n), 0, 0, 0])
        }
        1 => {
            let op = rng.below(3);
            let l = if op == 2 {
                if rng.chance(7, 8) {
                    bls_scalar(rng)
                } else {
                    vec![0xff; 32]
                }
            } else {
                let k = bls_random_kind(rng, false, g2);
                bls_input(rng, g2, be, k)
            };
            let k = bls_random_kind(rng, false, g2);
            emit_bytes(a, x, &l);
            emit_bytes(a, y, &bls_input(rng, g2, be, k));
            (
                GROUP_OP,
                [id, op, p(rng, x, n), p(rng, y, n), p(rng, res, n)],
            )
        }
        2 => {
            let k = bls_random_kind(rng, true, g2);
            emit_bytes(a, x, &bls_comp_input(rng, g2, be, k));
            (DECOMPRESS, [id, p(rng, x, n / 2), p(rng, res, n), 0, 0])
        }
        3 => {
            let m = rng.below(3);
            let be = rng.chance(1, 2);
            let mut g1s = Vec::new();
            let mut g2s = Vec::new();
            for _ in 0..m {
                let k = bls_random_kind(rng, false, false);
                g1s.extend(bls_input(rng, false, be, k));
                let k = bls_random_kind(rng, false, true);
                g2s.extend(bls_input(rng, true, be, k));
            }
            emit_bytes(a, x, &g1s);
            emit_bytes(a, y, &g2s);
            let curve = if be { 0x84 } else { 4 };
            (
                PAIRING_MAP,
                [
                    curve,
                    m,
                    p(rng, x, 96 * m),
                    p(rng, y, 192 * m),
                    p(rng, res, 576),
                ],
            )
        }
        4 => {
            let m = 1 + rng.below(3);
            let mut i: Vec<u8> = (0..m)
                .flat_map(|_| [bn_g1(rng), bn_g2(rng)].concat())
                .collect();
            if rng.chance(1, 3) {
                // P, Q, -P, Q: the product is 1
                let pt = bn_g1(rng);
                let q = bn_g2(rng);
                let neg = [pt[..32].to_vec(), bn_neg_y(&pt[32..])].concat();
                i = [pt, q.clone(), neg, q].concat();
            }
            if rng.chance(1, 6) {
                let k = rng.below(i.len() as u64) as usize;
                i[k] ^= 1;
            }
            let op = rng.pick(&[3, 0x83]);
            let i = bn_to(op, &i);
            emit_bytes(a, x, &i);
            let len = i.len() as u64;
            (BN_GROUP, [op, p(rng, x, len), len, p(rng, res, 32), 0])
        }
        _ => {
            let m = rng.below(13);
            let mut desc = Vec::new();
            for i in 0..m {
                let k = if rng.chance(15, 16) { 32 } else { 33 };
                let mut v = rng.bytes(k);
                v[0] &= 0x1f;
                v[k - 1] &= 0x1f;
                emit_bytes(a, x + 40 * i, &v);
                desc.extend((x + 40 * i).to_le_bytes());
                desc.extend((v.len() as u64).to_le_bytes());
            }
            emit_bytes(a, y, &desc);
            let e = rng.below(2);
            (POSEIDON, [0, e, p(rng, y, 16 * m), m, p(rng, res, 32)])
        }
    };
    for (k, v) in args.iter().enumerate() {
        a.lddw(1 + k as u8, *v);
    }
    a.syscall(h);
}
