//! Differential test of the Lean v3 ELF loader (`Sbpf.loadElf`, `Sbpf/Elf.lean`, run
//! through `sbpf-run`'s `{"elf": hex}` mode) against `Executable::load` followed by
//! `RequisiteVerifier` (solana-sbpf 0.23.0, the runtime's loader config).
//!
//! Cases are valid ELFs (`elf::build`'s layout, optionally with extra program
//! headers) carrying a generated program and rodata, then mutated: header fields,
//! program-header fields, file length, entry, opcodes, registers, immediates, jump
//! offsets and `lddw` halves. Both sides must agree on accept/reject and the error
//! kind (the Rust `Debug` text); on accept on the text bytes and vaddr, the rodata
//! bytes and vaddr, the rodata's host alignment, the text's offset relative to the
//! rodata and the entry pc. `e_flags ∈ {0, 1, 2}` (the lenient parser, not modelled)
//! is skipped and counted.
//!
//! Coverage: every outcome kind in `KINDS` must be reached by an agreeing case.
//! A directed ELF per kind (`directed`) runs before the generated ones and must
//! reach its own kind, so the gate holds for every seed.

use std::{
    collections::BTreeMap,
    path::Path,
    sync::{Arc, Mutex},
};

use serde_json::json;
use solana_sbpf::{elf::Executable, error::EbpfError, verifier::RequisiteVerifier};

use crate::{
    coverage,
    difftest::{hexser, Model},
    elf::TEXT_VADDR,
    generate::{self, Rng},
    vm::{self, Ctx, Loaders},
};

/// What loading gives: the accepted layout, or the error's kind.
#[derive(Debug, PartialEq, Eq)]
pub enum Outcome {
    Ok {
        text: Vec<u8>,
        text_vaddr: u64,
        rodata: Vec<u8>,
        rodata_vaddr: u64,
        rodata_host_off: u64,
        /// text offset - rodata offset in the (aligned copy of the) file.
        text_minus_rodata: i64,
        entry: u64,
    },
    Err(String),
    /// `e_flags` 0..2 (model: lenient parser not modelled).
    Lenient,
}

/// `Executable::load` + `RequisiteVerifier`, as the program cache does
/// (rt/program_cache_entry.rs:207-216).
pub fn reference(elf: &[u8], loaders: &Loaders) -> Outcome {
    let exe = match Executable::<Ctx>::load(elf, loaders.exact.clone()) {
        Ok(e) => e,
        Err(e) => return Outcome::Err(format!("load: {e:?}")),
    };
    match exe.verify::<RequisiteVerifier>() {
        Ok(()) => {}
        Err(EbpfError::VerifierError(v)) => return Outcome::Err(format!("verify: {v:?}")),
        Err(e) => return Outcome::Err(format!("verify (other): {e:?}")),
    }
    let (text_vaddr, text) = exe.get_text_bytes();
    let ro = exe.get_ro_region();
    let ro_ptr = ro.host_buffer().ptr() as *const u8 as usize;
    // SAFETY: the region borrows the executable's ELF bytes, alive here.
    let rodata = unsafe { std::slice::from_raw_parts(ro_ptr as *const u8, ro.len()) }.to_vec();
    Outcome::Ok {
        text: text.to_vec(),
        text_vaddr,
        rodata,
        rodata_vaddr: ro.vm_addr_range().start,
        rodata_host_off: (ro_ptr % 16) as u64,
        text_minus_rodata: text.as_ptr() as i64 - ro_ptr as i64,
        entry: exe.get_entrypoint_instruction_offset() as u64,
    }
}

/// The model's outcome for `elf`.
pub fn model(m: &mut Model, elf: &[u8]) -> Result<Outcome, String> {
    let v = m.request(&json!({ "elf": hexser::encode(elf) }))?;
    let n = |k: &str| v[k].as_u64().ok_or(format!("model: no {k} in {v}"));
    let h = |k: &str| hexser::decode(v[k].as_str().ok_or(format!("model: no {k} in {v}"))?);
    match v["status"].as_str() {
        Some("ok") => Ok(Outcome::Ok {
            text: h("text")?,
            text_vaddr: n("text_vaddr")?,
            rodata: h("rodata")?,
            rodata_vaddr: n("rodata_vaddr")?,
            rodata_host_off: n("rodata_host_off")?,
            text_minus_rodata: n("text_offset")? as i64 - n("rodata_offset")? as i64,
            entry: n("entry")?,
        }),
        Some("error") => Ok(Outcome::Err(
            v["kind"].as_str().ok_or("model: no kind")?.to_string(),
        )),
        Some("lenient") => Ok(Outcome::Lenient),
        _ => Err(format!("model: bad outcome {v}")),
    }
}

/// The coverage class of an outcome: `ok`, `ok-rodata`, `ok-hostoff8`, or the
/// error variant without its fields (`verify: JumpOutOfCode`).
pub fn kind(o: &Outcome) -> String {
    match o {
        Outcome::Ok {
            rodata,
            rodata_host_off,
            ..
        } => {
            if rodata.is_empty() {
                "ok".into()
            } else if *rodata_host_off != 0 {
                "ok-hostoff8".into()
            } else {
                "ok-rodata".into()
            }
        }
        Outcome::Err(e) => e.split('(').next().unwrap_or(e).to_string(),
        Outcome::Lenient => "lenient".into(),
    }
}

/// The outcome kinds the generated cases must reach (each by an agreeing
/// case). Not reachable after a successful load, so not required:
/// `ProgramLengthNotMultiple`, `NoProgram` (the program header guarantees a
/// non-empty multiple of 8) and the verifier's final `JumpOutOfCode(ptr, ptr)`.
pub const KINDS: &[&str] = &[
    "ok",
    "ok-rodata",
    "ok-hostoff8",
    "load: ValueOutOfBounds",
    "load: UnsupportedSBPFVersion",
    "load: FailedToParse",
    "load: InvalidProgramHeader",
    "verify: DivisionByZero",
    "verify: UnsupportedLEBEArgument",
    "verify: LDDWCannotBeLast",
    "verify: IncompleteLDDW",
    "verify: JumpOutOfCode",
    "verify: JumpToMiddleOfLDDW",
    "verify: InvalidSourceRegister",
    "verify: CannotWriteR10",
    "verify: InvalidDestinationRegister",
    "verify: UnknownOpCode",
    "verify: ShiftWithOverflow",
    "verify: InvalidRegister",
];

const EHDR: usize = 64;
const PHDR: usize = 56;

/// A v3 ELF as `elf::build` lays it out, with `extra` more program headers
/// (random contents) after the real ones, which shift the segments.
pub fn build(rng: &mut Rng, text: &[u8], rodata: &[u8], entry: u64, extra: usize) -> Vec<u8> {
    let real = if rodata.is_empty() { 1 } else { 2 };
    let phnum = real + extra;
    let data_start = EHDR + PHDR * phnum;
    let mut out = Vec::new();
    out.extend_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    out.extend_from_slice(&3u16.to_le_bytes());
    out.extend_from_slice(&247u16.to_le_bytes());
    out.extend_from_slice(&1u32.to_le_bytes());
    out.extend_from_slice(&(TEXT_VADDR + 8 * entry).to_le_bytes());
    out.extend_from_slice(&(EHDR as u64).to_le_bytes());
    out.extend_from_slice(&0u64.to_le_bytes());
    out.extend_from_slice(&3u32.to_le_bytes());
    out.extend_from_slice(&(EHDR as u16).to_le_bytes());
    out.extend_from_slice(&(PHDR as u16).to_le_bytes());
    out.extend_from_slice(&(phnum as u16).to_le_bytes());
    out.extend_from_slice(&[0; 6]);
    let phdr = |out: &mut Vec<u8>, flags: u32, offset: usize, vaddr: u64, size: usize| {
        out.extend_from_slice(&1u32.to_le_bytes());
        out.extend_from_slice(&flags.to_le_bytes());
        out.extend_from_slice(&(offset as u64).to_le_bytes());
        out.extend_from_slice(&vaddr.to_le_bytes());
        out.extend_from_slice(&vaddr.to_le_bytes());
        out.extend_from_slice(&(size as u64).to_le_bytes());
        out.extend_from_slice(&(size as u64).to_le_bytes());
        out.extend_from_slice(&0u64.to_le_bytes());
    };
    if !rodata.is_empty() {
        phdr(&mut out, 4, data_start, 0, rodata.len());
    }
    phdr(
        &mut out,
        1,
        data_start + rodata.len(),
        TEXT_VADDR,
        text.len(),
    );
    for _ in 0..extra {
        out.extend(rng.bytes(PHDR));
    }
    out.extend_from_slice(rodata);
    out.extend_from_slice(text);
    out
}

fn put(b: &mut [u8], o: usize, w: usize, v: u64) {
    if o + w <= b.len() {
        b[o..o + w].copy_from_slice(&v.to_le_bytes()[..w]);
    }
}

fn get(b: &[u8], o: usize, w: usize) -> u64 {
    if o + w > b.len() {
        return 0;
    }
    let mut x = [0u8; 8];
    x[..w].copy_from_slice(&b[o..o + w]);
    u64::from_le_bytes(x)
}

/// A value for a field that was `orig`: near it, a boundary, or random.
fn near(rng: &mut Rng, orig: u64, w: usize, file_len: u64) -> u64 {
    let mask = if w == 8 {
        u64::MAX
    } else {
        (1u64 << (8 * w)) - 1
    };
    let v = match rng.below(12) {
        0 => orig.wrapping_add(1),
        1 => orig.wrapping_sub(1),
        2 => orig.wrapping_add(8),
        3 => orig.wrapping_sub(8),
        4 => 0,
        5 => orig ^ (1 << rng.below(8 * w as u64)),
        6 => rng.pick(&[1, 2, 3, 4, 5, 56, 64, 247, 0x7f]),
        7 => file_len.wrapping_add(rng.below(17)).wrapping_sub(8),
        8 => rng.pick(&[
            1u64 << 32,
            (1 << 32) - 8,
            (1 << 32) + 8,
            u64::MAX,
            u64::MAX - 7,
        ]),
        9 => orig.wrapping_add(rng.below(64)).wrapping_sub(32),
        _ => rng.next(),
    };
    v & mask
}

/// Header fields: (offset, width).
const EHDR_FIELDS: &[(usize, usize)] = &[
    (0, 1),
    (1, 1),
    (2, 1),
    (3, 1),
    (4, 1),
    (5, 1),
    (6, 1),
    (7, 1),
    (8, 1),
    (9, 1),
    (15, 1),
    (16, 2),
    (18, 2),
    (20, 4),
    (24, 8),
    (32, 8),
    (40, 8),
    (48, 4),
    (52, 2),
    (54, 2),
    (56, 2),
    (58, 2),
    (60, 2),
    (62, 2),
];
/// Program-header fields: (offset in the header, width).
const PHDR_FIELDS: &[(usize, usize)] = &[
    (0, 4),
    (4, 4),
    (8, 8),
    (16, 8),
    (24, 8),
    (32, 8),
    (40, 8),
    (48, 8),
];

/// Mutate the instruction slots of `text` (in place, length kept).
fn mutate_text(rng: &mut Rng, text: &mut [u8]) {
    let slots = text.len() / 8;
    if slots == 0 {
        return;
    }
    let k = rng.below(slots as u64) as usize;
    let s = &mut text[8 * k..8 * k + 8];
    let opc = |rng: &mut Rng| rng.pick(coverage::OPCODES).0;
    match rng.below(11) {
        // any byte as opcode
        0 => s[0] = rng.next() as u8,
        // a valid opcode, fields kept
        1 => s[0] = opc(rng),
        // registers
        2 => {
            s[1] = if rng.chance(1, 2) {
                rng.next() as u8
            } else {
                (s[1] & 0xf0) | 10
            }
        }
        3 => s[1] = (rng.below(16) as u8) << 4 | (s[1] & 0x0f),
        // immediates of the checked classes
        4 | 10 => {
            s[0] = rng.pick(&[
                0x34, 0x94, 0x37, 0x97, 0x64, 0x74, 0xc4, 0x67, 0x77, 0xc7, 0xd4, 0xdc, 0x8d,
            ]);
            let imm: i32 = rng.pick(&[0, 1, 8, 16, 31, 32, 33, 63, 64, 65, -1, i32::MIN]);
            s[4..8].copy_from_slice(&imm.to_le_bytes());
            if s[0] == 0x8d {
                s[1] = rng.below(16) as u8;
            }
        }
        // a jump to an edge: before the start, the last slot, past the end,
        // somewhere random
        5 | 6 => {
            if rng.chance(2, 3) {
                s[0] = rng.pick(&[0x05, 0x15, 0x1d, 0x16, 0x1e, 0xa5, 0xde, 0x6d]);
            }
            let t: i64 = match rng.below(5) {
                0 => -1,
                1 => slots as i64 - 1,
                2 => slots as i64,
                3 => rng.below(slots as u64) as i64,
                _ => rng.below(slots as u64 + 4) as i64 - 2,
            };
            let off = (t - k as i64 - 1).clamp(i16::MIN as i64, i16::MAX as i64) as i16;
            s[2..4].copy_from_slice(&off.to_le_bytes());
        }
        // an lddw: complete or not
        7 => {
            s[0] = 0x18;
            if k + 1 < slots && rng.chance(1, 2) {
                text[8 * (k + 1)] = if rng.chance(1, 2) { 0 } else { opc(rng) };
            }
        }
        // an opcode-0 slot (jump target "in the middle of lddw")
        8 => s[0] = 0,
        // the last slot is an lddw
        _ => text[8 * (slots - 1)] = 0x18,
    }
}

/// One instruction slot.
fn slot(opc: u8, regs: u8, off: i16, imm: i32) -> [u8; 8] {
    let mut b = [0u8; 8];
    b[0] = opc;
    b[1] = regs;
    b[2..4].copy_from_slice(&off.to_le_bytes());
    b[4..8].copy_from_slice(&imm.to_le_bytes());
    b
}

/// The directed case for outcome kind `k` (every kind of `KINDS`): an ELF
/// constructed to reach it whatever the seed (`rng` only fills data).
pub fn directed(rng: &mut Rng, k: &str) -> Vec<u8> {
    let mov = slot(0xb7, 0, 0, rng.below(100) as i32);
    let exit = slot(0x95, 0, 0, 0);
    let prog = |slots: &[[u8; 8]]| -> Vec<u8> { slots.concat() };
    let n = 8 * (1 + rng.below(4) as usize);
    let ro = rng.bytes(n);
    let far = 5 + rng.below(9) as i16;
    let plain = |rng: &mut Rng, text: Vec<u8>| build(rng, &text, &[], 0, 0);
    match k {
        "ok" => plain(rng, prog(&[mov, exit])),
        "ok-rodata" => build(rng, &prog(&[mov, exit]), &ro, 0, 0),
        "ok-hostoff8" => {
            // one extra (null) program header moves the rodata to file offset
            // 64 + 3 * 56 = 232 = 8 mod 16
            let mut e = build(rng, &prog(&[mov, exit]), &ro, 0, 1);
            let o = EHDR + 2 * PHDR;
            e[o..o + PHDR].fill(0);
            e
        }
        "load: InvalidProgramHeader" => {
            // the text segment runs past the end of the file
            let mut e = plain(rng, prog(&[mov, exit]));
            e.truncate(e.len() - 8);
            e
        }
        "load: UnsupportedSBPFVersion" => {
            let mut e = plain(rng, prog(&[mov, exit]));
            put(&mut e, 48, 4, rng.pick(&[4u64, 5, 0x100]));
            e
        }
        "load: ValueOutOfBounds" => {
            // shorter than the file header
            let mut e = plain(rng, prog(&[mov, exit]));
            e.truncate(rng.below(52) as usize);
            e
        }
        "load: FailedToParse" => {
            // the bytecode header without PF_X
            let mut e = plain(rng, prog(&[mov, exit]));
            put(&mut e, EHDR + 4, 4, 4);
            e
        }
        "verify: DivisionByZero" => plain(rng, prog(&[slot(0x37, 0, 0, 0), exit])),
        "verify: UnsupportedLEBEArgument" => plain(rng, prog(&[slot(0xd4, 0, 0, 8), exit])),
        "verify: LDDWCannotBeLast" => plain(rng, prog(&[mov, slot(0x18, 0, 0, 1)])),
        "verify: IncompleteLDDW" => plain(rng, prog(&[slot(0x18, 0, 0, 1), mov, exit])),
        "verify: JumpOutOfCode" => plain(rng, prog(&[slot(0x05, 0, far, 0), exit])),
        "verify: JumpToMiddleOfLDDW" => plain(
            rng,
            prog(&[
                slot(0x05, 0, 1, 0),
                slot(0x18, 0, 0, 1),
                slot(0, 0, 0, 0),
                exit,
            ]),
        ),
        "verify: InvalidSourceRegister" => plain(rng, prog(&[slot(0xbf, 0xb0, 0, 0), exit])),
        "verify: CannotWriteR10" => plain(rng, prog(&[slot(0xb7, 10, 0, 1), exit])),
        "verify: InvalidDestinationRegister" => plain(rng, prog(&[slot(0xb7, 11, 0, 1), exit])),
        "verify: UnknownOpCode" => plain(rng, prog(&[slot(0x8e, 0, 0, 0), exit])),
        "verify: ShiftWithOverflow" => plain(rng, prog(&[slot(0x67, 0, 0, 64), exit])),
        "verify: InvalidRegister" => plain(rng, prog(&[slot(0x8d, 11, 0, 0), exit])),
        _ => panic!("no directed ELF for {k}"),
    }
}

/// Generated case `index` of `seed`: the ELF and a label of what was done.
pub fn case(seed: u64, index: u64, loaders: &Loaders) -> (Vec<u8>, String) {
    let mut rng = Rng::new(seed ^ index.wrapping_mul(0x2545_f491_4f6c_dd1d) ^ 0xe1f);
    rng.next();
    // The program: a generated one (valid) or a few raw slots.
    let mut text = if rng.chance(3, 4) {
        generate::program(seed ^ 0xe1f, index, loaders).text
    } else {
        let n = 1 + rng.below(6) as usize;
        (0..n)
            .flat_map(|_| {
                let o = rng.pick(coverage::OPCODES).0;
                let mut s = rng.bytes(8);
                s[0] = o;
                s[1] &= 0x99;
                s
            })
            .collect()
    };
    let mut what = Vec::new();
    let k = rng.below(3) as usize;
    for _ in 0..k {
        mutate_text(&mut rng, &mut text);
    }
    what.extend(std::iter::repeat_n("text", k));
    let rodata = if rng.chance(1, 2) {
        Vec::new()
    } else {
        let n = 8 * (1 + rng.below(6) as usize);
        rng.bytes(n)
    };
    let slots = (text.len() / 8) as u64;
    let entry = if rng.chance(7, 8) {
        rng.below(slots)
    } else {
        rng.below(slots + 3)
    };
    let extra = if rng.chance(1, 4) {
        1 + rng.below(2) as usize
    } else {
        0
    };
    let mut elf = build(&mut rng, &text, &rodata, entry, extra);
    let phnum = (if rodata.is_empty() { 1 } else { 2 }) + extra;
    let n = if rng.chance(1, 3) {
        0
    } else {
        1 + rng.below(2)
    };
    for _ in 0..n {
        let len = elf.len() as u64;
        match rng.below(10) {
            0..=2 => {
                let (o, w) = rng.pick(EHDR_FIELDS);
                let v = near(&mut rng, get(&elf, o, w), w, len);
                put(&mut elf, o, w, v);
                what.push("ehdr");
            }
            3..=6 => {
                let k = rng.below(phnum as u64 + 1) as usize;
                let (f, w) = rng.pick(PHDR_FIELDS);
                let o = EHDR + PHDR * k + f;
                let v = match f {
                    4 if rng.chance(1, 2) => rng.pick(&[0u64, 1, 4, 5, 2]),
                    0 if rng.chance(1, 2) => rng.pick(&[0u64, 1, 2, 6]),
                    _ => near(&mut rng, get(&elf, o, w), w, len),
                };
                put(&mut elf, o, w, v);
                what.push("phdr");
            }
            7 => {
                // the entry: a slot near the segment, maybe misaligned
                let k = rng.below(slots + 4) as i64 - 2;
                let e = (TEXT_VADDR as i64 + 8 * k) as u64 + rng.pick(&[0, 0, 0, 4, 7]);
                put(&mut elf, 24, 8, e);
                what.push("entry");
            }
            8 => {
                let cut = match rng.below(5) {
                    0 => rng.below(52),
                    1 => 52 + rng.below(12),
                    2 => (EHDR + PHDR * phnum) as u64 - 1 - rng.below(8),
                    3 => len - 1 - rng.below(8),
                    _ => rng.below(len),
                };
                elf.truncate(cut as usize);
                what.push("truncate");
            }
            _ => {
                let n = rng.pick(&[1usize, 7, 8, 16]);
                elf.extend(rng.bytes(n));
                what.push("append");
            }
        }
    }
    let label = if what.is_empty() {
        "valid".to_string()
    } else {
        what.join("+")
    };
    (elf, label)
}

#[derive(Default)]
pub struct Stats {
    pub cases: u64,
    pub lenient: u64,
    pub kinds: BTreeMap<String, u64>,
    pub labels: BTreeMap<String, u64>,
    pub mismatches: Vec<String>,
    pub errors: Vec<String>,
}

impl Stats {
    fn merge(&mut self, s: Stats) {
        self.cases += s.cases;
        self.lenient += s.lenient;
        for (k, v) in s.kinds {
            *self.kinds.entry(k).or_default() += v;
        }
        for (k, v) in s.labels {
            *self.labels.entry(k).or_default() += v;
        }
        self.mismatches.extend(s.mismatches);
        self.errors.extend(s.errors);
    }

    /// Compare one ELF; `name` labels a mismatch.
    pub fn check(&mut self, m: &mut Model, loaders: &Loaders, name: &str, elf: &[u8]) -> bool {
        self.cases += 1;
        let r = reference(elf, loaders);
        let l = match model(m, elf) {
            Ok(l) => l,
            Err(e) => {
                self.errors.push(format!("{name}: {e}"));
                return false;
            }
        };
        if l == Outcome::Lenient {
            self.lenient += 1;
            return true;
        }
        if l != r {
            self.mismatches.push(format!(
                "{name} ({} bytes {}):\n    vm:    {}\n    model: {}",
                elf.len(),
                hexser::encode(&elf[..elf.len().min(200)]),
                summary(&r),
                summary(&l)
            ));
            return false;
        }
        *self.kinds.entry(kind(&r)).or_default() += 1;
        true
    }

    pub fn missing(&self) -> Vec<&'static str> {
        KINDS
            .iter()
            .copied()
            .filter(|k| !self.kinds.contains_key(*k))
            .collect()
    }

    /// Print the report; whether everything agreed and (with `gate`) every
    /// kind of `KINDS` was reached.
    pub fn report(&self, title: &str, gate: bool) -> bool {
        println!(
            "{title}: {} ELFs, {} mismatches, {} errors, {} lenient (e_flags 0..2, skipped)",
            self.cases,
            self.mismatches.len(),
            self.errors.len(),
            self.lenient
        );
        let kinds: Vec<String> = self.kinds.iter().map(|(k, v)| format!("{k} {v}")).collect();
        println!("  outcomes: {}", kinds.join(", "));
        for m in self.mismatches.iter().take(10) {
            println!("  MISMATCH {m}");
        }
        for e in self.errors.iter().take(10) {
            println!("  ERROR {e}");
        }
        let mut ok = self.mismatches.is_empty() && self.errors.is_empty();
        if gate {
            let miss = self.missing();
            if miss.is_empty() {
                println!(
                    "  ELF coverage gate: all {} outcome kinds reached",
                    KINDS.len()
                );
            } else {
                println!("  ELF coverage gate: MISSING {}", miss.join(", "));
                ok = false;
            }
        }
        ok
    }
}

fn summary(o: &Outcome) -> String {
    match o {
        Outcome::Ok {
            text,
            text_vaddr,
            rodata,
            rodata_vaddr,
            rodata_host_off,
            text_minus_rodata,
            entry,
        } => format!(
            "ok text {} bytes @{text_vaddr:#x} (fnv {:#x}), rodata {} bytes @{rodata_vaddr:#x} \
             (fnv {:#x}, host off {rodata_host_off}), text-rodata offset {text_minus_rodata}, entry {entry}",
            text.len(),
            fnv(text),
            rodata.len(),
            fnv(rodata)
        ),
        Outcome::Err(e) => e.clone(),
        Outcome::Lenient => "lenient".into(),
    }
}

fn fnv(b: &[u8]) -> u64 {
    b.iter().fold(0xcbf2_9ce4_8422_2325, |h, &x| {
        (h ^ x as u64).wrapping_mul(0x100_0000_01b3)
    })
}

/// `cases` generated ELFs from `seed` on `jobs` threads.
pub fn random(sbpf_run: &Path, cases: u64, seed: u64, jobs: usize) -> Stats {
    let next = Arc::new(std::sync::atomic::AtomicU64::new(0));
    let total = Arc::new(Mutex::new(Stats::default()));
    std::thread::scope(|sc| {
        for _ in 0..jobs {
            let next = next.clone();
            let total = total.clone();
            sc.spawn(move || {
                let loaders = vm::loaders();
                let mut m = Model::spawn(sbpf_run).expect("sbpf-run");
                let mut s = Stats::default();
                loop {
                    let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if (i as usize) < KINDS.len() {
                        // the directed case of kind `i` first
                        let k = KINDS[i as usize];
                        let mut rng = Rng::new(seed ^ i.wrapping_mul(0x9e37_79b9) ^ 0xd1e);
                        let elf = directed(&mut rng, k);
                        *s.labels.entry("directed".into()).or_default() += 1;
                        let before = s.kinds.get(k).copied().unwrap_or(0);
                        if s.check(&mut m, &loaders, &format!("elf s{seed}-directed {k}"), &elf)
                            && s.kinds.get(k).copied().unwrap_or(0) == before
                        {
                            s.errors.push(format!(
                                "elf s{seed}-directed {k}: reached {}",
                                kind(&reference(&elf, &loaders))
                            ));
                        }
                        continue;
                    }
                    let i = i - KINDS.len() as u64;
                    if i >= cases {
                        break;
                    }
                    let (elf, label) = case(seed, i, &loaders);
                    *s.labels.entry(label.clone()).or_default() += 1;
                    let errors = s.errors.len();
                    s.check(
                        &mut m,
                        &loaders,
                        &format!("elf s{seed}-i{i} [{label}]"),
                        &elf,
                    );
                    if s.errors.len() > errors {
                        // The model process may have died; restart it.
                        m = Model::spawn(sbpf_run).expect("sbpf-run");
                    }
                }
                total.lock().unwrap().merge(s);
            });
        }
    });
    Arc::try_unwrap(total).ok().unwrap().into_inner().unwrap()
}

/// Load ELF files from disk in both; for an accepted v3 file also check that
/// `elf::parse` (the reader `xtask extract` uses) gives the same text,
/// rodata and entry.
pub fn files(sbpf_run: &Path, paths: &[std::path::PathBuf]) -> Stats {
    let loaders = vm::loaders();
    let mut m = Model::spawn(sbpf_run).expect("sbpf-run");
    let mut s = Stats::default();
    for p in paths {
        let name = p.display().to_string();
        let bytes = match std::fs::read(p) {
            Ok(b) => b,
            Err(e) => {
                s.errors.push(format!("{name}: {e}"));
                continue;
            }
        };
        let lenient = s.lenient;
        let agreed = s.check(&mut m, &loaders, &name, &bytes);
        if s.lenient > lenient {
            println!(
                "  {name}: {} bytes, e_flags 0..2 (lenient parser, skipped)",
                bytes.len()
            );
            continue;
        }
        let r = reference(&bytes, &loaders);
        println!(
            "  {name}: {} bytes, {}{}",
            bytes.len(),
            summary(&r),
            if agreed { "" } else { " (MISMATCH)" }
        );
        if let Outcome::Ok {
            text,
            rodata,
            entry,
            ..
        } = &r
        {
            match crate::elf::parse(&bytes) {
                Ok(x) if x.text == *text && x.rodata == *rodata && x.entry == *entry => {
                    println!("    elf::parse (xtask extract's reader) agrees")
                }
                Ok(_) => s
                    .mismatches
                    .push(format!("{name}: elf::parse disagrees with the loader")),
                Err(e) => s.mismatches.push(format!("{name}: elf::parse: {e}")),
            }
        }
    }
    s
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn valid_cases_load() {
        let loaders = vm::loaders();
        let mut rng = Rng::new(7);
        for i in 0..50 {
            let text = generate::program(7, i, &loaders).text;
            let rodata = if i % 2 == 0 { vec![] } else { rng.bytes(16) };
            let elf = build(&mut rng, &text, &rodata, 0, (i % 3) as usize);
            match reference(&elf, &loaders) {
                Outcome::Ok {
                    text: t,
                    rodata: r,
                    rodata_host_off,
                    ..
                } => {
                    assert_eq!(t, text);
                    assert_eq!(r, rodata);
                    let phnum = (if rodata.is_empty() { 1 } else { 2 }) + (i % 3) as usize;
                    if !rodata.is_empty() {
                        assert_eq!(rodata_host_off as usize, (EHDR + PHDR * phnum) % 16);
                    }
                }
                o => panic!("case {i}: {o:?}"),
            }
        }
    }
}
