//! The syscalls in the differential test: the registry, and per syscall
//! group (`Sbpf/Syscalls/<Group>.lean` on the model side) its coverage
//! classes, their classification, the sweep's constructors and the random
//! calls `generate` emits.
//!
//! A group is a module with a `GROUP: Group` (see `Group`), listed in
//! `GROUPS`. `coverage` asks each group for the classes of its syscalls
//! (`Row::Sys(hash)` rows), classifies every syscall call of a reference run
//! through `Group::classify`, and builds the sweep case of each
//! `(syscall, class)` pair through `Group::sweep`; `generate` emits random
//! calls through `Group::random`. The groups never touch each other's files.
//!
//! The compute-unit classes are generic: a group states the charges a call
//! makes in order (`Group::charges`, each with the class it fails as when
//! the meter runs out there), and `budget_classes` names the outcome:
//! `exact-budget` (the call succeeded with the meter at 0) or the failing
//! charge's class (e.g. `over-budget`).

use std::collections::BTreeMap;

use solana_program_runtime::{__private::InstructionError, memory::MemoryTranslationError};
use solana_sbpf::error::EbpfError;
use solana_syscalls::SyscallError;

use crate::{
    env::Env,
    generate::{Asm, Layout, Rng},
    vm::{Loaders, RegionSpec},
};

pub mod cpi;
pub mod curve;
pub mod hash;
pub mod log;
pub mod mem;
pub mod pda;
pub mod runtime;
pub mod sysvar;

/// Every syscall the loader registers (sys/lib.rs:364-556 with
/// `SVMFeatureSet::all_enabled()`), by murmur3 hash. `registry_matches`
/// checks this against the real loader, `Sbpf/Test/Syscalls.lean` against
/// the model's `Syscall` names.
pub const ALL: &[(u32, &str)] = &[
    (0xb6fc1a11, "abort"),
    (0x83f00e8f, "sol_alloc_free_"),
    (0x334fd5ed, "sol_alt_bn128_compression"),
    (0xae0c318b, "sol_alt_bn128_group_op"),
    (0x780e4c15, "sol_big_mod_exp"),
    (0x174c5122, "sol_blake3"),
    (0x9377323c, "sol_create_program_address"),
    (0x080c98b0, "sol_curve_decompress"),
    (0xdd1c41a6, "sol_curve_group_op"),
    (0x60a40880, "sol_curve_multiscalar_mul"),
    (0xf111a47e, "sol_curve_pairing_map"),
    (0xaa2607ca, "sol_curve_validate_point"),
    (0xd56b5fe9, "sol_get_clock_sysvar"),
    (0xfdba2b3b, "sol_get_epoch_rewards_sysvar"),
    (0x23a29a61, "sol_get_epoch_schedule_sysvar"),
    (0x5be92f4a, "sol_get_epoch_stake"),
    (0x188a0031, "sol_get_last_restart_slot"),
    (0xadb8efc8, "sol_get_processed_sibling_instruction"),
    (0xbf7188f6, "sol_get_rent_sysvar"),
    (0x5d2245e4, "sol_get_return_data"),
    (0x85532d94, "sol_get_stack_height"),
    (0x13c1b505, "sol_get_sysvar"),
    (0xa22b9c85, "sol_invoke_signed_c"),
    (0xd7449092, "sol_invoke_signed_rust"),
    (0xd7793abb, "sol_keccak256"),
    (0x207559bd, "sol_log_"),
    (0x5c2a3178, "sol_log_64_"),
    (0x52ba5096, "sol_log_compute_units_"),
    (0x7317b434, "sol_log_data"),
    (0x7ef088ca, "sol_log_pubkey"),
    (0x5fdcde31, "sol_memcmp_"),
    (0x717cc4a3, "sol_memcpy_"),
    (0x434371f8, "sol_memmove_"),
    (0x3770fb22, "sol_memset_"),
    (0x686093bb, "sol_panic_"),
    (0xc4947c21, "sol_poseidon"),
    (0xedef5aee, "sol_remaining_compute_units"),
    (0x17e40350, "sol_secp256k1_recover"),
    (0xa226d3eb, "sol_set_return_data"),
    (0x11f49d86, "sol_sha256"),
    (0x9229cdcc, "sol_sha512"),
    (0x48504a38, "sol_try_find_program_address"),
];

/// The syscalls that never write memory (the coverage classification
/// trusts the initial memory up to the first other call or store).
pub const NON_WRITING: &[u32] = &[
    hash("sol_remaining_compute_units"),
    hash("sol_set_return_data"),
    hash("sol_log_"),
    hash("sol_log_64_"),
    hash("sol_log_pubkey"),
    hash("sol_log_compute_units_"),
    hash("sol_log_data"),
    hash("abort"),
    hash("sol_panic_"),
    hash("sol_get_stack_height"),
    hash("sol_alloc_free_"),
    hash("sol_get_epoch_stake"),
];

/// The hash of a registered syscall name.
pub const fn hash(name: &str) -> u32 {
    let mut k = 0;
    while k < ALL.len() {
        if eq(ALL[k].1, name) {
            return ALL[k].0;
        }
        k += 1;
    }
    panic!("not a registered syscall")
}

const fn eq(a: &str, b: &str) -> bool {
    let (a, b) = (a.as_bytes(), b.as_bytes());
    if a.len() != b.len() {
        return false;
    }
    let mut k = 0;
    while k < a.len() {
        if a[k] != b[k] {
            return false;
        }
        k += 1;
    }
    true
}

pub fn name(h: u32) -> Option<&'static str> {
    ALL.iter().find(|s| s.0 == h).map(|s| s.1)
}

/// Does `ALL` equal the real loader's registry?
pub fn registry_matches(loaders: &Loaders) -> Result<usize, String> {
    let mut real: Vec<(u32, String)> = loaders
        .exact
        .get_function_registry()
        .iter()
        .map(|(k, (n, _))| (k, String::from_utf8_lossy(n).into_owned()))
        .collect();
    real.sort();
    let mut ours: Vec<(u32, String)> = ALL.iter().map(|(h, n)| (*h, n.to_string())).collect();
    ours.sort();
    if real == ours {
        Ok(ours.len())
    } else {
        Err(format!(
            "registry mismatch:\n  loader: {real:x?}\n  conformance/src/syscalls: {ours:x?}"
        ))
    }
}

/* ------------------------------------------------------------------------ */
/* Groups.                                                                  */
/* ------------------------------------------------------------------------ */

/// The charges of a call, in order, each with the class it fails as when
/// the meter is short of it.
pub type Charges = Vec<(&'static str, u64)>;

/// A syscall group's part of the differential test (see the module doc).
pub struct Group {
    /// The group's syscalls that the model covers (an unmodelled syscall is
    /// left out: the model faults `unmodelled` on it).
    pub syscalls: &'static [u32],
    /// The coverage classes of a syscall, budget classes included.
    pub classes: fn(u32) -> Vec<&'static str>,
    /// The charges a call makes, in order, each with the class it fails as
    /// when the meter is short; `None` when they depend on something unknown
    /// (memory the case changed before the call, `Call::mem`, or an unknown
    /// `RunState`). Called before `classify` updates the `RunState`.
    pub charges: fn(&Call, &RunState) -> Option<Charges>,
    /// The classes a call exercised besides the budget ones.
    pub classify: fn(&Call, &mut RunState) -> Vec<&'static str>,
    /// Build the sweep case for `(syscall, class)`.
    pub sweep: fn(&mut SweepCtx, u32, &str) -> Result<(), String>,
    /// Emit one random call of the group's syscalls (`None`: the group has
    /// none yet).
    pub random: Option<fn(&mut Rng, &mut Asm, &Layout)>,
}

pub const GROUPS: &[&Group] = &[
    &mem::GROUP,
    &log::GROUP,
    &runtime::GROUP,
    &sysvar::GROUP,
    &hash::GROUP,
    &pda::GROUP,
    &curve::GROUP,
    &cpi::GROUP,
];

/// The group of a modelled syscall.
pub fn group(h: u32) -> Option<&'static Group> {
    GROUPS.iter().copied().find(|g| g.syscalls.contains(&h))
}

/// The modelled syscalls, in report order.
pub fn modelled() -> Vec<u32> {
    GROUPS
        .iter()
        .flat_map(|g| g.syscalls.iter().copied())
        .collect()
}

/* ------------------------------------------------------------------------ */
/* A call in a reference run.                                               */
/* ------------------------------------------------------------------------ */

/// The case's initial memory (rodata and regions).
#[derive(Clone, Copy)]
pub struct Mem<'a> {
    pub rodata: &'a [u8],
    pub regions: &'a [RegionSpec],
}

impl Mem<'_> {
    pub fn byte(&self, a: u64) -> Option<u8> {
        if a < self.rodata.len() as u64 {
            return Some(self.rodata[a as usize]);
        }
        self.regions
            .iter()
            .find(|r| a >= r.vaddr && a - r.vaddr < r.len)
            .map(|r| r.data.get((a - r.vaddr) as usize).copied().unwrap_or(0))
    }
    pub fn bytes(&self, a: u64, n: u64) -> Option<Vec<u8>> {
        (0..n).map(|k| self.byte(a.wrapping_add(k))).collect()
    }
    pub fn u64(&self, a: u64) -> Option<u64> {
        self.bytes(a, 8)
            .map(|b| u64::from_le_bytes(b.try_into().unwrap()))
    }
}

/// How a syscall call ended in the VM.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// It returned (`r0` when the next step was traced).
    Ok(Option<u64>),
    /// It failed with `SyscallError`.
    Fail(ErrKind),
}

/// One syscall call of a reference run.
pub struct Call<'a> {
    pub h: u32,
    /// `r1..r5`.
    pub args: [u64; 5],
    /// `(start, len, writable)` of every region, rodata first.
    pub spans: &'a [(u64, u64, bool)],
    /// The meter after the `call`'s own CU, when known.
    pub cu: Option<u64>,
    pub outcome: Outcome,
    /// The initial memory, if nothing was written before this call.
    pub mem: Option<Mem<'a>>,
    pub env: &'a Env,
    /// The program text.
    pub text: &'a [u8],
    /// The register trace from the call on (`[0]` is the call's own entry).
    pub trace: &'a [[u64; 12]],
    /// The VM's final memory, if nothing was written after this call.
    pub after: Option<Mem<'a>>,
}

impl Call<'_> {
    pub fn ok(&self) -> bool {
        matches!(self.outcome, Outcome::Ok(_))
    }
    pub fn failed(&self, k: ErrKind) -> bool {
        self.outcome == Outcome::Fail(k)
    }
    pub fn r0(&self) -> Option<u64> {
        match self.outcome {
            Outcome::Ok(r) => r,
            _ => None,
        }
    }
    /// The region `[a, a + n)` lies in, if one access can cover it.
    pub fn fits(&self, a: u64, n: u64) -> Option<(u64, u64, bool)> {
        fits(self.spans, a, n)
    }
    pub fn writable(&self, a: u64, n: u64) -> bool {
        self.fits(a, n).is_some_and(|r| r.2)
    }
}

/// The region `find_region` picks for `addr` (greatest start `<= addr`).
pub fn region_of(spans: &[(u64, u64, bool)], addr: u64) -> Option<(u64, u64, bool)> {
    spans
        .iter()
        .filter(|s| s.0 <= addr && s.1 > 0)
        .max_by_key(|s| s.0)
        .copied()
}

/// Does `[addr, addr + n)` lie in one region?
pub fn fits(spans: &[(u64, u64, bool)], addr: u64, n: u64) -> Option<(u64, u64, bool)> {
    region_of(spans, addr).filter(|r| (addr - r.0).checked_add(n).is_some_and(|e| e <= r.1))
}

/// State carried across the calls of one run (for classes that depend on
/// earlier calls). `None` fields are unknown.
pub struct RunState {
    /// The log collector: bytes counted, truncated.
    pub log: Option<(u64, bool)>,
    /// The length of the return data.
    pub return_len: Option<u64>,
    /// The allocator's position.
    pub heap_pos: Option<u64>,
}

impl RunState {
    pub fn new() -> Self {
        RunState {
            log: Some((0, false)),
            return_len: Some(0),
            heap_pos: Some(0),
        }
    }
}

impl Default for RunState {
    fn default() -> Self {
        Self::new()
    }
}

/// Replay the log collector (`Sbpf.Log.push`) for a call that logged a
/// message of `len` bytes (`None`: unknown, which ends the replay): the
/// message was `accepted` (`below-limit`: with the bytes counted reaching
/// exactly limit - 1), `truncates` (the first dropped one, which logs "Log
/// truncated"; `at-limit`: exactly at the limit) or `dropped`; `unlimited`
/// without a limit.
pub fn log_replay(st: &mut RunState, env: &Env, len: Option<u64>) -> Option<&'static str> {
    let Some(limit) = env.log_limit else {
        return Some("unlimited");
    };
    let (Some((bytes, trunc)), Some(len)) = (st.log, len) else {
        st.log = None;
        return None;
    };
    let b = bytes.saturating_add(len);
    if b >= limit {
        st.log = Some((bytes, true));
        Some(if trunc {
            "dropped"
        } else if b == limit {
            "at-limit"
        } else {
            "truncates"
        })
    } else {
        st.log = Some((b, trunc));
        Some(if b + 1 == limit {
            "below-limit"
        } else {
            "accepted"
        })
    }
}

/// A syscall failure, by its cause.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErrKind {
    /// `ComputationalBudgetExceeded` (a charge failed).
    Budget,
    /// A translation outside the regions or a store to a read-only one.
    Access,
    /// A pointer not aligned on the host.
    Unaligned,
    /// A slice longer than `isize::MAX`.
    InvalidLength,
    Overlap,
    Abort,
    Panic,
    InvalidString,
    InvalidPointer,
    ArithmeticOverflow,
    UnsupportedSysvar,
    ReturnDataTooLarge,
    Other,
}

/// The cause of a `SyscallError`.
pub fn err_kind(e: &EbpfError) -> Option<ErrKind> {
    let EbpfError::SyscallError(b) = e else {
        return None;
    };
    Some(if let Some(ie) = b.downcast_ref::<InstructionError>() {
        match ie {
            InstructionError::ComputationalBudgetExceeded => ErrKind::Budget,
            InstructionError::ArithmeticOverflow => ErrKind::ArithmeticOverflow,
            InstructionError::UnsupportedSysvar => ErrKind::UnsupportedSysvar,
            _ => ErrKind::Other,
        }
    } else if let Some(se) = b.downcast_ref::<SyscallError>() {
        match se {
            SyscallError::Abort => ErrKind::Abort,
            SyscallError::Panic(..) => ErrKind::Panic,
            SyscallError::InvalidString(..) => ErrKind::InvalidString,
            SyscallError::CopyOverlapping => ErrKind::Overlap,
            SyscallError::UnalignedPointer => ErrKind::Unaligned,
            SyscallError::InvalidPointer => ErrKind::InvalidPointer,
            SyscallError::ReturnDataTooLarge(..) => ErrKind::ReturnDataTooLarge,
            SyscallError::InvalidLength => ErrKind::InvalidLength,
            _ => ErrKind::Other,
        }
    } else if let Some(me) = b.downcast_ref::<MemoryTranslationError>() {
        match me {
            MemoryTranslationError::UnalignedPointer => ErrKind::Unaligned,
            MemoryTranslationError::InvalidLength => ErrKind::InvalidLength,
        }
    } else if let Some(ee) = b.downcast_ref::<EbpfError>() {
        match ee {
            EbpfError::AccessViolation(..) | EbpfError::StackAccessViolation(..) => ErrKind::Access,
            _ => ErrKind::Other,
        }
    } else {
        ErrKind::Other
    })
}

/// The budget classes of a call with `charges` (see the module doc).
pub fn budget_classes(c: &Call, charges: &[(&'static str, u64)]) -> Vec<&'static str> {
    let Some(cu) = c.cu else {
        return Vec::new();
    };
    let mut total = 0u64;
    for &(class, amount) in charges {
        let next = total.saturating_add(amount);
        if cu < next {
            return if c.failed(ErrKind::Budget) && cu >= total {
                vec![class]
            } else {
                Vec::new()
            };
        }
        total = next;
    }
    if c.ok() && cu == total {
        vec!["exact-budget"]
    } else {
        Vec::new()
    }
}

/* ------------------------------------------------------------------------ */
/* The sweep.                                                               */
/* ------------------------------------------------------------------------ */

/// A sweep case under construction, for a group's `sweep`.
pub struct SweepCtx<'a> {
    pub rng: &'a mut Rng,
    pub asm: Asm,
    pub rodata: Vec<u8>,
    pub regions: Vec<RegionSpec>,
    pub env: Env,
    /// The budget; `None` is plenty.
    pub cu: Option<u64>,
    /// CUs charged by syscalls emitted before the measured call (for the
    /// budget classes).
    pub spent: u64,
    pub loaders: &'a Loaders,
}

impl SweepCtx<'_> {
    /// Instructions so far (each `lddw` is one step).
    pub fn steps(&self) -> u64 {
        self.asm.items.len() as u64
    }

    /// Set the initial bytes at `addr` (inside a region).
    pub fn put(&mut self, addr: u64, bytes: &[u8]) {
        let r = self
            .regions
            .iter_mut()
            .find(|r| addr >= r.vaddr && addr - r.vaddr + bytes.len() as u64 <= r.len)
            .unwrap_or_else(|| panic!("sweep: {addr:#x}+{} is in no region", bytes.len()));
        let o = (addr - r.vaddr) as usize;
        if r.data.len() < o + bytes.len() {
            r.data.resize(o + bytes.len(), 0);
        }
        r.data[o..o + bytes.len()].copy_from_slice(bytes);
    }

    /// Store `v` at `addr` with `lddw r0, v; stxdw [r9], r0` (`r9 = addr`)
    /// before the call (memory the call reads that the case cannot preset).
    pub fn store64(&mut self, addr: u64, v: u64) {
        self.asm.lddw(9, addr);
        self.asm.lddw(0, v);
        self.asm.i(crate::generate::ins(0x7b, 9, 0, 0, 0));
    }

    /// The charges of a call of `h` with `args` on the initial memory so far.
    pub fn charges(&self, h: u32, args: [u64; 5]) -> Option<Charges> {
        let spans: Vec<(u64, u64, bool)> = std::iter::once((0, self.rodata.len() as u64, false))
            .chain(self.regions.iter().map(|r| (r.vaddr, r.len, r.writable)))
            .collect();
        let call = Call {
            h,
            args,
            spans: &spans,
            cu: None,
            outcome: Outcome::Ok(None),
            mem: Some(self.mem()),
            env: &self.env,
            text: &[],
            trace: &[],
            after: None,
        };
        (group(h)?.charges)(&call, &RunState::new())
    }

    /// The initial memory so far.
    pub fn mem(&self) -> Mem<'_> {
        Mem {
            rodata: &self.rodata,
            regions: &self.regions,
        }
    }

    /// `r1..r5 = args`, then the syscall, then `exit`; with a budget class,
    /// the budget that makes the call's charges run out as named (or land
    /// on exactly 0 for `exact-budget`), from `charges` (the group's, for
    /// this call on the initial memory).
    pub fn call(
        &mut self,
        h: u32,
        args: [u64; 5],
        class: &str,
        charges: Option<Charges>,
    ) -> Result<(), String> {
        for (k, v) in args.iter().enumerate() {
            self.asm.lddw(1 + k as u8, *v);
        }
        let before = self.steps();
        self.asm.syscall(h);
        self.asm.exit();
        self.set_budget(before, class, charges)
    }

    /// The budget for a call at step `before` (see `call`).
    pub fn set_budget(
        &mut self,
        before: u64,
        class: &str,
        charges: Option<Charges>,
    ) -> Result<(), String> {
        let is_budget = class == "exact-budget" || class.starts_with("over-budget");
        if !is_budget {
            return Ok(());
        }
        let charges = charges.ok_or("sweep: no charges for a budget class")?;
        let mut total = 0;
        for (c, a) in charges {
            if c == class {
                if a == 0 {
                    return Err(format!("sweep: charge {c} is 0"));
                }
                // the meter after the call's own CU is total + a - 1
                self.cu = Some(before + self.spent + total + a);
                return Ok(());
            }
            total += a;
        }
        if class == "exact-budget" {
            self.cu = Some(before + self.spent + 1 + total);
            return Ok(());
        }
        Err(format!("sweep: no charge {class}"))
    }
}

/// The input region's address and length in the sweep's layout
/// (`coverage::sweep_layout`): rodata 16 bytes at 0, an 8 KiB stack, a
/// 64-byte heap, a 64-byte writable input region and a 32-byte read-only
/// region right after it.
pub use crate::coverage::{HEAP_END, HEAP_LEN, INPUT_LEN, RO_START};

/// A random 32-byte key.
pub fn key(rng: &mut Rng) -> [u8; 32] {
    rng.bytes(32).try_into().unwrap()
}

/// The classes of every modelled syscall, for the coverage target.
pub fn targets() -> BTreeMap<u32, Vec<&'static str>> {
    GROUPS
        .iter()
        .flat_map(|g| g.syscalls.iter().map(|&h| (h, (g.classes)(h))))
        .collect()
}
