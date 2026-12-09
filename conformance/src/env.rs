//! The runtime environment of a case (`Sbpf.Env` on the model side): what
//! the syscalls read besides registers and memory, and how `vm` configures
//! the real `InvokeContext` from it.
//!
//! A case carries an `Env` (regression files: the `env` field, absent for
//! the default). `vm` builds the `InvokeContext` from it the way the mock
//! `with_mock_invoke_context!` does (rt/invoke_context.rs:853-949), with
//! these inputs varied: the program id, the sysvar cache (filled through
//! `SysvarCache::fill_missing_entries`, which keeps only data that
//! deserializes), the epoch stakes (an `InvokeContextCallback`), the log
//! collector's byte limit, the allocator's heap size, and the instruction
//! trace (top-level instructions and CPIs executed before the current one,
//! and the instruction stack the current one runs at, through the real
//! `configure_*`/`push`/`pop`).
//!
//! The model is not given this description but what the runtime made of it
//! (`vm::model_env`): the sysvar cache's buffers and the instruction trace
//! as `get_instruction_context_at_index_in_trace` presents it, so both see
//! the same data by construction.

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use crate::{
    difftest::hexser,
    generate::Rng,
    syscalls::{cpi::CpiEnv, curve::CurveEnv, hash::HashEnv},
};

/// A sysvar the cache can hold, by the field name `sbpf-run` uses.
pub const SYSVARS: &[&str] = &[
    "clock",
    "epoch_schedule",
    "epoch_rewards",
    "rent",
    "slot_hashes",
    "stake_history",
    "last_restart_slot",
];

fn default_log_limit() -> Option<u64> {
    Some(10_000)
}

fn default_program_id() -> [u8; 32] {
    crate::vm::PROGRAM_ID
}

/// One instruction of the trace: program (index of a transaction account),
/// accounts (transaction index, signer, writable), data, and the CPIs it
/// made (each executed completely, depth first).
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct Ix {
    pub program: u16,
    #[serde(default)]
    pub accounts: Vec<(u16, bool, bool)>,
    #[serde(with = "hexser", default)]
    pub data: Vec<u8>,
    #[serde(default)]
    pub cpis: Vec<Ix>,
}

/// One level of the instruction stack above the current instruction: the
/// instruction, and the CPIs it completed before calling the next level.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct Level {
    pub ix: Ix,
    #[serde(default)]
    pub done: Vec<Ix>,
}

/// The transaction around the current instruction.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct Tx {
    /// Transaction accounts after the loader (index 0) and the program
    /// (index 1).
    #[serde(default)]
    pub accounts: Vec<[u8; 32]>,
    /// Top-level instructions executed before the current one's.
    #[serde(default)]
    pub before: Vec<Ix>,
    /// Top-level instructions after it (never configured).
    #[serde(default)]
    pub after: usize,
    /// The stack above the current instruction (empty: it is top-level).
    #[serde(default)]
    pub stack: Vec<Level>,
    /// The current instruction's accounts and data (its program is the
    /// program, index 1).
    #[serde(default)]
    pub current: Ix,
}

/// A case's environment (see the module doc).
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Env {
    #[serde(default = "default_program_id")]
    pub program_id: [u8; 32],
    #[serde(default = "default_log_limit")]
    pub log_limit: Option<u64>,
    /// The allocator's heap size; `None`: the heap region's length.
    #[serde(default)]
    pub heap_size: Option<u64>,
    /// Account data of the sysvars (keys of `SYSVARS`), as given to the
    /// cache; data that does not deserialize is dropped by the cache.
    #[serde(default)]
    pub sysvars: BTreeMap<String, Hex>,
    #[serde(default)]
    pub epoch_stake: u64,
    #[serde(default)]
    pub vote_stakes: Vec<([u8; 32], u64)>,
    #[serde(default)]
    pub tx: Tx,
    /// The other groups' parts (`crate::syscalls::<group>`).
    #[serde(default, skip_serializing_if = "HashEnv::is_default")]
    pub hash: HashEnv,
    #[serde(default, skip_serializing_if = "CurveEnv::is_default")]
    pub curve: CurveEnv,
    #[serde(default, skip_serializing_if = "CpiEnv::is_default")]
    pub cpi: CpiEnv,
}

/// A hex-serialized byte string.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct Hex(#[serde(with = "hexser")] pub Vec<u8>);

impl Default for Env {
    fn default() -> Self {
        Env {
            program_id: default_program_id(),
            log_limit: default_log_limit(),
            heap_size: None,
            sysvars: BTreeMap::new(),
            epoch_stake: 0,
            vote_stakes: Vec::new(),
            tx: Tx::default(),
            hash: HashEnv::default(),
            curve: CurveEnv::default(),
            cpi: CpiEnv::default(),
        }
    }
}

impl Env {
    pub fn is_default(&self) -> bool {
        *self == Env::default()
    }

    /// The stack height of the current instruction.
    pub fn stack_height(&self) -> usize {
        self.tx.stack.len() + 1
    }
}

/* ------------------------------------------------------------------------ */
/* Sysvar account data (bincode, as the bank stores it).                    */
/* ------------------------------------------------------------------------ */

fn u64s(vs: &[u64]) -> Vec<u8> {
    vs.iter().flat_map(|v| v.to_le_bytes()).collect()
}

/// `Clock`: slot, epoch_start_timestamp, epoch, leader_schedule_epoch,
/// unix_timestamp.
pub fn clock(rng: &mut Rng) -> Vec<u8> {
    u64s(&[rng.next(), rng.next(), rng.next(), rng.next(), rng.next()])
}

/// `EpochSchedule`: slots_per_epoch, leader_schedule_slot_offset, warmup
/// (bool), first_normal_epoch, first_normal_slot.
pub fn epoch_schedule(rng: &mut Rng) -> Vec<u8> {
    let mut v = u64s(&[rng.next(), rng.next()]);
    v.push(rng.below(2) as u8);
    v.extend(u64s(&[rng.next(), rng.next()]));
    v
}

/// `EpochRewards`: distribution_starting_block_height, num_partitions,
/// parent_blockhash, total_points (u128), total_rewards,
/// distributed_rewards, active (bool).
pub fn epoch_rewards(rng: &mut Rng) -> Vec<u8> {
    let mut v = u64s(&[rng.next(), rng.next()]);
    v.extend(rng.bytes(32));
    v.extend(u64s(&[rng.next(), rng.next(), rng.next(), rng.next()]));
    v.push(rng.below(2) as u8);
    v
}

/// `Rent`: lamports_per_byte, exemption_threshold ([u8; 8]), burn_percent.
pub fn rent(rng: &mut Rng) -> Vec<u8> {
    let mut v = u64s(&[rng.next()]);
    v.extend(rng.bytes(9));
    v
}

/// `LastRestartSlot`.
pub fn last_restart_slot(rng: &mut Rng) -> Vec<u8> {
    u64s(&[rng.next()])
}

/// `SlotHashes`: a vector of (slot, hash).
pub fn slot_hashes(rng: &mut Rng) -> Vec<u8> {
    let n = rng.below(4);
    let mut v = u64s(&[n]);
    for _ in 0..n {
        v.extend(u64s(&[rng.next()]));
        v.extend(rng.bytes(32));
    }
    v
}

/// `StakeHistory`: a vector of (epoch, effective, activating,
/// deactivating).
pub fn stake_history(rng: &mut Rng) -> Vec<u8> {
    let n = rng.below(4);
    let mut v = u64s(&[n]);
    for _ in 0..n {
        v.extend(u64s(&[rng.next(), rng.next(), rng.next(), rng.next()]));
    }
    v
}

/// Valid account data for sysvar `name`, sometimes with trailing bytes
/// (account data may be longer than the serialization).
pub fn sysvar_data(rng: &mut Rng, name: &str) -> Vec<u8> {
    let mut v = match name {
        "clock" => clock(rng),
        "epoch_schedule" => epoch_schedule(rng),
        "epoch_rewards" => epoch_rewards(rng),
        "rent" => rent(rng),
        "slot_hashes" => slot_hashes(rng),
        "stake_history" => stake_history(rng),
        _ => last_restart_slot(rng),
    };
    if rng.chance(1, 4) {
        let n = rng.below(16) as usize;
        v.extend(rng.bytes(n));
    }
    v
}

/// A random sysvar cache: each sysvar present with probability 3/4.
pub fn random_sysvars(rng: &mut Rng) -> BTreeMap<String, Hex> {
    let mut m = BTreeMap::new();
    for n in SYSVARS {
        if rng.chance(3, 4) {
            m.insert(n.to_string(), Hex(sysvar_data(rng, n)));
        }
    }
    m
}

/* ------------------------------------------------------------------------ */
/* Random transactions.                                                     */
/* ------------------------------------------------------------------------ */

fn random_ix(rng: &mut Rng, n_accounts: u16, stack: &[u16], depth: usize) -> Ix {
    // Never re-enter a program on the stack (`InvokeContext::push` rejects
    // it unless it is the caller itself).
    let program = loop {
        let p = 2 + rng.below(n_accounts as u64) as u16;
        if !stack.contains(&p) || stack.last() == Some(&p) {
            break p;
        }
    };
    let accounts = (0..rng.below(4))
        .map(|_| {
            (
                rng.below(2 + n_accounts as u64) as u16,
                rng.chance(1, 2),
                rng.chance(1, 2),
            )
        })
        .collect();
    let data = {
        let n = rng.pick(&[0usize, 1, 3, 8, 17]);
        rng.bytes(n)
    };
    let mut inner = stack.to_vec();
    inner.push(program);
    let cpis = if depth < 3 && rng.chance(1, 3) {
        (0..1 + rng.below(2))
            .map(|_| random_ix(rng, n_accounts, &inner, depth + 1))
            .collect()
    } else {
        Vec::new()
    };
    Ix {
        program,
        accounts,
        data,
        cpis,
    }
}

/// A random transaction around the current instruction.
pub fn random_tx(rng: &mut Rng) -> Tx {
    let n = 1 + rng.below(4) as u16;
    let accounts = (0..n).map(|_| rng.bytes(32).try_into().unwrap()).collect();
    let before = (0..rng.below(4))
        .map(|_| random_ix(rng, n, &[], 1))
        .collect();
    let mut stack = Vec::new();
    let mut progs: Vec<u16> = Vec::new();
    for _ in 0..rng.pick(&[0u64, 0, 1, 2, 3]) {
        let mut ix = random_ix(rng, n, &progs, 4);
        ix.cpis.clear();
        progs.push(ix.program);
        let done = (0..rng.below(3))
            .map(|_| random_ix(rng, n, &progs, progs.len() + 1))
            .collect();
        stack.push(Level { ix, done });
    }
    Tx {
        accounts,
        before,
        after: rng.below(3) as usize,
        stack,
        current: Ix {
            program: 1,
            accounts: Vec::new(),
            data: Vec::new(),
            cpis: Vec::new(),
        },
    }
}

/// A random environment for syscall-heavy cases.
pub fn random(rng: &mut Rng) -> Env {
    let mut e = Env {
        sysvars: random_sysvars(rng),
        epoch_stake: if rng.chance(1, 2) { rng.next() } else { 0 },
        tx: random_tx(rng),
        ..Env::default()
    };
    if rng.chance(1, 4) {
        e.log_limit = rng.pick(&[None, Some(0), Some(30), Some(200)]);
    }
    if rng.chance(1, 4) {
        e.program_id = rng.bytes(32).try_into().unwrap();
    }
    for _ in 0..rng.below(3) {
        let k: [u8; 32] = rng.bytes(32).try_into().unwrap();
        e.vote_stakes.push((k, rng.next()));
    }
    e
}
