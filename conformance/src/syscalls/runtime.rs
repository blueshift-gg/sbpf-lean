//! The runtime syscalls (`Sbpf/Syscalls/ abort, panic, return data, stack height, allocator, sibling instructions (group A):Runtime.lean`).
//!
//! TODO: not modelled yet; the model fails them with `unmodelled`. To add
//! one: list its hash in `GROUP.syscalls`, give its classes, charges,
//! classification and sweep constructors, and a `random` call (see
//! `super::Group` and `mem.rs`).

use super::{Call, Group, RunState, SweepCtx};

pub const GROUP: Group = Group {
    syscalls: &[],
    classes: |_| Vec::new(),
    charges: |_: &Call| None,
    classify: |_: &Call, _: &mut RunState| Vec::new(),
    sweep: |_: &mut SweepCtx, h, c| {
        Err(format!(
            "no constructor for {} {c}",
            super::name(h).unwrap_or("?")
        ))
    },
    random: None,
};
