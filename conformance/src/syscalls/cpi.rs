//! The cross-program invocation (group D) syscalls (`Sbpf/Syscalls/Cpi.lean`).
//!
//! TODO: not modelled yet; the model fails them with `unmodelled`. To add
//! one: list its hash in `GROUP.syscalls`, give its classes, charges,
//! classification and sweep constructors, and a `random` call (see
//! `super::Group` and `mem.rs`). Constant inputs of the group (oracles, …)
//! go in `CpiEnv` (a case's `env.cpi`), are configured into the
//! `InvokeContext` by `configure` and told to the model by `model_env`
//! (`Sbpf/Run/Cpi.lean` reads them).

use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

use super::{Call, Group, RunState, SweepCtx};
use crate::vm::Ctx2;

/// The group's part of a case's environment (`Sbpf.CpiEnv`).
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct CpiEnv {}

impl CpiEnv {
    pub fn is_default(&self) -> bool {
        *self == Self::default()
    }
}

/// Configure the `InvokeContext` for `env` (after the transaction is set
/// up).
pub fn configure(_ic: &mut Ctx2, _env: &CpiEnv) -> Result<(), String> {
    Ok(())
}

/// The model's `env.cpi` object.
pub fn model_env(_env: &CpiEnv) -> Value {
    json!({})
}

pub const GROUP: Group = Group {
    syscalls: &[],
    classes: |_| Vec::new(),
    charges: |_: &Call, _: &RunState| None,
    classify: |_: &Call, _: &mut RunState| Vec::new(),
    sweep: |_: &mut SweepCtx, h, c| {
        Err(format!(
            "no constructor for {} {c}",
            super::name(h).unwrap_or("?")
        ))
    },
    random: None,
};
