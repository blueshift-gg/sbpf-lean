//! The curve and big-integer (group C) syscalls (`Sbpf/Syscalls/Curve.lean`).
//!
//! TODO: not modelled yet; the model fails them with `unmodelled`. To add
//! one: list its hash in `GROUP.syscalls`, give its classes, charges,
//! classification and sweep constructors, and a `random` call (see
//! `super::Group` and `mem.rs`). Constant inputs of the group (oracles, …)
//! go in `CurveEnv` (a case's `env.curve`), are configured into the
//! `InvokeContext` by `configure` and told to the model by `model_env`
//! (`Sbpf/Run/Curve.lean` reads them).

use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

use super::{Call, Group, RunState, SweepCtx};
use crate::vm::Ctx2;

/// The group's part of a case's environment (`Sbpf.CurveEnv`).
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct CurveEnv {}

impl CurveEnv {
    pub fn is_default(&self) -> bool {
        *self == Self::default()
    }
}

/// Configure the `InvokeContext` for `env` (after the transaction is set
/// up).
pub fn configure(_ic: &mut Ctx2, _env: &CurveEnv) -> Result<(), String> {
    Ok(())
}

/// The model's `env.curve` object.
pub fn model_env(_env: &CurveEnv) -> Value {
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
