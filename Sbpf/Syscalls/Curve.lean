import Sbpf.Syscalls.Basic

/-!
# The curve and big-integer syscalls (group C)

TODO: not modelled yet. Each syscall below is `SyscallImpl.unmodelled`, which fails with
`SysErr.unmodelled` (`Fault.unmodelled`); replace it with the model (see
`Sbpf/Syscalls/Basic.lean` for the monad and the helpers, `Sbpf/Syscalls/Mem.lean` for
examples).
-/

namespace Sbpf.Curve

/-- `sol_secp256k1_recover`: not modelled yet. -/
def secp256k1Recover : SyscallImpl := .unmodelled

/-- `sol_curve_validate_point`: not modelled yet. -/
def curveValidatePoint : SyscallImpl := .unmodelled

/-- `sol_curve_group_op`: not modelled yet. -/
def curveGroupOp : SyscallImpl := .unmodelled

/-- `sol_curve_multiscalar_mul`: not modelled yet. -/
def curveMultiscalarMul : SyscallImpl := .unmodelled

/-- `sol_curve_decompress`: not modelled yet. -/
def curveDecompress : SyscallImpl := .unmodelled

/-- `sol_curve_pairing_map`: not modelled yet. -/
def curvePairingMap : SyscallImpl := .unmodelled

/-- `sol_alt_bn128_group_op`: not modelled yet. -/
def altBn128GroupOp : SyscallImpl := .unmodelled

/-- `sol_alt_bn128_compression`: not modelled yet. -/
def altBn128Compression : SyscallImpl := .unmodelled

/-- `sol_big_mod_exp`: not modelled yet. -/
def bigModExp : SyscallImpl := .unmodelled

/-- `sol_poseidon`: not modelled yet. -/
def poseidon : SyscallImpl := .unmodelled

end Sbpf.Curve
