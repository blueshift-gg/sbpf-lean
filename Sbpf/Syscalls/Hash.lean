import Sbpf.Syscalls.Basic

/-!
# The hash syscalls (group B)

TODO: not modelled yet. Each syscall below is `SyscallImpl.unmodelled`, which fails with
`SysErr.unmodelled` (`Fault.unmodelled`); replace it with the model (see
`Sbpf/Syscalls/Basic.lean` for the monad and the helpers, `Sbpf/Syscalls/Mem.lean` for
examples).
-/

namespace Sbpf.Hash

/-- `sol_sha256`: not modelled yet. -/
def sha256 : SyscallImpl := .unmodelled

/-- `sol_keccak256`: not modelled yet. -/
def keccak256 : SyscallImpl := .unmodelled

/-- `sol_blake3`: not modelled yet. -/
def blake3 : SyscallImpl := .unmodelled

/-- `sol_sha512`: not modelled yet. -/
def sha512 : SyscallImpl := .unmodelled

end Sbpf.Hash
