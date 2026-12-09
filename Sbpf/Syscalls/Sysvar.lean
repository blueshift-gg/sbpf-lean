import Sbpf.Syscalls.Basic

/-!
# The sysvar and epoch-stake syscalls (group A)

TODO: not modelled yet. Each syscall below is `SyscallImpl.unmodelled`, which fails with
`SysErr.unmodelled` (`Fault.unmodelled`); replace it with the model (see
`Sbpf/Syscalls/Basic.lean` for the monad and the helpers, `Sbpf/Syscalls/Mem.lean` for
examples).
-/

namespace Sbpf.Sysvar

/-- `sol_get_clock_sysvar`: not modelled yet. -/
def getClockSysvar : SyscallImpl := .unmodelled

/-- `sol_get_epoch_schedule_sysvar`: not modelled yet. -/
def getEpochScheduleSysvar : SyscallImpl := .unmodelled

/-- `sol_get_rent_sysvar`: not modelled yet. -/
def getRentSysvar : SyscallImpl := .unmodelled

/-- `sol_get_last_restart_slot`: not modelled yet. -/
def getLastRestartSlot : SyscallImpl := .unmodelled

/-- `sol_get_epoch_rewards_sysvar`: not modelled yet. -/
def getEpochRewardsSysvar : SyscallImpl := .unmodelled

/-- `sol_get_sysvar`: not modelled yet. -/
def getSysvar : SyscallImpl := .unmodelled

/-- `sol_get_epoch_stake`: not modelled yet. -/
def getEpochStake : SyscallImpl := .unmodelled

end Sbpf.Sysvar
