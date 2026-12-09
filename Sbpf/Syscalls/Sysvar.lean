import Sbpf.Syscalls.Basic

/-!
# The sysvar and epoch-stake syscalls (group A)

The typed getters `sol_get_{clock,epoch_schedule,rent,epoch_rewards}_sysvar` and
`sol_get_last_restart_slot` (sys/sysvar.rs:7-168), `sol_get_sysvar` (sys/sysvar.rs:
173-264) and `sol_get_epoch_stake` (sys/lib.rs:2788-2862). Note §6.14.

The sysvar cache holds each sysvar's raw account data (`SysvarCache`). A typed getter
deserializes it with bincode (`get_sysvar_obj`: too short, or a `bool` byte other than
0/1, is `UnsupportedSysvar`, like an absent sysvar) and writes the in-memory `repr(C)`
value, whose padding is zero (`CloneZeroed`); `sol_get_sysvar` copies raw bytes.
-/

namespace Sbpf

/-- The sysvar ids (`solana_sdk_ids::sysvar::*::ID`). -/
def sysvarId (hex : String) : Bytes :=
  (List.range 32).map fun i =>
    let d := fun (c : Char) => if c ≤ '9' then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
    BitVec.ofNat 8 (16 * d (hex.toList.getD (2 * i) '0') + d (hex.toList.getD (2 * i + 1) '0'))

def clockId : Bytes := sysvarId "06a7d51718c774c928566398691d5eb68b5eb8a39b4b6d5c73555b2100000000"
def epochScheduleId : Bytes :=
  sysvarId "06a7d51718dc3fee02d3e47f0100f8b054f7942e60591e3f508719a805000000"
def epochRewardsId : Bytes :=
  sysvarId "06a7d51718dc3fee02a558bf83ce66e144422a1c34950b27c1869b5a9c000000"
def rentId : Bytes := sysvarId "06a7d517192c5c51218cc94c3d4af17f58daee089ba1fd44e3dbd98a00000000"
def slotHashesId : Bytes :=
  sysvarId "06a7d517192f0aafc6f265e3fb77cc7ada82c529d0be3b136e2d005520000000"
def stakeHistoryId : Bytes :=
  sysvarId "06a7d517193584d0feed9bb3431d13206be544281b57b8566cc5375ff4000000"
def lastRestartSlotId : Bytes :=
  sysvarId "06a7d5171906dde1cd3f947dcab4c8f4f4f51bad0f9813b800d289471fc00000"

/-- `SysvarCache::sysvar_id_to_buffer` (rt/sysvar_cache.rs:106-125). -/
def SysvarCache.byId (c : SysvarCache) (id : Bytes) : Option Bytes :=
  if id = clockId then c.clock
  else if id = epochScheduleId then c.epochSchedule
  else if id = epochRewardsId then c.epochRewards
  else if id = rentId then c.rent
  else if id = slotHashesId then c.slotHashes
  else if id = stakeHistoryId then c.stakeHistory
  else if id = lastRestartSlotId then c.lastRestartSlot
  else none

/-- `n` zero bytes. -/
def zeros (n : Nat) : Bytes := List.replicate n 0

/-- Is byte `i` of `bs` a bincode `bool` (0 or 1)? -/
def boolAt (bs : Bytes) (i : Nat) : Bool := bs[i]? = some 0 ∨ bs[i]? = some 1

/-- A typed sysvar: its in-memory size and alignment, where its account data lives in
the cache, and its in-memory bytes from the account data (`none`: does not
deserialize). -/
structure TypedSysvar where
  size : Nat
  align : Nat
  data : SysvarCache → Option Bytes
  layout : Bytes → Option Bytes

/-- `Clock`: five 8-byte fields, the same in bincode and in memory (40 bytes). -/
def clockSysvar : TypedSysvar where
  size := 40
  align := 8
  data := (·.clock)
  layout bs := if bs.length ≥ 40 then some (bs.take 40) else none

/-- `EpochSchedule`: `slots_per_epoch`, `leader_schedule_slot_offset`, `warmup` (bool),
`first_normal_epoch`, `first_normal_slot`; bincode 33 bytes, in memory 40 (7 bytes of
padding after `warmup`). -/
def epochScheduleSysvar : TypedSysvar where
  size := 40
  align := 8
  data := (·.epochSchedule)
  layout bs :=
    if bs.length ≥ 33 ∧ boolAt bs 16 then
      some (bs.take 17 ++ zeros 7 ++ (bs.drop 17).take 16)
    else none

/-- `Rent`: `lamports_per_byte`, `exemption_threshold` (8 bytes), `burn_percent`;
bincode 17 bytes, in memory 24. -/
def rentSysvar : TypedSysvar where
  size := 24
  align := 8
  data := (·.rent)
  layout bs := if bs.length ≥ 17 then some (bs.take 17 ++ zeros 7) else none

/-- `EpochRewards` (`repr(C, align(16))`): two `u64`, a 32-byte hash, a `u128`, two
`u64`, `active` (bool); bincode 81 bytes, in memory 96 (the `u128` falls on offset 48
either way; 15 bytes of padding at the end). -/
def epochRewardsSysvar : TypedSysvar where
  size := 96
  align := 16
  data := (·.epochRewards)
  layout bs := if bs.length ≥ 81 ∧ boolAt bs 80 then some (bs.take 81 ++ zeros 15) else none

/-- `LastRestartSlot`: one `u64`. -/
def lastRestartSlotSysvar : TypedSysvar where
  size := 8
  align := 8
  data := (·.lastRestartSlot)
  layout bs := if bs.length ≥ 8 then some (bs.take 8) else none

namespace Sysvar

/-- `get_sysvar` (sys/sysvar.rs:7-49) for `sv` at `var_addr = r1`: charge
`100 + size`; (`check_aligned` holds); `var_addr ≥ MM_INPUT_START` is `InvalidPointer`
(`syscall_parameter_address_restrictions`); translate `&mut T` at `var_addr`
(`translate_mut!`: writable, aligned on the host); then the sysvar, absent or not
deserializable, is `UnsupportedSysvar`; write it. Returns 0. -/
def typed (sv : TypedSysvar) : SyscallImpl where
  exec := do
    let var ← arg 1
    consume (sysvarBaseCost + sv.size)
    if var ≥ mmInputStart then sysFail
    translateMut [MutRef.type var sv.size sv.align]
    match (sv.data (← getEnv).runtime.sysvars).bind sv.layout with
    | none => sysFail
    | some bs =>
      writeMem var bs
      ret 0
  writes s := [((s.reg 1).toNat, sv.size)]

def getClockSysvar : SyscallImpl := typed clockSysvar
def getEpochScheduleSysvar : SyscallImpl := typed epochScheduleSysvar
def getRentSysvar : SyscallImpl := typed rentSysvar
def getEpochRewardsSysvar : SyscallImpl := typed epochRewardsSysvar
def getLastRestartSlot : SyscallImpl := typed lastRestartSlotSysvar

/-- `sol_get_sysvar(sysvar_id, var_addr, offset, length)` (sys/sysvar.rs:170-264):
charge `100 + 32 / 250 + max(length / 250, 10)`; `var_addr ≥ MM_INPUT_START` is
`InvalidPointer`; translate `[var_addr, var_addr + length)` for store; translate the
32-byte id (load); `offset + length` or `var_addr + length` above `u64::MAX` is
`ArithmeticOverflow`; an id not in the cache returns 2; `offset + length` beyond the
account data returns 1; else copy `data[offset, offset + length)` and return 0. -/
def getSysvar : SyscallImpl where
  exec := do
    let idAddr ← arg 1
    let var ← arg 2
    let offset := (← arg 3).toNat
    let length := (← arg 4).toNat
    consume (sysvarBaseCost + 32 / cpiBytesPerUnit + max (length / cpiBytesPerUnit) memOpBaseCost)
    if var ≥ mmInputStart then sysFail
    translateMut [MutRef.slc var length 1 1]
    let _ ← translateType false idAddr 32 1
    let id ← readMem idAddr 32
    if offset + length > u64Max then sysFail
    if var.toNat + length > u64Max then sysFail
    match (← getEnv).runtime.sysvars.byId id with
    | none => ret 2
    | some buf =>
      if offset + length ≤ buf.length then
        translateMut [MutRef.slc var length 1 1]
        writeMem var ((buf.drop offset).take length)
        ret 0
      else ret 1
  writes s := [((s.reg 2).toNat, (s.reg 4).toNat)]

/-- `sol_get_epoch_stake(var_addr)` (sys/lib.rs:2788-2862): with `var_addr = 0` charge
100 and return the total epoch stake; otherwise charge `100 + 32 / 250 + 10`, translate
the 32-byte vote address (load) and return its stake (0 if unknown). -/
def getEpochStake : SyscallImpl where
  exec := do
    let var ← arg 1
    let rt := (← getEnv).runtime
    if var = 0 then
      consume syscallBaseCost
      ret (BitVec.ofNat 64 rt.epochStake)
    else
      consume (syscallBaseCost + 32 / cpiBytesPerUnit + memOpBaseCost)
      let _ ← translateType false var 32 1
      let key ← readMem var 32
      ret (BitVec.ofNat 64 (((rt.voteStakes.find? (·.1 = key)).map (·.2)).getD 0))

end Sysvar

end Sbpf
