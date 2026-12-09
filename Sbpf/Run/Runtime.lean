import Sbpf.Run.Json

/-!
# `sbpf-run`: the group-A environment (`Sbpf.RuntimeEnv`)

```
"runtime": {
  "sysvars": { "clock": hex?, "epoch_schedule": hex?, "epoch_rewards": hex?, "rent": hex?,
               "slot_hashes": hex?, "stake_history": hex?, "last_restart_slot": hex? },
  "epoch_stake": n?, "vote_stakes": [[hex32, n], ...]?,
  "trace": [{"height": n, "caller": n, "program": hex32, "data": hex,
             "accounts": [[hex32, signer, writable], ...]}, ...]?,
  "current_caller": n?, "next_top_level": n?, "cpis": n? }
```
-/

namespace Sbpf.Run.Runtime

open Lean (Json)

def parseEnv (j : Json) : Except String RuntimeEnv := do
  let sv := (field? j "sysvars").getD (Json.mkObj [])
  let sysvars : SysvarCache :=
    { clock := ← bytes? sv "clock", epochSchedule := ← bytes? sv "epoch_schedule",
      epochRewards := ← bytes? sv "epoch_rewards", rent := ← bytes? sv "rent",
      slotHashes := ← bytes? sv "slot_hashes", stakeHistory := ← bytes? sv "stake_history",
      lastRestartSlot := ← bytes? sv "last_restart_slot" }
  let voteStakes ← (← arrD j "vote_stakes").toList.mapM fun e => do
    let e ← e.getArr?
    return (← bytesOfHex (← e[0]!.getStr?), ← e[1]!.getNat?)
  let trace ← (← arrD j "trace").toList.mapM fun e => do
    let accounts ← (← arrD e "accounts").toList.mapM fun a => do
      let a ← a.getArr?
      return ({ key := ← bytesOfHex (← a[0]!.getStr?), signer := ← a[1]!.getBool?,
                writable := ← a[2]!.getBool? } : InstrAccount)
    return ({ stackHeight := ← getNat e "height", caller := ← getNat e "caller",
              programId := ← bytesOfHex (← (← e.getObjVal? "program").getStr?),
              data := ← bytesOfHex (← (← e.getObjVal? "data").getStr?), accounts } : TraceEntry)
  return { sysvars, epochStake := ← natD j "epoch_stake" 0, voteStakes, trace,
           currentCaller := ← natD j "current_caller" 0,
           nextTopLevel := ← natD j "next_top_level" 1, cpis := ← natD j "cpis" 0 }

end Sbpf.Run.Runtime
