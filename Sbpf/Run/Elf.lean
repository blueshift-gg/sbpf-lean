import Sbpf.Elf
import Sbpf.Run.Json

/-!
# `sbpf-run`'s ELF mode

A line `{"elf": hex}` loads the ELF with `Sbpf.loadElf` (`Executable::load` plus
`RequisiteVerifier`) instead of running a case. The outcome is

```
{ "status": "ok", "text": hex, "text_vaddr": n, "text_offset": n,
  "rodata": hex, "rodata_vaddr": n, "rodata_offset": n, "rodata_host_off": n,
  "entry": n }
{ "status": "error", "kind": str }      -- `LoadError.toString`: the Rust Debug text
{ "status": "lenient", "version": n }   -- e_flags 0..2: lenient parser, not modelled
```

`conformance/src/elf_load.rs` is the client.
-/

namespace Sbpf.Run.Elf

open Lean (Json)
open Sbpf.Elf

def hexOf (b : ByteArray) : String := toHex (b.toList.map (·.toBitVec))

def runCase (j : Json) : Except String Json := do
  let b ← ofHex (← (← j.getObjVal? "elf").getStr?)
  let J := fun {α} [Lean.ToJson α] (x : α) => Lean.toJson x
  -- the loader's own fields (text offset) come from `load`; `loadElf` adds the verifier
  match loadElf b, load b with
  | .ok (p, ro, entry), .ok l =>
    pure <| Json.mkObj [("status", J "ok"), ("text", J (hexOf p.text)),
      ("text_vaddr", J p.vaddr.toNat), ("text_offset", J l.textOffset),
      ("rodata", J (hexOf ro.bytes)), ("rodata_vaddr", J ro.region.start.toNat),
      ("rodata_offset", J l.rodataOffset), ("rodata_host_off", J ro.region.hostOff),
      ("entry", J entry)]
  | .error (.lenient v), _ => pure <| Json.mkObj [("status", J "lenient"), ("version", J v)]
  | .error e, _ => pure <| Json.mkObj [("status", J "error"), ("kind", J e.toString)]
  | .ok _, .error _ => throw "loadElf succeeded without load"

end Sbpf.Run.Elf
