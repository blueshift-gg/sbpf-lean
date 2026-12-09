import Sbpf.Input
import Sbpf.Test.Semantics

/-!
# Tests of the program input (group E)

The serialized layout (note §4.4, §4.5), and two programs run from `Input.initState`
to `Input.finish`: one that writes into an account's data, one that grows it through
the access-violation handler. `make difftest`'s input phase (`conformance/src/input.rs`)
checks the same functions against the runtime; these pin a few values in the build.
-/

namespace Sbpf.Test.InputTests

open Sbpf Sbpf.Input Sbpf.Test

def key (b : Nat) : Bytes := List.replicate 32 (BitVec.ofNat 8 b)

def loader : Account := { key := key 0xa, lamports := 1, data := [], owner := key 0 }
def programAcct : Account := { key := key 2, lamports := 1, data := [], owner := key 0xa }

/-- No accounts, `L` bytes of instruction data (note §4.4). -/
def noAccounts (L : Nat) : Instruction :=
  { accounts := [loader, programAcct], program := 1, ixAccounts := [],
    data := List.replicate L 7 }

-- 8 + 8 + L + 32, padded to 8: one region, the instruction data at +16.
#guard (serialize (noAccounts 0)).toOption.map (·.buffer.length) = some 48
#guard (serialize (noAccounts 3)).toOption.map (·.buffer.length) = some 56
#guard (serialize (noAccounts 3)).toOption.map (·.regions.length) = some 1
#guard (serialize (noAccounts 3)).toOption.map (·.ixDataAddr) = some 0x400000010

/-- One account with 3 bytes of data, owned by the program, writable, passed twice. -/
def oneAccount : Instruction :=
  { accounts := [loader, programAcct,
      { key := key 0x11, lamports := 5, data := [0xaa, 0xbb, 0xcc], owner := key 2 }],
    program := 1,
    ixAccounts := [{ index := 2, signer := true, writable := true },
                   { index := 2, signer := false, writable := false }],
    data := [1, 2] }

def oneSer : Serialized := ((serialize oneAccount).toOption).getD default

-- The header region, the data region (directly mapped, payload = index 2) and the
-- rest, which starts `len + 10 KiB` after the data, 8-aligned in both address spaces.
#guard oneSer.regions.map (fun r => (r.start, r.content.length, r.hostMutable, r.account, r.hostOff))
  = [(0x400000000, 96, true, none, 0), (0x400000060, 3, true, some 2, 0),
     (0x400000060 + 3 + 10240, 85, true, none, 3)]
#guard oneSer.metas.map (·.vmDataAddr) = [0x400000060, 0x400000060]
#guard oneSer.metas.map (·.vmLamportsAddr) = [0x400000050, 0x400000050]
-- the duplicate marker of the second instruction account is the first's position
#guard oneSer.buffer.getD (96 + 8 + 8) 0xff = 0

/-- Run `is` from the entry state of `oneAccount` and finish the instruction. -/
def runOne (is : List Insn) : Option (Except InstrErr (List Account)) :=
  match initState oneAccount 0 100 (32 * 1024) with
  | .error _ => none
  | .ok s0 =>
    match run (prog is) 101 s0 with
    | .exit s => some (finish oneAccount s)
    | _ => none

def dataOf (r : Option (Except InstrErr (List Account))) : Option Bytes :=
  match r with
  | some (.ok accts) => some (accts.getD 2 default).data
  | _ => none

-- `stb [r1 + 96], 0x42`: the store lands in the account (direct mapping).
#guard dataOf (runOne [I 0x72 1 0 96 0x42, I 0xb7 0 0 0 0, exitI]) = some [0x42, 0xbb, 0xcc]
-- A store 20 bytes into the 3-byte account grows it (the handler); setting the data
-- length field to 21 keeps 21 bytes, the new ones zero.
#guard dataOf (runOne [I 0x72 1 0 (96 + 20) 1, I 0x7a 1 0 88 21, I 0xb7 0 0 0 0, exitI])
  = some ([0xaa, 0xbb, 0xcc] ++ List.replicate 17 0 ++ [1])
-- Without the length field the growth is undone by deserialization.
#guard dataOf (runOne [I 0x72 1 0 (96 + 20) 1, I 0xb7 0 0 0 0, exitI]) = some [0xaa, 0xbb, 0xcc]
-- Changing lamports alone unbalances the instruction.
#guard (match runOne [I 0x7a 1 0 80 6, I 0xb7 0 0 0 0, exitI] with
  | some (.error .unbalancedInstruction) => true | _ => false)
-- A data length 10 KiB + 1 above the original is an invalid realloc.
#guard (match runOne [I 0x7a 1 0 88 (3 + 10240 + 1), I 0xb7 0 0 0 0, exitI] with
  | some (.error .invalidRealloc) => true | _ => false)
-- A store that ends past the 10 KiB reserve faults (one that starts there is in the
-- next region, the padding before the rent epoch).
#guard (match initState oneAccount 0 100 (32 * 1024) with
  | .ok s0 => match run (prog [I 0x62 1 0 (96 + 3 + 10240 - 2) 1, exitI]) 101 s0 with
    | .fault .accessViolation => true | _ => false
  | .error _ => false)

/-! ## The instructions sysvar (note §4.5.8) -/

def ixSysvar (owner : Bytes) (data : Bytes) : Account :=
  { key := instructionsSysvarId, lamports := 1, data, owner }

def withSysvar (a : Account) (top : Nat) : Instruction :=
  { noAccounts 0 with accounts := [loader, programAcct, a], topIndex := top }

-- the last two bytes become the top-level index (u16 LE); the rest is kept
#guard (push (withSysvar (ixSysvar sysvarProgramId [9, 9, 9, 9]) 0x0102)).toOption.map
  (·.account 2 |>.data) = some [9, 9, 2, 1]
#guard (push (withSysvar (ixSysvar sysvarProgramId [9, 9]) 0)).toOption.map
  (·.account 2 |>.data) = some [0, 0]
#guard (push (withSysvar (ixSysvar sysvarProgramId [9]) 0)).toOption.isNone
#guard match push (withSysvar (ixSysvar (key 5) [9, 9, 9]) 0) with
  | .error e => e == .invalidAccountOwner | .ok _ => false
-- another key is left alone
#guard (push (withSysvar { ixSysvar (key 5) [9] with key := key 7 } 3)).toOption.map
  (·.account 2 |>.data) = some [9]

end Sbpf.Test.InputTests
