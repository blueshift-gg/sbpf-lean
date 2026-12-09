import Lean.Data.Json
import Sbpf.State

/-!
# JSON helpers of `sbpf-run`

Hex byte strings and optional fields, shared by `Sbpf/Main.lean` and the per-group
environment readers `Sbpf/Run/<Group>.lean`.
-/

namespace Sbpf.Run

open Lean (Json)

def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def ofHex (s : String) : Except String ByteArray := do
  let cs := s.toList.toArray
  if cs.size % 2 != 0 then throw "odd-length hex"
  let mut out := ByteArray.emptyWithCapacity (cs.size / 2)
  for k in [0:cs.size / 2] do
    match hexDigit cs[2 * k]!, hexDigit cs[2 * k + 1]! with
    | some a, some b => out := out.push (a * 16 + b).toUInt8
    | _, _ => throw "bad hex digit"
  return out

def hexChars : Array Char := "0123456789abcdef".toList.toArray

def toHex (bs : List (BitVec 8)) : String :=
  bs.foldl (fun acc b => (acc.push hexChars[b.toNat / 16]!).push hexChars[b.toNat % 16]!) ""

/-- A hex string as `Bytes`. -/
def bytesOfHex (s : String) : Except String Bytes := do
  return (← ofHex s).toList.map (·.toBitVec)

def getNat (j : Json) (k : String) : Except String Nat := do
  (← j.getObjVal? k).getNat?

/-- Field `k` of `j` if present (and not `null`). -/
def field? (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok Json.null => none
  | .ok v => some v
  | .error _ => none

/-- Natural field `k`, or `d` when absent. -/
def natD (j : Json) (k : String) (d : Nat) : Except String Nat :=
  match field? j k with
  | some v => v.getNat?
  | none => pure d

/-- Hex field `k` as bytes, if present. -/
def bytes? (j : Json) (k : String) : Except String (Option Bytes) :=
  match field? j k with
  | some v => do return some (← bytesOfHex (← v.getStr?))
  | none => pure none

/-- Hex field `k` as bytes, or `d` when absent. -/
def bytesD (j : Json) (k : String) (d : Bytes) : Except String Bytes := do
  return (← bytes? j k).getD d

/-- Array field `k`, or `[]` when absent. -/
def arrD (j : Json) (k : String) : Except String (Array Json) :=
  match field? j k with
  | some v => v.getArr?
  | none => pure #[]

end Sbpf.Run
