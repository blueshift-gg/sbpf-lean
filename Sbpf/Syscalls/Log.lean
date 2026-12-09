import Sbpf.Syscalls.Basic

/-!
# The logging syscalls (group A)

`sol_log_`, `sol_log_64_`, `sol_log_pubkey`, `sol_log_compute_units_` and `sol_log_data`
(sys/logging.rs), and the text encodings their messages use. Every message goes to the
log collector through `logMsg` (`ic_logger_msg!`, with the collector's byte limit,
`Log.push`). Note §6.12.
-/

namespace Sbpf

/-! ## Encodings -/

/-- Rust's `str::from_utf8` acceptance: well-formed UTF-8 (Unicode table 3-7: no
overlong forms, no surrogates, nothing above U+10FFFF). -/
def validUtf8 : List Nat → Bool
  | [] => true
  | a :: rest =>
    let cont := fun (b : Nat) => 0x80 ≤ b && b ≤ 0xbf
    if a ≤ 0x7f then validUtf8 rest
    else if 0xc2 ≤ a && a ≤ 0xdf then
      match rest with
      | b :: r => cont b && validUtf8 r
      | _ => false
    else if 0xe0 ≤ a && a ≤ 0xef then
      match rest with
      | b :: c :: r =>
        let lo := if a = 0xe0 then 0xa0 else 0x80
        let hi := if a = 0xed then 0x9f else 0xbf
        lo ≤ b && b ≤ hi && cont c && validUtf8 r
      | _ => false
    else if 0xf0 ≤ a && a ≤ 0xf4 then
      match rest with
      | b :: c :: d :: r =>
        let lo := if a = 0xf0 then 0x90 else 0x80
        let hi := if a = 0xf4 then 0x8f else 0xbf
        lo ≤ b && b ≤ hi && cont c && cont d && validUtf8 r
      | _ => false
    else false

/-- Rust's `format!("{v:#x}")`: `0x` and the lowercase hex digits, without leading
zeros. -/
def hexAlt (v : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 v)

def base58Alphabet : List Char :=
  "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".toList

/-- The base-58 digits of `n` (most significant first), with `fuel` digits at most. -/
def base58Digits : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    if n = 0 then acc else base58Digits fuel (n / 58) (base58Alphabet.getD (n % 58) '1' :: acc)

/-- Bitcoin base 58, as `Pubkey`'s `Display` (five8) writes it: one `1` per leading zero
byte, then the digits of the big-endian number. -/
def base58 (bs : List Nat) : String :=
  let zeros := (bs.takeWhile (· = 0)).length
  let n := bs.foldl (fun acc b => acc * 256 + b) 0
  String.ofList (List.replicate zeros '1' ++ base58Digits (2 * bs.length + 1) n [])

def base64Alphabet : List Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList

/-- Standard base 64 with padding (`BASE64_STANDARD`). -/
def base64 : List Nat → List Char
  | [] => []
  | [a] =>
    let n := a * 65536
    [c (n / 262144), c (n / 4096 % 64), '=', '=']
  | [a, b] =>
    let n := a * 65536 + b * 256
    [c (n / 262144), c (n / 4096 % 64), c (n / 64 % 64), '=']
  | a :: b :: d :: rest =>
    let n := a * 65536 + b * 256 + d
    c (n / 262144) :: c (n / 4096 % 64) :: c (n / 64 % 64) :: c (n % 64) :: base64 rest
where c (k : Nat) : Char := base64Alphabet.getD k 'A'

/-- The message prefix of `stable_log::program_log` (rt/stable_log.rs:42-44). -/
def programLog (msg : Bytes) : Bytes := strBytes "Program log: " ++ msg

/-- `translate_string_and_do` (sys/lib.rs:581-597): the `len` bytes at `addr` (a load
slice, never translated when empty), which must be valid UTF-8 (`InvalidString`). -/
def translateString (addr : BitVec 64) (len : Nat) : SysM Bytes := do
  let _ ← translateSlice false addr len 1 1
  let bs ← readMem addr len
  if validUtf8 (bs.map (·.toNat)) then pure bs else sysFail

namespace Log

/-- `sol_log_(addr, len)` (sys/logging.rs:4-36): charge `max(100, len)`, translate the
string, log `Program log: <msg>`. -/
def log : SyscallImpl where
  exec := do
    let addr ← arg 1
    let len := (← arg 2).toNat
    consume (max syscallBaseCost len)
    let msg ← translateString addr len
    logMsg (programLog msg)
    ret 0

/-- `sol_log_64_(a1..a5)` (sys/logging.rs:38-58): charge 100, log
`Program log: {a1:#x}, {a2:#x}, {a3:#x}, {a4:#x}, {a5:#x}`. -/
def log64 : SyscallImpl where
  exec := do
    let a ← [1, 2, 3, 4, 5].mapM fun k => arg k
    consume log64Units
    logMsg (programLog (strBytes (", ".intercalate (a.map fun v => hexAlt v.toNat))))
    ret 0

/-- `sol_log_compute_units_()` (sys/logging.rs:60-81): charge 100, log
`Program consumption: <remaining> units remaining` (the meter after the charge; no
`Program log: ` prefix). -/
def logComputeUnits : SyscallImpl where
  exec := do
    consume syscallBaseCost
    let r ← remaining
    logMsg (strBytes s!"Program consumption: {r} units remaining")
    ret 0

/-- `sol_log_pubkey(addr)` (sys/logging.rs:83-107): charge 100, translate a `Pubkey`
(32 bytes, alignment 1), log it in base 58. -/
def logPubkey : SyscallImpl where
  exec := do
    let addr ← arg 1
    consume logPubkeyUnits
    let _ ← translateType false addr 32 1
    let key ← readMem addr 32
    logMsg (programLog (strBytes (base58 (key.map (·.toNat)))))
    ret 0

/-- The `(ptr, len)` of the `n` `VmSlice<u8>`s (16 bytes each) at `addr`. -/
def readSlices (addr : BitVec 64) (n : Nat) : SysM (List (BitVec 64 × BitVec 64)) :=
  (List.range n).mapM fun i => do
    let p ← readU64 (addr + BitVec.ofNat 64 (16 * i))
    let l ← readU64 (addr + BitVec.ofNat 64 (16 * i + 8))
    pure (p, l)

/-- `sol_log_data(addr, n)` (sys/logging.rs:109-154): charge 100; translate the `n`
`VmSlice<u8>`s at `addr` (16 bytes each, alignment 8); charge `100 * n` (saturating),
then the sum of their lengths (saturating); translate each field in order; log
`Program data: ` and the fields in base 64, separated by spaces. -/
def logData : SyscallImpl where
  exec := do
    let addr ← arg 1
    let n := (← arg 2).toNat
    consume syscallBaseCost
    let _ ← translateSlice false addr n 16 8
    let fields ← readSlices addr n
    consume (satMul syscallBaseCost n)
    consume (fields.foldl (fun t f => satAdd t f.2.toNat) 0)
    let datas ← fields.mapM fun (p, l) => do
      let _ ← translateSlice false p l.toNat 1 1
      readMem p l.toNat
    let enc := datas.map fun d => String.ofList (base64 (d.map (·.toNat)))
    logMsg (strBytes ("Program data: " ++ " ".intercalate enc))
    ret 0

end Log

end Sbpf
