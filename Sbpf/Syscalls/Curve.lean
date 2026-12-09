import Sbpf.Syscalls.Basic
import Sbpf.Syscalls.Curve.Ed25519
import Sbpf.Syscalls.Curve.Bn254
import Sbpf.Syscalls.Curve.Secp256k1
import Sbpf.Syscalls.Curve.BigModExp

/-!
# The curve and big-integer syscalls (group C)

`sol_secp256k1_recover`, `sol_curve_validate_point`, `sol_curve_group_op`,
`sol_curve_multiscalar_mul`, `sol_curve_decompress`, `sol_curve_pairing_map`,
`sol_alt_bn128_group_op`, `sol_alt_bn128_compression`, `sol_big_mod_exp`,
`sol_poseidon` (sys/lib.rs:911-2700; note §6.17). Feature set `all_enabled`: BLS12-381,
the alt_bn128 little-endian and G2 operations are enabled and `abort_on_invalid_curve`
is on, so an unknown curve id or operation is a `SyscallError` (`InvalidAttribute`)
everywhere, never `r0 = 1`.

## What is concrete and what is an oracle

Concrete (computed here, `Sbpf/Syscalls/Curve/*.lean`): the costs, the dispatch, every
translation in source order, the length checks, `r0` and the writes of every syscall;
and the mathematics of big-integer modular exponentiation, Curve25519 Edwards and
Ristretto (validation, add, sub, mul, multiscalar mul), secp256k1 recovery, and bn254
G1/G2 parsing, validation (incl. the G2 subgroup), addition, multiplication,
compression and decompression.

Oracle (`CurveEnv.oracle`, a table keyed by primitive name and exact input bytes; a
missing answer reads as failure and is recorded in `CurveState.misses`):

| primitive | input | answer |
|---|---|---|
| `bn254_pairing_{be,le}` | the whole input (a non-empty multiple of 192 bytes whose points the model has already validated) | the 32-byte result |
| `bls12_381_g{1,2}_validate_{be,le}` | the point (96 / 192 bytes) | `[]` if valid |
| `bls12_381_g{1,2}_{add,sub}_{be,le}` | left ‖ right point | the point |
| `bls12_381_g{1,2}_mul_{be,le}` | scalar (32) ‖ point | the point |
| `bls12_381_g{1,2}_decompress_{be,le}` | the compressed point (48 / 96 bytes) | the point (96 / 192) |
| `bls12_381_pairing_{be,le}` | the `n` G1 points ‖ the `n` G2 points | the 576-byte Gt element |
| `poseidon_{be,le}` | each input as 8-byte LE length ‖ bytes | the 32-byte hash |
-/

namespace Sbpf

open Crypto

namespace Curve

/-! ## Costs (rt/execution_budget.rs:207-262) -/

def secp256k1RecoverCost : Nat := 25000
def edwardsValidateCost : Nat := 159
def edwardsAddCost : Nat := 473
def edwardsSubCost : Nat := 475
def edwardsMulCost : Nat := 2177
def edwardsMsmBaseCost : Nat := 2273
def edwardsMsmIncrementalCost : Nat := 758
def ristrettoValidateCost : Nat := 169
def ristrettoAddCost : Nat := 521
def ristrettoSubCost : Nat := 519
def ristrettoMulCost : Nat := 2208
def ristrettoMsmBaseCost : Nat := 2303
def ristrettoMsmIncrementalCost : Nat := 788
def bn254G1AddCost : Nat := 334
def bn254G2AddCost : Nat := 535
def bn254G1MulCost : Nat := 3840
def bn254G2MulCost : Nat := 15670
def bn254PairingFirstCost : Nat := 36364
def bn254PairingOtherCost : Nat := 12121
def sha256BaseCost : Nat := 85
def bn254G1CompressCost : Nat := 30
def bn254G1DecompressCost : Nat := 398
def bn254G2CompressCost : Nat := 86
def bn254G2DecompressCost : Nat := 13610
def poseidonCostA : Nat := 61
def poseidonCostC : Nat := 542

/-- BLS12-381 costs by group (`false`: G1) and operation. -/
def blsAddCost (g2 : Bool) : Nat := if g2 then 203 else 128
def blsSubCost (g2 : Bool) : Nat := if g2 then 204 else 129
def blsMulCost (g2 : Bool) : Nat := if g2 then 8255 else 4627
def blsDecompressCost (g2 : Bool) : Nat := if g2 then 3050 else 2100
def blsValidateCost (g2 : Bool) : Nat := if g2 then 1968 else 1565
def blsOnePairCost : Nat := 25445
def blsAdditionalPairCost : Nat := 13023

/-- BLS12-381 sizes: an uncompressed point, a compressed one, a scalar, a Gt element. -/
def blsPointSize (g2 : Bool) : Nat := if g2 then 192 else 96
def blsCompressedSize (g2 : Bool) : Nat := if g2 then 96 else 48
def blsScalarSize : Nat := 32
def gtSize : Nat := 576

/-! ## Curve ids (solana-define-syscall 5.2.0 `curve_constants`) -/

def curve25519Edwards : Nat := 0
def curve25519Ristretto : Nat := 1
/-- Bit 7 of a curve id or alt_bn128 operation selects the other byte order: big-endian
for the BLS12-381 curve ids (`BLS12_381_*_BE = id | 0x80`), little-endian for the
alt_bn128 operations (`LE_FLAG = 0x80`, solana-bn254 lib.rs). -/
def endianBit : Nat := 0x80

/-- BLS12-381 G1 (`5`, `5 | 0x80`) or G2 (`6`, `6 | 0x80`): `some (g2, be)`. -/
def blsGroup (id : Nat) : Option (Bool × Bool) :=
  if id = 5 then some (false, false) else if id = 5 + endianBit then some (false, true)
  else if id = 6 then some (true, false) else if id = 6 + endianBit then some (true, true)
  else none

def endianTag (be : Bool) : String := if be then "be" else "le"

def blsName (g2 : Bool) (op : String) (be : Bool) : String :=
  s!"bls12_381_{if g2 then "g2" else "g1"}_{op}_{endianTag be}"

/-! ## Helpers -/

/-- Ask the oracle (see the module doc). -/
def oracle (name : String) (input : Bytes) : SysM (Option Bytes) := fun s =>
  match s.env.curve.oracle.find? (fun e => e.1 == name && e.2.1 == input) with
  | some e => .ok (e.2.2, s)
  | none =>
    .ok (none, { s with sys := { s.sys with curve :=
      { s.sys.curve with misses := s.sys.curve.misses ++ [(name, input)] } } })

/-- Translate `&T` of `size` bytes (alignment 1) for load and read it. -/
def load (addr : BitVec 64) (size : Nat) : SysM Bytes := do
  let _ ← translateType false addr size 1
  readMem addr size

/-- Translate `&[u8]` of `len` bytes for load and read it. -/
def loadSlice (addr : BitVec 64) (len : Nat) : SysM Bytes := do
  let _ ← translateSlice false addr len 1 1
  readMem addr len

/-- The `n` chunks of `k` bytes of `bs`. -/
def chunks (k n : Nat) (bs : Bytes) : List Bytes :=
  (List.range n).map fun i => slice bs (k * i) k

/-- On `some out`: `translate_mut!` of `&mut MaybeUninit<T>` (`slice = false`) or
`&mut [MaybeUninit<u8>]` at `addr`, write `out`, return 0; on `none` return 1. -/
def finish (slc : Bool) (addr : BitVec 64) (res : Option Bytes) : SysM Unit :=
  match res with
  | none => ret 1
  | some out => do
    translateMut [if slc then MutRef.slc addr out.length 1 1 else MutRef.type addr out.length 1]
    writeMem addr out
    ret 0

/-! ## `sol_secp256k1_recover` -/

/-- `sol_secp256k1_recover(hash, recovery_id, signature, result)` (sys/lib.rs:911-977):
charge 25 000; `translate_mut!` the 64-byte result (a mapping check only); translate the
32-byte hash and the 64-byte signature; recover (`Crypto.Secp256k1.recover`): an error
returns its code (2 bad recovery id, 3 bad signature) and writes nothing; otherwise
`translate_mut!` the result again, write `x ‖ y`, return 0. -/
def secp256k1Recover : SyscallImpl where
  exec := do
    let hashA ← arg 1
    let recId ← arg 2
    let sigA ← arg 3
    let res ← arg 4
    consume secp256k1RecoverCost
    translateMut [MutRef.slc res 64 1 1]
    let hash ← loadSlice hashA 32
    let sig ← loadSlice sigA 64
    match Secp256k1.recover hash recId.toNat sig with
    | .error e => ret (BitVec.ofNat 64 e)
    | .ok pk => finish true res (some pk)
  writes s := [((s.reg 4).toNat, 64)]

/-! ## `sol_curve_validate_point` -/

/-- `sol_curve_validate_point(curve, point)` (sys/lib.rs:979-1115): Edwards (0) and
Ristretto (1): charge 159 / 169, translate the 32-byte point, return 0 if it decodes
else 1; BLS12-381 G1/G2 (5, 6, `| 0x80` big-endian): charge 1 565 / 1 968, translate the
96 / 192-byte point, return 0 if the oracle says valid else 1; any other id fails
before charging. -/
def curveValidatePoint : SyscallImpl where
  exec := do
    let curve := (← arg 1).toNat
    let pt ← arg 2
    if curve = curve25519Edwards ∨ curve = curve25519Ristretto then
      let r := curve == curve25519Ristretto
      consume (if r then ristrettoValidateCost else edwardsValidateCost)
      let a ← load pt 32
      ret (if Ed25519.validate r a then 0 else 1)
    else match blsGroup curve with
      | some (g2, be) =>
        consume (blsValidateCost g2)
        let a ← load pt (blsPointSize g2)
        let v ← oracle (blsName g2 "validate" be) a
        ret (if v.isSome then 0 else 1)
      | none => sysFail

/-! ## `sol_curve_group_op` -/

/-- One group operation: charge `cost`, translate the left (`lsize` bytes) and right
(`rsize`) inputs, compute, then `finish` with a `&mut MaybeUninit<Point>`. -/
def groupOpCase (cost lsize rsize : Nat) (l r res : BitVec 64)
    (f : Bytes → Bytes → SysM (Option Bytes)) : SysM Unit := do
  consume cost
  let a ← load l lsize
  let b ← load r rsize
  finish false res (← f a b)

/-- `sol_curve_group_op(curve, op, left, right, result)` (sys/lib.rs:1215-1707):
operations add (0), sub (1), mul (2; left is the 32-byte scalar, right the point).
Edwards / Ristretto: charge 473 / 521, 475 / 519, 2 177 / 2 208, compute
(`Crypto.Ed25519`); BLS12-381 G1 / G2: charge 128 / 203, 129 / 204, 4 627 / 8 255, ask
the oracle. `None` returns 1 (nothing written); otherwise the point is written
through `translate_mut!` and 0 returned. An unknown curve or operation fails before
charging. -/
def curveGroupOp : SyscallImpl where
  exec := do
    let curve := (← arg 1).toNat
    let op := (← arg 2).toNat
    let l ← arg 3
    let r ← arg 4
    let res ← arg 5
    if curve = curve25519Edwards ∨ curve = curve25519Ristretto then
      let rist := curve == curve25519Ristretto
      if op = 0 then
        groupOpCase (if rist then ristrettoAddCost else edwardsAddCost) 32 32 l r res
          fun a b => pure (Ed25519.addOp rist a b)
      else if op = 1 then
        groupOpCase (if rist then ristrettoSubCost else edwardsSubCost) 32 32 l r res
          fun a b => pure (Ed25519.subOp rist a b)
      else if op = 2 then
        groupOpCase (if rist then ristrettoMulCost else edwardsMulCost) 32 32 l r res
          fun a b => pure (Ed25519.mulOp rist a b)
      else sysFail
    else match blsGroup curve with
      | some (g2, be) =>
        let n := blsPointSize g2
        let q := fun (name : String) (a b : Bytes) => oracle (blsName g2 name be) (a ++ b)
        if op = 0 then groupOpCase (blsAddCost g2) n n l r res (q "add")
        else if op = 1 then groupOpCase (blsSubCost g2) n n l r res (q "sub")
        else if op = 2 then groupOpCase (blsMulCost g2) blsScalarSize n l r res (q "mul")
        else sysFail
      | none => sysFail
  writes s :=
    let curve := (s.reg 1).toNat
    [((s.reg 5).toNat, match blsGroup curve with | some (g2, _) => blsPointSize g2 | none => 32)]

/-! ## `sol_curve_multiscalar_mul` -/

/-- `sol_curve_multiscalar_mul(curve, scalars, points, n, result)` (sys/lib.rs:1709-1826):
`n > 512` fails (`InvalidLength`) before anything; Edwards / Ristretto charge
`2 273 + 758 (n - 1)` / `2 303 + 788 (n - 1)` (saturating), translate the `n` scalars
and the `n` points (32 bytes each), compute `Σ sᵢ·Pᵢ` (every scalar canonical, every
point decoding, else 1); any other curve fails before charging. -/
def curveMultiscalarMul : SyscallImpl where
  exec := do
    let curve := (← arg 1).toNat
    let sA ← arg 2
    let pA ← arg 3
    let n := (← arg 4).toNat
    let res ← arg 5
    if n > 512 then sysFail
    if curve = curve25519Edwards ∨ curve = curve25519Ristretto then
      let rist := curve == curve25519Ristretto
      consume (if rist then satAdd ristrettoMsmBaseCost (satMul ristrettoMsmIncrementalCost (n - 1))
        else satAdd edwardsMsmBaseCost (satMul edwardsMsmIncrementalCost (n - 1)))
      let _ ← translateSlice false sA n 32 1
      let _ ← translateSlice false pA n 32 1
      let ss ← readMem sA (32 * n)
      let ps ← readMem pA (32 * n)
      finish false res (Ed25519.msmOp rist (chunks 32 n ss) (chunks 32 n ps))
    else sysFail
  writes s := [((s.reg 5).toNat, 32)]

/-! ## `sol_curve_decompress` -/

/-- `sol_curve_decompress(curve, point, result)` (sys/lib.rs:1117-1214): BLS12-381 G1 /
G2 only: charge 2 100 / 3 050, translate the 48 / 96-byte compressed point, ask the
oracle; any other curve fails before charging. -/
def curveDecompress : SyscallImpl where
  exec := do
    let curve := (← arg 1).toNat
    let pt ← arg 2
    let res ← arg 3
    match blsGroup curve with
    | some (g2, be) =>
      consume (blsDecompressCost g2)
      let a ← load pt (blsCompressedSize g2)
      finish false res (← oracle (blsName g2 "decompress" be) a)
    | none => sysFail
  writes s :=
    [((s.reg 3).toNat, match blsGroup (s.reg 1).toNat with | some (g2, _) => blsPointSize g2 | none => 0)]

/-! ## `sol_curve_pairing_map` -/

/-- `sol_curve_pairing_map(curve, n, g1s, g2s, result)` (sys/lib.rs:1828-1910): BLS12-381
(4, `| 0x80` big-endian) only: charge `25 445 + 13 023 (n - 1)` (saturating), translate
the `n` G1 points (96 bytes each) and the `n` G2 points (192), ask the oracle, write the
576-byte Gt element; any other curve fails before charging. -/
def curvePairingMap : SyscallImpl where
  exec := do
    let curve := (← arg 1).toNat
    let n := (← arg 2).toNat
    let g1A ← arg 3
    let g2A ← arg 4
    let res ← arg 5
    if curve = 4 ∨ curve = 4 + endianBit then
      let be := curve == 4 + endianBit
      consume (satAdd blsOnePairCost (satMul blsAdditionalPairCost (n - 1)))
      let _ ← translateSlice false g1A n 96 1
      let _ ← translateSlice false g2A n 192 1
      let g1s ← readMem g1A (96 * n)
      let g2s ← readMem g2A (192 * n)
      finish false res (← oracle s!"bls12_381_pairing_{endianTag be}" (g1s ++ g2s))
    else sysFail
  writes s := [((s.reg 5).toNat, gtSize)]

/-! ## `sol_alt_bn128_group_op` -/

/-- The pairing's cost for an `input_size`-byte input (sys/lib.rs:2189-2201). -/
def bn254PairingCost (size : Nat) : Nat :=
  satAdd (satAdd (satAdd (satAdd bn254PairingFirstCost
    (satMul bn254PairingOtherCost (size / 192 - 1))) sha256BaseCost) size) 32

/-- The pairing (`alt_bn128_versioned_pairing(V1)`): the input checks are concrete
(`Bn254.pairingValid`); with no pairs the product is 1; otherwise the oracle. -/
def bn254Pairing (be : Bool) (input : Bytes) : SysM (Option Bytes) :=
  if !Bn254.pairingValid be input then pure none
  else if input.isEmpty then pure (some (if be then Crypto.beBytes 32 1 else leBytes 32 1))
  else oracle s!"bn254_pairing_{endianTag be}" input

/-- The operations of `sol_alt_bn128_group_op`: `(cost, output size, computation)`. -/
def bn254Op (op size : Nat) : Option (Nat × Nat × (Bytes → SysM (Option Bytes))) :=
  let be := op < endianBit
  let o := op % endianBit
  if op ≥ 2 * endianBit then none
  else if o = 0 then some (bn254G1AddCost, 64, fun i => pure (Bn254.g1Add be i))
  else if o = 4 then some (bn254G2AddCost, 128, fun i => pure (Bn254.g2Add be i))
  else if o = 2 then some (bn254G1MulCost, 64, fun i => pure (Bn254.g1Mul be i))
  else if o = 6 then some (bn254G2MulCost, 128, fun i => pure (Bn254.g2Mul be i))
  else if o = 3 then some (bn254PairingCost size, 32, bn254Pairing be)
  else none

/-- `sol_alt_bn128_group_op(op, input, input_size, result)` (sys/lib.rs:2126-2268): G1
add (0), G2 add (4), G1 mul (2), G2 mul (6), pairing (3), `| 0x80` little-endian; any
other op (incl. the subtractions 1, 5) fails before charging. Charge; `translate_mut!`
the result (a mapping check only); translate the input; compute (`Crypto.Bn254`, the
pairing product from the oracle); an error returns 1, else `translate_mut!` the result
again, write it, return 0. -/
def altBn128GroupOp : SyscallImpl where
  exec := do
    let op := (← arg 1).toNat
    let inA ← arg 2
    let size := (← arg 3).toNat
    let res ← arg 4
    match bn254Op op size with
    | none => sysFail
    | some (cost, out, f) =>
      consume cost
      translateMut [MutRef.slc res out 1 1]
      let input ← loadSlice inA size
      finish true res (← f input)
  writes s :=
    [((s.reg 4).toNat, match bn254Op (s.reg 1).toNat 0 with | some (_, n, _) => n | none => 0)]

/-! ## `sol_alt_bn128_compression` -/

/-- The operations of `sol_alt_bn128_compression`: `(cost, output size, computation)`. -/
def bn254CompressionOp (op : Nat) : Option (Nat × Nat × (Bytes → Option Bytes)) :=
  let be := op < endianBit
  let o := op % endianBit
  if op ≥ 2 * endianBit then none
  else if o = 0 then some (syscallBaseCost + bn254G1CompressCost, 32, Bn254.g1Compress be)
  else if o = 1 then some (syscallBaseCost + bn254G1DecompressCost, 64, Bn254.g1Decompress be)
  else if o = 2 then some (syscallBaseCost + bn254G2CompressCost, 64, Bn254.g2Compress be)
  else if o = 3 then some (syscallBaseCost + bn254G2DecompressCost, 128, Bn254.g2Decompress be)
  else none

/-- `sol_alt_bn128_compression(op, input, input_size, result)` (sys/lib.rs:2538-2700): G1
compress (0), G1 decompress (1), G2 compress (2), G2 decompress (3), `| 0x80`
little-endian; any other op fails before charging. Charge `100 +` 30 / 398 / 86 / 13 610;
`translate_mut!` the result (32 / 64 / 64 / 128 bytes, a mapping check only); translate
the input; an error returns 1, else write the result as for the group op. -/
def altBn128Compression : SyscallImpl where
  exec := do
    let op := (← arg 1).toNat
    let inA ← arg 2
    let size := (← arg 3).toNat
    let res ← arg 4
    match bn254CompressionOp op with
    | none => sysFail
    | some (cost, out, f) =>
      consume cost
      translateMut [MutRef.slc res out 1 1]
      let input ← loadSlice inA size
      finish true res (f input)
  writes s :=
    [((s.reg 4).toNat, match bn254CompressionOp (s.reg 1).toNat with | some (_, n, _) => n | none => 0)]

/-! ## `sol_big_mod_exp` -/

/-- `sol_big_mod_exp(params, result)` (sys/lib.rs:2368-2445): charge 422; translate the
48-byte `BigModExpParams` (`base, base_len, exponent, exponent_len, modulus,
modulus_len`, alignment 8); a length above 512 fails (`InvalidLength`); translate the
exponent; charge the operation cost (`BigModExp.opCost`; one that does not fit a `u64`
drains the meter and fails, unreachable with lengths ≤ 512); translate the base and the
modulus; an invalid modulus (even, or ≤ 1) fails (`InvalidAttribute`); `translate_mut!`
the `modulus_len`-byte result, write `base ^ exponent mod modulus`, return 0. -/
def bigModExp : SyscallImpl where
  exec := do
    let pA ← arg 1
    let res ← arg 2
    consume BigModExp.baseCost
    let _ ← translateType false pA 48 8
    let f := fun (i : Nat) => do return (← readU64 (pA + BitVec.ofNat 64 (8 * i))).toNat
    let bA ← f 0
    let bl ← f 1
    let eA ← f 2
    let el ← f 3
    let mA ← f 4
    let ml ← f 5
    if bl > BigModExp.maxBytes ∨ el > BigModExp.maxBytes ∨ ml > BigModExp.maxBytes then sysFail
    let exp ← loadSlice (BitVec.ofNat 64 eA) el
    let c ← match BigModExp.opCost bl ml exp with
      | none => do consume u64Max; sysFail
      | some c => pure c
    consume c
    let base ← loadSlice (BitVec.ofNat 64 bA) bl
    let modulus ← loadSlice (BitVec.ofNat 64 mA) ml
    match BigModExp.bigModExp base exp modulus with
    | none => sysFail
    | some v => finish true res (some v)
  writes s := [((s.reg 2).toNat, (readLE s.mem (s.reg 1 + 40) 8).toNat)]

/-! ## `sol_poseidon` -/

/-- The `(ptr, len)` of the `n` `VmSlice<u8>`s (16 bytes each) at `addr`. -/
def readVmSlices (addr : BitVec 64) (n : Nat) : SysM (List (BitVec 64 × Nat)) :=
  (List.range n).mapM fun i => do
    let p ← readU64 (addr + BitVec.ofNat 64 (16 * i))
    let l ← readU64 (addr + BitVec.ofNat 64 (16 * i + 8))
    pure (p, l.toNat)

/-- The oracle input of `poseidon_*`: each input as its 8-byte LE length and bytes. -/
def poseidonInput (vals : List Bytes) : Bytes :=
  vals.foldr (fun v acc => leBytes 8 v.length ++ v ++ acc) []

/-- `sol_poseidon(parameters, endianness, vals, n, result)` (sys/lib.rs:2449-2510):
`parameters ≠ 0` or `endianness ∉ {0 (BE), 1 (LE)}` fails before charging; `n > 12`
logs `Poseidon hashing n sequences is not supported` and fails (`InvalidLength`);
charge `61 n² + 542`; `translate_mut!` the 32-byte result (a mapping check only);
translate the `n` `VmSlice<u8>`s (16 bytes, alignment 8), then each input; the hash is
the oracle's (`None`: return 1); write it through `translate_mut!`, return 0. -/
def poseidon : SyscallImpl where
  exec := do
    let params := (← arg 1).toNat
    let endian := (← arg 2).toNat
    let valsA ← arg 3
    let n := (← arg 4).toNat
    let res ← arg 5
    if params ≠ 0 then sysFail
    if endian > 1 then sysFail
    if n > 12 then
      logMsg (strBytes s!"Poseidon hashing {n} sequences is not supported")
      sysFail
    consume (poseidonCostA * (n * n) + poseidonCostC)
    translateMut [MutRef.slc res 32 1 1]
    let _ ← translateSlice false valsA n 16 8
    let slices ← readVmSlices valsA n
    let vals ← slices.mapM fun (p, l) => loadSlice p l
    finish true res (← oracle s!"poseidon_{endianTag (endian == 0)}" (poseidonInput vals))
  writes s := [((s.reg 5).toNat, 32)]

end Curve

end Sbpf
