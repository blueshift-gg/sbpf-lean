import Sbpf.Syscalls.Log

/-!
# The hash syscalls (group B)

`sol_sha256`, `sol_keccak256`, `sol_blake3` and `sol_sha512` (`SyscallHash<H>`,
sys/lib.rs:2717-2788), with the four hash functions implemented concretely:

* SHA-256 and SHA-512 (FIPS 180-4), as `solana-sha256-hasher` 3.1.0 (`sha2::Sha256`) and
  `solana-sha512-hasher` 1.0.1 (`sha2::Sha512`) compute them off-chain;
* Keccak-256 as `solana-keccak-hasher` 3.1.0 uses it: `sha3::Keccak256`, i.e. the
  **original** Keccak padding (`0x01 … 0x80`, not SHA3-256's `0x06`), rate 136 bytes;
* BLAKE3's default hash (`blake3::Hasher::new()`, 32-byte output) with the full chunk
  tree, as `solana-blake3-hasher` 3.1.0 calls `blake3` 1.8.

Every hasher absorbs the slices one after another, so the digest is that of their
concatenation. Note §6.16.
-/

namespace Sbpf

namespace Crypto

/-! ## Byte helpers -/

/-- The bytes of a `Bytes` value. -/
def toByteArray (bs : Bytes) : ByteArray := ⟨(bs.map fun b => b.toNat.toUInt8).toArray⟩

/-- The `Bytes` of a byte array. -/
def ofByteArray (a : ByteArray) : Bytes := a.toList.map fun b => b.toBitVec

/-- Byte `i` (0 past the end). -/
@[inline] def byteAt (a : ByteArray) (i : Nat) : UInt8 := if h : i < a.size then a[i] else 0

/-- The big-endian `u32` at byte offset `o`. -/
def be32 (a : ByteArray) (o : Nat) : UInt32 :=
  (List.range 4).foldl (fun acc k => (acc <<< 8) ||| (byteAt a (o + k)).toUInt32) 0

/-- The big-endian `u64` at byte offset `o`. -/
def be64 (a : ByteArray) (o : Nat) : UInt64 :=
  (List.range 8).foldl (fun acc k => (acc <<< 8) ||| (byteAt a (o + k)).toUInt64) 0

/-- The little-endian `u32` at byte offset `o` (0 bytes past the end). -/
def le32 (a : ByteArray) (o : Nat) : UInt32 :=
  (List.range 4).foldr (fun k acc => (acc <<< 8) ||| (byteAt a (o + k)).toUInt32) 0

/-- The little-endian `u64` at byte offset `o` (0 bytes past the end). -/
def le64 (a : ByteArray) (o : Nat) : UInt64 :=
  (List.range 8).foldr (fun k acc => (acc <<< 8) ||| (byteAt a (o + k)).toUInt64) 0

def bytesBE32 (w : UInt32) : List UInt8 := [(w >>> 24).toUInt8, (w >>> 16).toUInt8, (w >>> 8).toUInt8, w.toUInt8]
def bytesBE64 (w : UInt64) : List UInt8 := (List.range 8).map fun k => (w >>> (8 * (7 - k).toUInt64)).toUInt8
def bytesLE32 (w : UInt32) : List UInt8 := [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8]
def bytesLE64 (w : UInt64) : List UInt8 := (List.range 8).map fun k => (w >>> (8 * k).toUInt64).toUInt8

/-- Merkle-Damgård padding: `0x80`, zeros up to `block - lenBytes` mod `block`, then the
message length in bits, big-endian in `lenBytes` bytes. -/
def mdPad (m : ByteArray) (block lenBytes : Nat) : ByteArray :=
  let n := m.size
  let z := (block - (n + 1 + lenBytes) % block) % block
  let bits := 8 * n
  let len := (List.range lenBytes).map fun k => (bits / 2 ^ (8 * (lenBytes - 1 - k))).toUInt8
  m ++ ⟨#[0x80]⟩ ++ ⟨(List.replicate z (0 : UInt8)).toArray⟩ ++ ⟨len.toArray⟩

@[inline] def rotr32 (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))
@[inline] def rotr64 (x : UInt64) (n : UInt64) : UInt64 := (x >>> n) ||| (x <<< (64 - n))
@[inline] def rotl64 (x : UInt64) (n : UInt64) : UInt64 :=
  if n = 0 then x else (x <<< n) ||| (x >>> (64 - n))

/-! ## SHA-256 (FIPS 180-4 §6.2) -/

def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- SHA-256's initial hash value; also BLAKE3's IV. -/
def sha256H0 : Array UInt32 :=
  #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-- The SHA-256 compression of the 64-byte block at offset `o`. -/
def sha256Block (h : Array UInt32) (m : ByteArray) (o : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := (List.range 16).toArray.map fun t => be32 m (o + 4 * t)
  for t in [16:64] do
    let x := w[t - 15]!
    let y := w[t - 2]!
    let s0 := rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)
    let s1 := rotr32 y 17 ^^^ rotr32 y 19 ^^^ (y >>> 10)
    w := w.push (w[t - 16]! + s0 + w[t - 7]! + s1)
  let mut a := h[0]!
  let mut b := h[1]!
  let mut c := h[2]!
  let mut d := h[3]!
  let mut e := h[4]!
  let mut f := h[5]!
  let mut g := h[6]!
  let mut k := h[7]!
  for t in [0:64] do
    let t1 := k + (rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25) + ((e &&& f) ^^^ (~~~e &&& g)) +
      sha256K[t]! + w[t]!
    let t2 := (rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22) + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
    k := g; g := f; f := e; e := d + t1; d := c; c := b; b := a; a := t1 + t2
  return #[h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d, h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + k]

/-- SHA-256. -/
def sha256 (msg : ByteArray) : ByteArray :=
  let m := mdPad msg 64 8
  let h := (List.range (m.size / 64)).foldl (fun h i => sha256Block h m (64 * i)) sha256H0
  ⟨(h.toList.flatMap bytesBE32).toArray⟩

/-! ## SHA-512 (FIPS 180-4 §6.4) -/

def sha512K : Array UInt64 := #[
  0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
  0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
  0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
  0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
  0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
  0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
  0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
  0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
  0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
  0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
  0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
  0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
  0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
  0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
  0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
  0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
  0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
  0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
  0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
  0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817]

def sha512H0 : Array UInt64 := #[
  0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
  0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]

/-- The SHA-512 compression of the 128-byte block at offset `o`. -/
def sha512Block (h : Array UInt64) (m : ByteArray) (o : Nat) : Array UInt64 := Id.run do
  let mut w : Array UInt64 := (List.range 16).toArray.map fun t => be64 m (o + 8 * t)
  for t in [16:80] do
    let x := w[t - 15]!
    let y := w[t - 2]!
    let s0 := rotr64 x 1 ^^^ rotr64 x 8 ^^^ (x >>> 7)
    let s1 := rotr64 y 19 ^^^ rotr64 y 61 ^^^ (y >>> 6)
    w := w.push (w[t - 16]! + s0 + w[t - 7]! + s1)
  let mut a := h[0]!
  let mut b := h[1]!
  let mut c := h[2]!
  let mut d := h[3]!
  let mut e := h[4]!
  let mut f := h[5]!
  let mut g := h[6]!
  let mut k := h[7]!
  for t in [0:80] do
    let t1 := k + (rotr64 e 14 ^^^ rotr64 e 18 ^^^ rotr64 e 41) + ((e &&& f) ^^^ (~~~e &&& g)) +
      sha512K[t]! + w[t]!
    let t2 := (rotr64 a 28 ^^^ rotr64 a 34 ^^^ rotr64 a 39) + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
    k := g; g := f; f := e; e := d + t1; d := c; c := b; b := a; a := t1 + t2
  return #[h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d, h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + k]

/-- SHA-512. -/
def sha512 (msg : ByteArray) : ByteArray :=
  let m := mdPad msg 128 16
  let h := (List.range (m.size / 128)).foldl (fun h i => sha512Block h m (128 * i)) sha512H0
  ⟨(h.toList.flatMap bytesBE64).toArray⟩

/-! ## Keccak-256 (Keccak-f[1600], original padding) -/

def keccakRC : Array UInt64 := #[
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
  0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- The rotation offsets `r[x + 5y]`. -/
def keccakRho : Array UInt64 := #[
  0, 1, 62, 28, 27,
  36, 44, 6, 55, 20,
  3, 10, 43, 25, 39,
  41, 45, 15, 21, 8,
  18, 2, 61, 56, 14]

/-- Keccak-f[1600] on the lanes `A[x + 5y]`. -/
def keccakF (a : Array UInt64) : Array UInt64 := Id.run do
  let mut a := a
  for rnd in [0:24] do
    -- θ
    let c : Array UInt64 := (List.range 5).toArray.map fun x =>
      a[x]! ^^^ a[x + 5]! ^^^ a[x + 10]! ^^^ a[x + 15]! ^^^ a[x + 20]!
    let d : Array UInt64 := (List.range 5).toArray.map fun x =>
      c[(x + 4) % 5]! ^^^ rotl64 c[(x + 1) % 5]! 1
    a := (List.range 25).toArray.map fun i => a[i]! ^^^ d[i % 5]!
    -- ρ and π: B[y, 2x + 3y] = rot(A[x, y], r[x, y])
    let mut b : Array UInt64 := Array.replicate 25 0
    for i in [0:25] do
      let x := i % 5
      let y := i / 5
      b := b.set! (y + 5 * ((2 * x + 3 * y) % 5)) (rotl64 a[i]! keccakRho[i]!)
    -- χ
    a := (List.range 25).toArray.map fun i =>
      let x := i % 5
      let y := i / 5
      b[i]! ^^^ (~~~b[(x + 1) % 5 + 5 * y]! &&& b[(x + 2) % 5 + 5 * y]!)
    -- ι
    a := a.set! 0 (a[0]! ^^^ keccakRC[rnd]!)
  return a

/-- Keccak-256: rate 136 bytes, padding `0x01 0x00… 0x80` (multi-rate padding with the
original Keccak domain byte), 32-byte output. -/
def keccak256 (msg : ByteArray) : ByteArray :=
  let rate := 136
  let z := rate - msg.size % rate
  let pad : List UInt8 :=
    if z = 1 then [0x81] else 0x01 :: List.replicate (z - 2) 0 ++ [0x80]
  let m := msg ++ ⟨pad.toArray⟩
  let st := (List.range (m.size / rate)).foldl (fun st i =>
    keccakF ((List.range 25).toArray.map fun j =>
      if j < rate / 8 then st[j]! ^^^ le64 m (rate * i + 8 * j) else st[j]!))
    (Array.replicate 25 0)
  ⟨((List.range 4).flatMap fun j => bytesLE64 st[j]!).toArray⟩

/-! ## BLAKE3 (default hash, 32-byte output) -/

def blake3ChunkStart : UInt32 := 1
def blake3ChunkEnd : UInt32 := 2
def blake3Parent : UInt32 := 4
def blake3Root : UInt32 := 8

def blake3Perm : Array Nat := #[2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]

/-- The quarter-round `G` on state words `a b c d` with message words `x y`. -/
def blake3G (v : Array UInt32) (a b c d : Nat) (x y : UInt32) : Array UInt32 := Id.run do
  let mut v := v
  v := v.set! a (v[a]! + v[b]! + x)
  v := v.set! d (rotr32 (v[d]! ^^^ v[a]!) 16)
  v := v.set! c (v[c]! + v[d]!)
  v := v.set! b (rotr32 (v[b]! ^^^ v[c]!) 12)
  v := v.set! a (v[a]! + v[b]! + y)
  v := v.set! d (rotr32 (v[d]! ^^^ v[a]!) 8)
  v := v.set! c (v[c]! + v[d]!)
  v := v.set! b (rotr32 (v[b]! ^^^ v[c]!) 7)
  return v

def blake3Round (v : Array UInt32) (m : Array UInt32) : Array UInt32 :=
  let v := blake3G v 0 4 8 12 m[0]! m[1]!
  let v := blake3G v 1 5 9 13 m[2]! m[3]!
  let v := blake3G v 2 6 10 14 m[4]! m[5]!
  let v := blake3G v 3 7 11 15 m[6]! m[7]!
  let v := blake3G v 0 5 10 15 m[8]! m[9]!
  let v := blake3G v 1 6 11 12 m[10]! m[11]!
  let v := blake3G v 2 7 8 13 m[12]! m[13]!
  blake3G v 3 4 9 14 m[14]! m[15]!

/-- The compression function: the first 8 words of its output (the chaining value). -/
def blake3Compress (cv : Array UInt32) (m : Array UInt32) (counter : Nat) (len : Nat)
    (flags : UInt32) : Array UInt32 := Id.run do
  let mut v : Array UInt32 := cv ++ sha256H0.extract 0 4 ++
    #[counter.toUInt32, (counter / 2 ^ 32).toUInt32, len.toUInt32, flags]
  let mut m := m
  for _ in [0:7] do
    v := blake3Round v m
    m := blake3Perm.map fun i => m[i]!
  return (List.range 8).toArray.map fun i => v[i]! ^^^ v[i + 8]!

/-- The 16 little-endian message words of the (zero-padded) block at offset `o`, of
which `len` bytes belong to the input. -/
def blake3Words (a : ByteArray) (o len : Nat) : Array UInt32 :=
  let blk : ByteArray := ⟨(List.range 64).toArray.map fun k => if k < len then byteAt a (o + k) else 0⟩
  (List.range 16).toArray.map fun i => le32 blk (4 * i)

/-- The chaining value of chunk `t` (bytes `[1024 t, min(1024 (t + 1), |a|))`), with the
`ROOT` flag on its last block when `root`. -/
def blake3Chunk (a : ByteArray) (t : Nat) (root : Bool) : Array UInt32 :=
  let start := 1024 * t
  let n := min 1024 (a.size - start)
  let blocks := max 1 ((n + 63) / 64)
  (List.range blocks).foldl (fun cv i =>
    let len := min 64 (n - 64 * i)
    let last := i + 1 = blocks
    let flags := (if i = 0 then blake3ChunkStart else 0) ||| (if last then blake3ChunkEnd else 0) |||
      (if root && last then blake3Root else 0)
    blake3Compress cv (blake3Words a (start + 64 * i) len) t len flags) sha256H0

/-- The largest power of two `< n` (for `n ≥ 2`): the chunk count of a left subtree. -/
def leftLen (n : Nat) : Nat := 2 ^ (Nat.log2 (n - 1))

/-- The chaining value of the subtree over chunks `[t, t + n)` (`n ≥ 1`). The left
subtree has the largest power-of-two number of chunks below `n`; `fuel` bounds the
depth. -/
def blake3Tree (a : ByteArray) : Nat → Nat → Nat → Bool → Array UInt32
  | 0, t, _, root => blake3Chunk a t root
  | fuel + 1, t, n, root =>
    if n ≤ 1 then blake3Chunk a t root
    else
      let l := leftLen n
      let left := blake3Tree a fuel t l false
      let right := blake3Tree a fuel (t + l) (n - l) false
      blake3Compress sha256H0 (left ++ right) 0 64 (blake3Parent ||| if root then blake3Root else 0)

/-- BLAKE3 with the default key (the IV) and a 32-byte output. -/
def blake3 (msg : ByteArray) : ByteArray :=
  let chunks := max 1 ((msg.size + 1023) / 1024)
  let h := blake3Tree msg (chunks + 1) 0 chunks true
  ⟨(h.toList.flatMap bytesLE32).toArray⟩

end Crypto

/-! ## The syscall (sys/lib.rs:2717-2788) -/

/-- `sha256_base_cost` (rt/execution_budget.rs:213), charged by all four hashes. -/
def sha256BaseCost : Nat := 85
/-- `sha256_byte_cost` (rt/execution_budget.rs:214). -/
def sha256ByteCost : Nat := 1
/-- `sha256_max_slices` (rt/execution_budget.rs:79). -/
def sha256MaxSlices : Nat := 20000

/-- The bytes of the `VmSlice<u8>`s `fields`, charging each as the hash syscall does:
translate the slice (a load, never translated when empty), charge
`max(mem_op_base_cost, sha256_byte_cost * (len / 2))` (saturating), then absorb it. -/
def hashFields : List (BitVec 64 × BitVec 64) → SysM (List Bytes)
  | [] => pure []
  | (p, l) :: rest => do
    let _ ← translateSlice false p l.toNat 1 1
    consume (max memOpBaseCost (satMul sha256ByteCost (l.toNat / 2)))
    let d ← readMem p l.toNat
    let ds ← hashFields rest
    pure (d :: ds)

/-- `SyscallHash<H>(vals_addr, vals_len, result_addr)` (sys/lib.rs:2717-2788):

1. `vals_len > sha256_max_slices`: log
   `<NAME> Hashing <n> sequences in one syscall is over the limit 20000` and fail
   (`TooManySlices`), charging nothing;
2. charge `sha256_base_cost`;
3. `translate_mut!` the `outLen`-byte result (store, align 1) as an early check;
4. if `vals_len > 0`: translate the `VmSlice<u8>` array (16 bytes each, align 8) and,
   for each slice in order, translate it, charge it and absorb it (`hashFields`);
5. `translate_mut!` the result again, write the digest, return 0. -/
def hashSyscall (name : String) (outLen : Nat) (f : ByteArray → ByteArray) : SyscallImpl where
  exec := do
    let vals ← arg 1
    let n := (← arg 2).toNat
    let res ← arg 3
    if sha256MaxSlices < n then
      logMsg (strBytes s!"{name} Hashing {n} sequences in one syscall is over the limit {sha256MaxSlices}")
      sysFail
    consume sha256BaseCost
    translateMut [MutRef.slc res outLen 1 1]
    let data ← if n = 0 then pure [] else do
      let _ ← translateSlice false vals n 16 8
      let fields ← Log.readSlices vals n
      hashFields fields
    translateMut [MutRef.slc res outLen 1 1]
    writeMem res (Crypto.ofByteArray (f (Crypto.toByteArray data.flatten)))
    ret 0
  writes := fun s => [((s.reg 3).toNat, outLen)]

namespace Hash

/-- `sol_sha256` (`Sha256Hasher`, sys/lib.rs:193-218). -/
def sha256 : SyscallImpl := hashSyscall "Sha256" 32 Crypto.sha256

/-- `sol_keccak256` (`Keccak256Hasher`, sys/lib.rs:247-272). -/
def keccak256 : SyscallImpl := hashSyscall "Keccak256" 32 Crypto.keccak256

/-- `sol_blake3` (`Blake3Hasher`, sys/lib.rs:220-245). -/
def blake3 : SyscallImpl := hashSyscall "Blake3" 32 Crypto.blake3

/-- `sol_sha512` (`Sha512Hasher`, sys/lib.rs:274-299; output `Hash512`, 64 bytes). -/
def sha512 : SyscallImpl := hashSyscall "Sha512" 64 Crypto.sha512

end Hash

end Sbpf
