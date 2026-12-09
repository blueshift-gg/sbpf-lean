# sBPF v3 execution semantics: reference for the Lean model

> Origin: written for [solana-compiler-builtins](https://github.com/blueshift-gg/solana-compiler-builtins) and moved here with the model. "Our tests", "our builtins" and "our `.so`" (§6, §7.2) refer to that repository and its `program-test` harness.

Date: 2026-12-03. Scope: the VM our tests actually run, which is `solana-sbpf` 0.23.0
under `solana-program-runtime` 4.3.0 / `solana-syscalls` 4.3.0 /
`solana-bpf-loader-program` 4.3.0, driven by `mollusk-svm` 0.16.0 (all versions
pinned in `program-test/Cargo.lock`). The program is linked by `sbpf-linker` 0.2.8
with `e_flags = 0x3`.

## Conventions

The crate roots are under `~/.cargo/registry/src/index.crates.io-1949cf8c6b5b557f/`.
Citations use these abbreviations:

| Abbrev. | Crate root |
|---|---|
| `sbpf/` | `solana-sbpf-0.23.0/src/` |
| `rt/` | `solana-program-runtime-4.3.0/src/` |
| `sys/` | `solana-syscalls-4.3.0/src/` |
| `bpfl/` | `solana-bpf-loader-program-4.3.0/src/` |
| `fs/` | `solana-svm-feature-set-4.3.0/src/` |
| `mol/` | `mollusk-svm-0.16.0/src/` |
| `txc/` | `solana-transaction-context-4.3.0/src/` |
| `ep/` | `solana-program-entrypoint-3.1.1/src/` |
| `cpi/` | `solana-cpi-3.1.0/src/` |

Notation: `pc` is an instruction index (slot index; each slot is 8 bytes).
`reg[11]` is the interpreter's pc. `sext32→64` means sign-extend a 32-bit value to 64
bits, and `zext` means zero-extend. All arithmetic wraps unless stated otherwise. When
the interpreter and the JIT differ, the **interpreter** is normative for us (see §8.1).

Anything not confirmed from source is marked **UNCONFIRMED**.

---

## 1. Version gating

### 1.1 `e_flags = 3` maps to `SBPFVersion::V3`

`get_sbpf_version` reads the little-endian `u32` `e_flags` field of the ELF header and
maps `0→V0, 1→V1, 2→V2, 3→V3, 4→V4`, with anything else mapping to `Reserved`
(sbpf/elf.rs:1279-1295). The enum is ordered: `V0 < V1 < V2 < V3 < V4 < Reserved`
(sbpf/program.rs:12-26, which derives `PartialOrd`). The doc comments tag V3 with
"SIMD-0178, SIMD-0189, SIMD-0377" (sbpf/program.rs:20).

The runtime allows `V0..=V3`. `max_sbpf_version = V3`, and `min` is V0 because
`reenable_sbpf_v0_execution` is on (sys/lib.rs:334-340, 355; fs/lib.rs:69,78). V3 is the
newest version this runtime will execute. `Executable::load` rejects versions outside
the range with `UnsupportedSBPFVersion` (sbpf/elf.rs:471-476).

### 1.2 Feature predicates and their value for V3

**Surprise:** in 0.23.0 the SIMD-0166/0173/0174 features are gated to `== V2` **only**,
not `>= V2`. V3 therefore does **not** have them: it keeps `lddw`, `neg`, `le`, the
classic `mul/div/mod`, the classic memory classes, and legacy 32-bit sign extension.
Only SIMD-0178, SIMD-0189 and SIMD-0377 use `>= V3`.

| Predicate (sbpf/program.rs) | Definition | V3 | Effect in V3 |
|---|---|---|---|
| `manual_stack_frame_bump` (32-34) | `V1 \|\| V2` | **false** | `add64 r10, imm` is illegal. Each call adds a fixed `stack_frame_size` to r10. |
| `stack_frame_gaps` (36-38) | `V0` | **false** | No gaps in the stack region, so frames are contiguous. |
| `enable_pqr` (41-43) | `V2` | **false** | The PQR class is absent. Classic `mul/div/mod` 32/64 are valid. Class `0x06` is JMP32 instead. |
| `explicit_sign_extension_of_results` (45-47) | `V2` | **false** | `add32/sub32/mul32` **sign-extend** the 32-bit result. `mov32 reg` zero-extends. |
| `swap_sub_reg_imm_operands` (49-51) | `V2` | **false** | `sub imm` computes `dst - imm`, as normal. |
| `disable_neg` (53-55) | `V2` | **false** | `neg32` (0x84) and `neg64` (0x87) are valid. |
| `callx_uses_src_reg` (58-60) | `V2` | **false** | |
| `disable_lddw` (62-64) | `V2` | **false** | **`lddw` (0x18) is valid**, and `hor64` (0xf7) is invalid. |
| `disable_le` (66-68) | `V2` | **false** | `le` (0xd4) is valid. |
| `move_memory_instruction_classes` (70-72) | `V2` | **false** | Classic `ldx/st/stx` opcodes (0x61.., 0x62.., 0x63..). |
| `static_syscalls` (75-77) | `>= V3` | **true** | `call` uses `src` to choose between a syscall (`src=0`, imm = hash) and a PC-relative internal call (`src=1`). |
| `enable_stricter_elf_headers` (79-81) | `>= V3` | **true** | Strict program-header ELF parser (§7). |
| `enable_lower_rodata_vaddr` (83-85) | `>= V3` | **true** | Rodata is at vaddr 0 (`MM_RODATA_START`). |
| `enable_jmp32` (87-89) | `>= V3` | **true** | The JMP32 class (opcode low bits `0x06`) is valid. |
| `callx_uses_dst_reg` (91-93) | `>= V3` | **true** | `callx` takes its target from `reg[dst]`. |

Related gates that live outside `program.rs`:

- **Memory mapping type.** It is `Aligned` iff `version >= V4 || config.aligned_memory_mapping`
  (sbpf/memory_region.rs:764-772). The runtime sets
  `aligned_memory_mapping = !virtual_address_space_adjustments` (sys/lib.rs:357), and
  Mollusk's `SVMFeatureSet::all_enabled()` sets that feature to `true`
  (fs/lib.rs:61; mol/lib.rs:578). So V3 under Mollusk uses the
  **`UnalignedMemoryMapping`**.
- **`enable_stack_frame_gaps`** is `!virtual_address_space_adjustments` = false
  (sys/lib.rs:347). It is also irrelevant, because `stack_frame_gaps()` is false for V3.
- **CALL_IMM target.** `calculate_call_imm_target_pc` gives `pc + imm + 1` for static
  syscalls (sbpf/program.rs:97-103). The interpreter computes the same thing inline
  (sbpf/interpreter.rs:566).

### 1.3 Runtime `Config` used by Mollusk

`create_program_runtime_environment` builds the config at sys/lib.rs:343-359.
Mollusk calls it with `reject_broken_elfs=false` and `debugging_features =
enable_register_tracing` (false by default) (mol/program.rs:98-103; mol/lib.rs:860-865).

| Field | Value | Source |
|---|---|---|
| `max_call_depth` | 64 | rt/execution_budget.rs:24, 80 |
| `stack_frame_size` | 4096 | sbpf/vm.rs:52, 94-97 (the `conf-stack-frame-size` feature is off). rt/execution_budget.rs:81 |
| `enable_address_translation` | true | sys/lib.rs:346 |
| `enable_stack_frame_gaps` | false | sys/lib.rs:347 |
| `instruction_meter_checkpoint_distance` | 10000 (JIT only) | sys/lib.rs:348 |
| `enable_instruction_meter` | true | sys/lib.rs:349 |
| `enabled_sbpf_versions` | V0..=V3 | sys/lib.rs:355 |
| `optimize_rodata` | false | sys/lib.rs:356 |
| `aligned_memory_mapping` | false | sys/lib.rs:357 |
| heap size | 32768 | rt/execution_budget.rs:82; ep/lib.rs:39 |
| CU limit | 1,400,000 | rt/execution_budget.rs:26, 76; mol/lib.rs:567 |

---

## 2. Instruction encoding

### 2.1 Slot format

Every slot is 8 bytes (`INSN_SIZE = 8`, sbpf/ebpf.rs:28). It decodes as follows
(sbpf/ebpf.rs:675-684):

```
byte 0      opc  : u8
byte 1      dst  = byte1 & 0x0f        src = (byte1 & 0xf0) >> 4
bytes 2..3  off  : i16 little-endian
bytes 4..7  imm  : i32 little-endian, then sign-extended to i64
```

`Insn.imm` is an `i64` holding `sext32→64(imm32)`. The later uses differ: some do
`imm as u32`, some `imm as i32`, some `imm as u64` (which is the sign-extended 64-bit
value). §3 says which is which for each opcode.

### 2.2 The wide instruction: `lddw` (0x18), which is valid in V3

`lddw` occupies two slots. On execution,
`imm64 = (imm_lo as u32 as u64) | ((imm_hi as i32 as u64) << 32)`, where `imm_hi` is
bytes 4..7 of slot `pc+1` (sbpf/ebpf.rs:687-690). Effectively the result is
`(imm_hi_u32 << 32) | imm_lo_u32`. The second slot's other fields are ignored at run
time.

The verifier requires that `lddw` is not the last slot and that the second slot has
`opc == 0` (sbpf/verifier.rs:130-140, 232-235). It skips the second slot during
verification. No jump may target a slot whose `opc == 0` (sbpf/verifier.rs:156-162).

There is no v3 replacement for `lddw`. `hor64` (0xf7) exists only for V2
(sbpf/verifier.rs:325; sbpf/interpreter.rs:411-413). Our binary contains 286 `lddw`.

### 2.3 Opcode classes

The low 3 bits of `opc` give the class (sbpf/ebpf.rs:58-74): `0 LD`, `1 LDX`, `2 ST`,
`3 STX`, `4 ALU32`, `5 JMP64`, `6 JMP32 (=PQR in V2)`, `7 ALU64`.

- Memory: `opc = mode(0x60 MEM) | size(W=0x00, H=0x08, B=0x10, DW=0x18) | class`
  (sbpf/ebpf.rs:85-109).
- ALU/JMP: `opc = op(high nibble) | src-bit (K=0x00 imm, X=0x08 reg) | class`
  (sbpf/ebpf.rs:121-206).

### 2.4 Complete set of opcodes accepted by the verifier for V3

This is derived from the `RequisiteVerifier` match with the V3 predicate values
(sbpf/verifier.rs:231-407). Any other opcode is rejected at load with `UnknownOpCode`
(sbpf/verifier.rs:405-407). The "Verifier extra" column lists additional static checks.

| opc | mnemonic | operands | Verifier extra |
|---|---|---|---|
| 0x18 | lddw | dst, imm64 (2 slots) | not last; slot 2 has opc 0 |
| 0x61 / 0x69 / 0x71 / 0x79 | ldxw / ldxh / ldxb / ldxdw | dst = [src+off] | |
| 0x62 / 0x6a / 0x72 / 0x7a | stw / sth / stb / stdw (imm) | [dst+off] = imm | dst may be r10 |
| 0x63 / 0x6b / 0x73 / 0x7b | stxw / stxh / stxb / stxdw | [dst+off] = src | dst may be r10 |
| 0x04 / 0x0c | add32 imm / reg | | |
| 0x14 / 0x1c | sub32 imm / reg | | |
| 0x24 / 0x2c | mul32 imm / reg | | |
| 0x34 / 0x3c | div32 imm / reg | | imm ≠ 0 |
| 0x44 / 0x4c | or32 | | |
| 0x54 / 0x5c | and32 | | |
| 0x64 / 0x6c | lsh32 | | imm in [0,32) |
| 0x74 / 0x7c | rsh32 | | imm in [0,32) |
| 0x84 | neg32 | | |
| 0x94 / 0x9c | mod32 imm / reg | | imm ≠ 0 |
| 0xa4 / 0xac | xor32 | | |
| 0xb4 / 0xbc | mov32 | | |
| 0xc4 / 0xcc | arsh32 | | imm in [0,32) |
| 0xd4 | le | imm ∈ {16, 32, 64} | |
| 0xdc | be | imm ∈ {16, 32, 64} | |
| 0x07 / 0x0f | add64 | | (`add64 r10` is rejected because dst=10) |
| 0x17 / 0x1f | sub64 | | |
| 0x27 / 0x2f | mul64 | | |
| 0x37 / 0x3f | div64 | | imm ≠ 0 |
| 0x47 / 0x4f | or64 | | |
| 0x57 / 0x5f | and64 | | |
| 0x67 / 0x6f | lsh64 | | imm in [0,64) |
| 0x77 / 0x7f | rsh64 | | imm in [0,64) |
| 0x87 | neg64 | | |
| 0x97 / 0x9f | mod64 | | imm ≠ 0 |
| 0xa7 / 0xaf | xor64 | | |
| 0xb7 / 0xbf | mov64 | | |
| 0xc7 / 0xcf | arsh64 | | imm in [0,64) |
| 0x16/0x1e, 0x26/0x2e, 0x36/0x3e, 0x46/0x4e, 0x56/0x5e, 0x66/0x6e, 0x76/0x7e, 0xa6/0xae, 0xb6/0xbe, 0xc6/0xce, 0xd6/0xde | jeq32, jgt32, jge32, jset32, jne32, jsgt32, jsge32, jlt32, jle32, jslt32, jsle32 (imm/reg) | | jump target check |
| 0x05 | ja | | jump target check |
| 0x15/0x1d, 0x25/0x2d, 0x35/0x3d, 0x45/0x4d, 0x55/0x5d, 0x65/0x6d, 0x75/0x7d, 0xa5/0xad, 0xb5/0xbd, 0xc5/0xcd, 0xd5/0xdd | jeq, jgt, jge, jset, jne, jsgt, jsge, jlt, jle, jslt, jsle (64-bit, imm/reg) | | jump target check |
| 0x85 | call (syscall or internal) | | none |
| 0x8d | callx | target in `dst` | `dst` in 0..=9 |
| 0x95 | exit | | |

Not valid in V3: the PQR opcodes, `hor64` (0xf7), the V2 memory opcodes, JMP32 `ja`
(0x06), and `0x0d`.

Register checks run on **every** instruction, jumps and calls included
(sbpf/verifier.rs:166-184, 410):

- `src > 10` is rejected with `InvalidSourceRegister`.
- `dst ∈ 0..=9` is allowed.
- `dst == 10` is allowed **only for store opcodes** (`st*`/`stx*`). Anything else gets
  `CannotWriteR10`. This includes `jeq r10, ...` and `add64 r10, imm`, because the
  manual-bump exception needs `manual_stack_frame_bump()`.
- `dst > 10` is rejected with `InvalidDestinationRegister`.

The verifier also requires that the program length is a non-zero multiple of 8
(sbpf/verifier.rs:94-102).

---

## 3. Semantics of each V3 opcode (interpreter)

Source for this whole section: `Interpreter::step`, sbpf/interpreter.rs:185-610. A
"fault E" ends the program with `ProgramResult::Err(E)` (`throw_error!`,
sbpf/interpreter.rs:48-64). Unless stated otherwise, `next_pc = pc + 1`
(sbpf/interpreter.rs:195).

### 3.1 Step prologue: metering and fetch (sbpf/interpreter.rs:188-196)

1. If `due_insn_count >= previous_instruction_meter`, fault `ExceededMaxInstructions`.
2. `due_insn_count += 1`.
3. If `pc*8 >= text_len`, fault `ExecutionOverrun`. This is how running off the end
   of the text faults.
4. Decode the slot at `pc`.

### 3.2 ALU32 (class 4); `dst` is replaced by a 64-bit value

Here `d32 = reg[dst] as u32 / as i32`, `s32 = reg[src] as u32 / as i32`, and
`i32 = imm as i32`.

| op | Result written to `reg[dst]` | Extension | Line |
|---|---|---|---|
| add32 | `d32.wrapping_add(i32 or s32)` | **sext32→64** | 267-268, 168-178 |
| sub32 | `d32.wrapping_sub(i32 or s32)` | **sext32→64** | 269-274 |
| mul32 | `d32.wrapping_mul(i32 or s32)` (signed i32 multiply; the low 32 bits equal the unsigned product) | **sext32→64** | 275-276 |
| div32 imm | `(d as u32) / (imm as u32)` (imm≠0 checked statically) | zext | 281 |
| div32 reg | `s as u32 == 0` faults `DivideByZero`, else `(d as u32)/(s as u32)` | zext | 282-285 |
| mod32 imm/reg | `(d as u32) % (imm or s as u32)`. The reg form faults `DivideByZero` if `s as u32 == 0` | zext | 303-307 |
| or32 / and32 / xor32 | bitwise on the u32 views | zext | 290-293, 312-313 |
| lsh32 | `(d as u32).wrapping_shl(n)`, so the shift is `n & 31` (n = `imm as u32` or `reg[src] as u32`) | zext | 294-295 |
| rsh32 | `(d as u32).wrapping_shr(n & 31)` | zext | 296-297 |
| arsh32 | `(d as i32).wrapping_shr(n & 31) as u32` | zext | 320-321 |
| neg32 | `(d as i32).wrapping_neg() as u64 & 0xffff_ffff` | zext | 298 |
| mov32 imm | `imm as u32` | zext | 314 |
| mov32 reg | `reg[src] as u32` (in V3; V2 would sign-extend) | zext | 315-319 |
| le | imm=16 → `d & 0xffff`; 32 → `d & 0xffff_ffff`; 64 → `d` (the host is little-endian) | zext | 322-331 |
| be | imm=16 → `bswap16(d as u16)`; 32 → `bswap32(d as u32)`; 64 → `bswap64(d)` | zext | 332-341 |

`sign_extension(v: i32)` returns `v as i64 as u64` unless
`explicit_sign_extension_of_results` holds, which is V2 only (sbpf/interpreter.rs:168-178).
So in V3 **only add32/sub32/mul32 sign-extend**. Every other 32-bit op zero-extends.
`le`/`be` with any other imm would fault `InvalidInstruction`, but the verifier
statically rejects such imm values (sbpf/verifier.rs:111-116, 285-286).

There is no signed division or remainder in V3. No ALU op can signal overflow.

### 3.3 ALU64 (class 7)

Here `imm64 = imm as u64`, which is **sext32→64(imm32)** (sbpf/interpreter.rs:344-410).

| op | Result |
|---|---|
| add64 | `d.wrapping_add(imm64 or s)` |
| sub64 | `d.wrapping_sub(imm64 or s)` |
| mul64 | `d.wrapping_mul(imm64 or s)` |
| div64 imm | `d / imm64`, unsigned. Note that `imm = -1` divides by `2^64-1` (362) |
| div64 reg | `s == 0` faults `DivideByZero`, else `d / s`, unsigned (367-370) |
| mod64 imm/reg | `d % imm64` / `d % s`. The reg form faults `DivideByZero` on 0 (392, 397-400) |
| or/and/xor64 | bitwise with `imm64` or `s` |
| lsh64 / rsh64 | `d.wrapping_shl/shr(n as u32)`, so the shift is `n & 63`. For reg, n = `reg[src] as u32` (379-382) |
| arsh64 | `(d as i64).wrapping_shr(n & 63) as u64` (409-410) |
| neg64 | `(d as i64).wrapping_neg() as u64` (387) |
| mov64 imm | `imm64` (sign-extended) (407) |
| mov64 reg | `s` (408) |

Shift amounts: the verifier rejects `imm < 0 || imm >= width` for the imm forms
(sbpf/verifier.rs:187-195). Register forms mask with Rust `wrapping_sh*`. That is
`amount mod 32` for 32-bit ops and `mod 64` for 64-bit ops, taken from the low bits of
`reg[src]`.

Division and remainder by zero: the imm forms are impossible (rejected at load). The
reg forms fault `EbpfError::DivideByZero` (sbpf/interpreter.rs:54-58). Signed overflow
(`DivideOverflow`) exists only for the V2 PQR ops, which V3 does not have.

### 3.4 Loads and stores (classes 1, 2, 3)

- **Address.** For loads, `vm_addr = (reg[src] as i64).wrapping_add(off as i64) as u64`.
  For stores, the base is `reg[dst]` (sbpf/interpreter.rs:213-264). `off` is the
  sign-extended i16.
- **Widths.** `w`=4, `h`=2, `b`=1 and `dw`=8 bytes. Loads **zero-extend** into the
  64-bit `dst` (`load::<u8/u16/u32/u64>` → `Into<u64>`, sbpf/memory_region.rs:882-901).
  V3 has no sign-extending loads.
- **Stored value.** `stx*` stores `reg[src]` truncated to the width. `st*` (imm) stores
  `insn.imm as T`, which for `stdw` is **sext32→64(imm)** (sbpf/interpreter.rs:44, 231-246).
- **Byte order.** Little-endian host memory, accessed with `read_unaligned`/`write_unaligned`
  (sbpf/memory_region.rs:899, 921).
- **Alignment.** **None required**: any address is fine as long as the range is mapped.
- **Bounds.** See §4.2. The `[vm_addr, vm_addr+len)` range must lie entirely within a
  single region. For stores the region must be writable.
- **Fault.** The fault is `AccessViolation(type, addr, len, region_name)`, or
  `StackAccessViolation(type, addr, len, frame)` when
  `(addr - MM_STACK_START) / 4096` (i64, truncating) lies in `[-1, 64]`
  (sbpf/memory_region.rs:999-1027). The variant only matters for messages. Every
  non-syscall fault is treated the same way for CUs (§5.4).

### 3.5 Jumps (classes 5 and 6)

- The target is `next_pc = pc + 1 + off` (i16 sign-extended), taken only when the
  condition holds (sbpf/interpreter.rs:490-536).
- **JMP64 imm** compares `reg[dst]` against `imm as u64`, which is sign-extended.
  Unsigned ops (`jgt/jge/jlt/jle`) compare as u64. Signed ops (`js*`) compare
  `reg[dst] as i64` against `imm` (i64). `jset` tests `reg[dst] & imm64 != 0`.
- **JMP64 reg** compares the full 64-bit registers.
- **JMP32** compares `reg[dst] as u32` against `imm as u32` / `reg[src] as u32` for the
  unsigned ops and `jset`, and the `as i32` views for the signed ops
  (sbpf/interpreter.rs:490-511).
- `ja` (0x05) is unconditional.
- **Target validation is static only.** The verifier requires `0 <= pc+1+off < n_slots`
  and `opc(target) != 0`, i.e. the target is not the second slot of an `lddw`
  (sbpf/verifier.rs:142-164). There is no run-time check.

### 3.6 `call imm` (0x85): syscall or internal call (sbpf/interpreter.rs:552-587)

The interpreter does the following, in order:

1. **Syscall.** If `src == 0`, look up `imm as u32` in the loader's function registry
   (keys are murmur3 hashes, §6.1). If found, run the syscall (§3.9) and set
   `reg[0] = result`.
2. **Internal call.** Compute `target = (pc + 1) as i64 + imm` (saturating). If
   `src == 1` and `is_pc_in_program(target)`, i.e. `(target+1)*8 <= text_len`
   (sbpf/ebpf.rs:626-628), then `push_frame` and set `next_pc = target`.
3. If neither step resolved the call, fault `UnsupportedInstruction`. This covers an
   unknown hash with `src=0`, an out-of-range target with `src=1`, and any `src ∉ {0,1}`.

Notes:

- The verifier does not check `call imm` at all (sbpf/verifier.rs:401). Bad calls fault
  only at run time.
- The internal-call target is not required to be a function entry. Landing on an
  `lddw` second slot executes opcode 0, which faults `UnsupportedInstruction`
  (sbpf/interpreter.rs:605).

### 3.7 `callx` (0x8d) (sbpf/interpreter.rs:538-550)

1. Read `target_addr = reg[dst]` (V3).
2. `push_frame`, which can fault `CallDepthExceeded`.
3. Compute `target_pc = (target_addr.wrapping_sub(text_vaddr)) / 8`, an unsigned
   truncating division. `text_vaddr = 0x1_0000_0000` (§7).
4. If `!is_pc_in_program(target_pc)`, fault `CallOutsideTextSegment`. Otherwise set
   `next_pc = target_pc`.

There is no alignment check, so the low 3 bits are discarded. The JIT instead masks
`& !7` and then bounds-checks, with the same result (sbpf/jit.rs:1609-1617). In the
JIT, landing on an `lddw` second slot faults `UnsupportedInstruction`
(sbpf/jit.rs:1626-1627, 458). The interpreter reaches the same fault on the next step.
Our binary loads `callx` targets as `lddw` constants of the form `0x1_000x_xxxx`
(for example `r3 = 0x1000268b8 ll` at pc 164).

### 3.8 Frames: `push_frame` and `exit` (sbpf/interpreter.rs:138-166, 588-604; sbpf/vm.rs:241-249)

`push_frame` saves, in `call_frames[call_depth]`:

- `r6..r9` (`FIRST_SCRATCH_REG=6`, `SCRATCH_REGS=4`, sbpf/ebpf.rs:30-34),
- `r10`,
- the return pc `pc + 1`.

It then does `call_depth += 1`. If `call_depth == max_call_depth (64)`, it faults
`CallDepthExceeded`. So at most **63** nested calls are live on top of the root frame.
In V3 (no manual bump, no gaps) it finally does `r10 += 4096`.

Registers `r0..r5` are **not** saved or restored. The callee sees all registers
unchanged except r10.

`exit`:

- **At `call_depth == 0`** it checks `due > previous` (this cannot fire after the
  prologue check) and finishes with `Ok(reg[0])`.
- **Otherwise** it does `call_depth -= 1`, restores r10 and r6..r9 from the frame, and
  sets `next_pc = saved return pc`.

### 3.9 Syscall dispatch (sbpf/interpreter.rs:612-618; sbpf/program.rs:360-379)

The interpreter copies `reg[0..6]` into `vm.registers` and calls the builtin with
arguments `reg[1..=5]`. Only `reg[0]` is written back, from `ProgramResult::Ok(v)`.
**r1–r9 and r10 are preserved across a syscall** (the interpreter keeps its own `reg`
array). If the builtin returns an error, execution stops with
`EbpfError::SyscallError(..)` (sbpf/program.rs:369-372; sbpf/interpreter.rs:557-560).
§5 describes the CU bookkeeping around this call.

### 3.10 `lddw`

`reg[dst] = imm64` (§2.2). Then `reg[11] += 1` and `next_pc += 1`, so the next pc is
`pc + 2` (sbpf/interpreter.rs:205-210). It costs **1** CU, not 2 (§5.1).

---

## 4. Memory map (V3, Mollusk configuration)

### 4.1 Regions

The constants are at sbpf/ebpf.rs:38-51: `MM_REGION_SIZE = 2^32`, `RODATA=0`,
`BYTECODE=2^32`, `STACK=2·2^32`, `HEAP=3·2^32`, `INPUT=4·2^32`.

The runtime builds the region list `[ro, stack, heap] ++ input_regions`
(rt/vm.rs:153-160, 84-104).

| Region | vm start | Length | Writable | Contents |
|---|---|---|---|---|
| rodata | `0x0` | p_filesz of the PF_R segment, or **0** if there is none | no | the PF_R segment bytes (sbpf/elf.rs:568-579, 1298-1308) |
| bytecode | `0x1_0000_0000` | **not mapped** | n/a | `.text` is never added as a data region in V3. Loads from code addresses fault. |
| stack | `0x2_0000_0000` | 4096 × 64 = 262144 | yes | zero-filled (rt/mem_pool.rs:57-60, 107, 125-130) |
| heap | `0x3_0000_0000` | 32768 | yes | zero-filled (rt/mem_pool.rs:110, 136-141; rt/vm.rs:113, 131-133) |
| input | `0x4_0000_0000` | serialized parameters | yes | §4.4 |

Our `.so` has **no PF_R segment**, so the rodata region is empty. Every address in
`[0, 0x2_0000_0000)` faults.

### 4.2 Address translation: `UnalignedMemoryMapping`

`find_region(addr)` picks the region with the greatest `vm_addr <= addr`, searched in
an Eytzinger-ordered array behind a 4-entry cache. The cache does not change results
(sbpf/memory_region.rs:540-573, 1031-1081).

`vm_to_host_buffer(addr, len)` succeeds iff `addr >= region.vm_addr` and
`addr - region.vm_addr + len <= region.len` (sbpf/memory_region.rs:374-389; the
non-gapped path applies because the gap shift is 63). Stores also need a mutable host
buffer (sbpf/memory_region.rs:856-879).

Consequences:

- An access that straddles a region's end faults even when the next region is adjacent.
- Accesses in the gap between regions fault.
- `addr + len` arithmetic happens in u64 with `checked_add`.

On a failed map, the access-violation handler runs. For Mollusk's handler it is a
no-op unless the region carries an account payload, so it does nothing for stack,
heap, input-header or 0-account inputs (txc/transaction.rs:518-536).

### 4.3 Stack frames

There are no gaps in V3 (rt/vm.rs:92-100: gap size 0 unless `stack_frame_gaps()`).

- r10 starts at `MM_STACK_START + 4096 = 0x2_0000_1000` (sbpf/vm.rs:382-387).
- Frame `k` (call depth `k`) has `r10 = 0x2_0000_0000 + 4096·(k+1)`. The frame's
  "own" 4 KiB is `[r10-4096, r10)`.
- The deepest legal frame is `k = 63`, with `r10 = 0x2_0004_0000` = top of the stack
  region.

Because the region is one contiguous 256 KiB buffer, **any** stack address in
`[0x2_0000_0000, 0x2_0004_0000)` is accessible from any frame. Reads below the own
frame (into the caller's frame) and above it (callee frames) succeed. Only the region
bounds are enforced.

### 4.4 Input region for a 0-account instruction

This is ABI v1, the `bpf_loader_upgradeable` path (Mollusk's default loader,
mol/lib.rs:510). The writer is `serialize_parameters_for_abiv1`
(rt/serialization.rs:490-610).

```
0x4_0000_0000  u64  num_accounts = 0
0x4_0000_0008  u64  instruction data length L
0x4_0000_0010  L bytes  instruction data
+L             32 bytes program id
               pad to an 8-byte multiple (SIMD-0449 account-pointer array, empty)
```

The SIMD-0449 padding comes from rt/serialization.rs:538-544, 593-601, enabled by
`direct_account_pointers_in_program_input = true` (fs/lib.rs:103).

On entry, `r1 = 0x4_0000_0000` and `r2 = 0x4_0000_0010`, the vaddr of the instruction
data returned by `write_all` (rt/vm.rs:312-313; rt/serialization.rs:132-145, 590). All
other registers are 0 except r10 (sbpf/vm.rs:381-387). The region is exactly
`48 + L + pad` bytes and writable (rt/serialization.rs:210-217).

---

## 5. Compute metering

### 5.1 Instruction cost

Each executed interpreter step costs **1 CU**, whatever the opcode. That includes
`lddw` (two slots, one step), jumps, `call`, `callx`, `exit`, and the `call` that
invokes a syscall (sbpf/interpreter.rs:188-191).

The JIT adds `+1` when profiling an `lddw` to compensate for its two slots, so it also
charges 1 (sbpf/jit.rs:455-456, 1010-1015). Syscalls add their own cost on top (§6),
charged inside the builtin.

There is no extra cost for the BPF-loader dispatch of a program invocation
(bpfl/lib.rs:122-145). The heap cost is
`calculate_heap_cost(32768, 8) = ((32768+32767)/32768 - 1)·8 = 0`
(rt/vm.rs:35-46, 113-120).

### 5.2 When the limit is checked

The VM keeps two counters. `previous_instruction_meter` (`P`) is the remaining CUs at
the last sync. `due_insn_count` (`D`) is the number of steps since then.

- At start, `P = remaining`, `D = 0` (sbpf/vm.rs:432-434).
- Before each step: if `D >= P`, fault `ExceededMaxInstructions`. Then `D += 1`
  (sbpf/interpreter.rs:188-191). An instruction executes iff at least 1 CU remains
  before it. With remaining `R` and no syscalls, exactly `R` steps run and step `R+1`
  faults.
- At a syscall (sbpf/interpreter.rs:613; sbpf/program.rs:364-376):
  1. `D := P - D`.
  2. The wrapper consumes `P - D_new = D_old` CUs from the real meter. This includes
     the `call` step itself, and it saturates (rt/invoke_context.rs:103-110).
  3. The syscall body runs and charges its own cost with `consume_checked`.
  4. `P := meter.remaining`, then `D := 0`.
- At the end: `consume(D)`, and `instruction_count = initial - remaining`
  (sbpf/vm.rs:476-483).

`consume_checked(a)` behaves as follows (rt/invoke_context.rs:201-209):

- If `remaining < a`, it sets the meter to `0` (saturating) and returns
  `ComputationalBudgetExceeded`. The syscall fails.
- Otherwise it subtracts `a`. Reaching exactly 0 is allowed, and the next instruction
  then faults.

### 5.3 What `sol_remaining_compute_units` returns

The body is `consume_checked(syscall_base_cost = 100)` followed by
`return get_remaining()` (sys/lib.rs:2522-2539; rt/execution_budget.rs:219).

Let `L` be the meter at VM entry (Mollusk: 1,400,000 for a single top-level
instruction). The returned value is:

```
L − (number of instructions executed so far, INCLUDING this `call`)
  − (sum of costs of all previous syscalls) − 100
```

So for two calls `a` (earlier) and `b`:

```
r_a − r_b = (#steps after a, up to and including b's call) + 100 + (syscall costs between a and b)
```

### 5.4 Failure paths

On any VM error **other than** `SyscallError`, the runtime consumes all remaining CUs
(`deplete_cu_meter_on_vm_failure = true`) (rt/vm.rs:364-384; fs/lib.rs:64).
`SyscallError`s (memory faults inside a syscall, overlap, budget exceeded inside a
syscall, return data too large) do **not** deplete. The consumed CU is then exactly
what the metering above charged.

The program result is `Ok(r0)`. `r0 != 0` maps to an `InstructionError`
(rt/vm.rs:359-363).

---

## 6. Syscalls used by our builtins

### 6.1 Hashes

The key is `murmur3_32(name, seed 0)` via `hash32::Murmur3Hasher`
(sbpf/ebpf.rs:697-701; sbpf/program.rs:312-321). Hashes are computed independently,
check `sol_log_ = 0x207559bd` against the known value, and are **confirmed by the call
immediates present in our `.so`**.

| Syscall | Hash (u32) | `imm` as i32 | Occurrences in our `.so` | Registered at |
|---|---|---|---|---|
| `sol_memcpy_` | `0x717cc4a3` | 1904002211 | 1 | sys/lib.rs:460 |
| `sol_memmove_` | `0x434371f8` | 1128493560 | 1 | sys/lib.rs:461 |
| `sol_memset_` | `0x3770fb22` | 930151202 | 1 | sys/lib.rs:462 |
| `sol_memcmp_` | `0x5fdcde31` | 1608310321 | 8 | sys/lib.rs:463 |
| `sol_remaining_compute_units` | `0xedef5aee` | −303080722 | 46 | sys/lib.rs:515-520 (feature on: fs/lib.rs:79) |
| `sol_set_return_data` | `0xa226d3eb` | −1574513685 | 18 | sys/lib.rs:475 |
| (ref) `abort` | `0xb6fc1a11` | | | |
| (ref) `sol_log_` | `0x207559bd` | | | |

The encoding is `85 00 00 00 <hash LE>`: opc `0x85`, `src=0`, `dst=0`, `off=0`.

### 6.2 Cost constants

The values come from rt/execution_budget.rs:205-235:

- `syscall_base_cost = 100`
- `mem_op_base_cost = 10`
- `cpi_bytes_per_unit = 250`

All divisions are floor divisions.

### 6.3 `sol_memcpy_(dst=r1, src=r2, n=r3)` (sys/mem_ops.rs:26-46, 136-158)

1. **Cost:** `max(10, n / 250)`, charged first (sys/mem_ops.rs:3-10).
2. **Overlap check in VM address space.** It is non-overlapping iff
   `|src - dst| >= n`, using the larger-minus-smaller form (sys/mem_ops.rs:13-24).
   Otherwise it **fails** with `SyscallError::CopyOverlapping`. For `n = 0`, it never
   fails.
3. It then does `memmove`, in this order:
   - if `n > 0`, touch `dst` for store via `map_with_access_violation_handler`;
   - translate `dst` as a store slice;
   - translate `src` as a load slice;
   - `ptr::copy`.

   When `n = 0`, no translation happens, so any addresses are accepted.
4. Returns `r0 = 0`.

### 6.4 `sol_memmove_(dst, src, n)` (sys/mem_ops.rs:48-62)

The cost is `max(10, n / 250)`. There is no overlap check. Otherwise it is the same
`memmove` as above, with correct overlapping semantics. Returns 0.

### 6.5 `sol_memset_(dst, c, n)` (sys/mem_ops.rs:111-134)

The cost is `max(10, n / 250)`. If `n > 0`, `dst[0..n]` must be a mapped, writable
range within a single region. It fills with `c as u8`, the low byte of r2. With
`n = 0` there are no checks. Returns 0.

### 6.6 `sol_memcmp_(s1, s2, n, result_ptr=r4)` (sys/mem_ops.rs:64-109, 161-221)

1. **Cost:** `max(10, n / 250)`.
2. Translate `s1[0..n]` and `s2[0..n]` as loads. With `n = 0` there is no translation.
3. **Result.** Let `i` be the first index with `s1[i] != s2[i]`. The result is
   `(s1[i] as i32) - (s2[i] as i32)` ∈ [−255, 255], or `0` if the ranges are equal.
   The u128 fast path picks the lowest differing byte, which is identical
   (sys/mem_ops.rs:178-203).
4. **Output.** The result is written as a little-endian **i32 (4 bytes)** at
   `result_ptr`. The pointer must be mapped and writable, and **4-byte aligned on the
   host** when `check_aligned`, which is true for all non-deprecated loaders
   (rt/invoke_context.rs:800-810; rt/memory.rs:29-43). Stack, heap and input host
   buffers are `AlignedMemory<16>` whose regions start at multiples of 2^32, so this is
   equivalent to `result_ptr % 4 == 0`. That equivalence is derived, not stated in
   source. A misaligned pointer fails with `MemoryTranslationError::UnalignedPointer`.
   The output is written even when `n = 0`.
5. Returns `r0 = 0`. The comparison result is **not** returned in r0.

### 6.7 `sol_remaining_compute_units()` (sys/lib.rs:2522-2539)

The cost is 100. It returns the remaining CUs after that charge, as described in §5.3.

### 6.8 `sol_set_return_data(addr, len)` (sys/lib.rs:1912-1959)

1. **Cost:** `100 + len / 250`, charged **before** the size check.
2. If `len > 1024` (`MAX_RETURN_DATA`, cpi/lib.rs:330), it fails with
   `ReturnDataTooLarge`.
3. If `len == 0`, the return data becomes empty and there are no memory checks.
   Otherwise it translates `addr[0..len]` as a load and copies it.
4. It replaces the transaction's return data with `(program_id, data)`, then returns 0.

### 6.9 Translation rules shared by all syscalls (rt/memory.rs:63-124)

- A `len == 0` slice is never translated.
- If the total size exceeds `isize::MAX`, translation fails with `InvalidLength`.
- Otherwise the mapping goes through `MemoryMapping::map`, with the same
  single-region bounds and writability rules as §4.2.
- Alignment is checked for `T`'s alignment, which is 1 for `u8` and 4 for the memcmp
  `i32`.

Errors are `SyscallError`s, so they do not deplete CUs (§5.4).

---

## 7. ELF layout of a v3 program, and our `.so`

### 7.1 Loader rules (strict parser, sbpf/elf.rs:488-678)

**File header** (checked at sbpf/elf.rs:505-528):

- ELF magic, `ELFCLASS64`, `ELFDATA2LSB`, `EV_CURRENT`, `OSABI_NONE`, ABI version 0,
  padding all zero.
- `e_machine == EM_BPF (247)` (sbpf/elf_parser/consts.rs:18).
- `e_version == 1`, `e_phoff == 64`, `e_ehsize == 64`, `e_phentsize == 56`,
  `e_phnum >= 1`.
- **Section headers are ignored.** `e_shoff`, `e_shnum` and `e_shstrndx` are not
  checked, and sections are parsed only with debugging features on.

**Program headers:**

- If `phdr[0].p_flags == PF_R (4)`, it is the rodata segment at vaddr 0 and `phdr[1]`
  must be the `PF_X (1)` bytecode segment at `0x1_0000_0000`. Otherwise the rodata
  segment is absent and `phdr[0]` is the bytecode segment (sbpf/elf.rs:530-545).
- Each checked header must satisfy (sbpf/elf.rs:546-566):
  - `PT_LOAD`
  - exact `p_flags`
  - `p_offset` equal to the end of the previous one, starting at the end of the phdr
    table
  - `p_offset % 8 == 0`
  - `p_vaddr == p_paddr ==` the expected address
  - `p_filesz == p_memsz`
  - `p_filesz % 8 == 0`
  - `p_memsz < 2^32`
  - in bounds of the file

**Text and entry point:**

- `text = file[p_offset .. p_offset + p_filesz]` of the bytecode segment, and
  `text_vaddr = p_vaddr` (sbpf/elf.rs:580-581).
- `e_entry` must lie within the bytecode segment's vaddr range and be 8-aligned.
  `entry_pc = (e_entry - p_vaddr) / 8` (sbpf/elf.rs:583-596).
- There are no relocations and no symbol-based function registry, unless debugging
  features are on (sbpf/elf.rs:598-664).

After loading, `RequisiteVerifier` runs on the text (rt/program_cache_entry.rs:207, 216).
On x86_64 it is then JIT-compiled (rt/program_cache_entry.rs:222-232).

### 7.2 Our build

The file is
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`, 172280 bytes.

`llvm-readelf -h -l` gives:

```
Class: ELF64   Data: little endian   OS/ABI: System V   ABI Version: 0
Type: DYN      Machine: EM_BPF       Entry point address: 0x100025118
Start of program headers: 64   Start of section headers: 0
Flags: 0x3     Size of program headers: 56   Number of program headers: 1
Number of section headers: 0

Program Headers:
  Type  Offset   VirtAddr           PhysAddr           FileSiz  MemSiz   Flg Align
  LOAD  0x000078 0x0000000100000000 0x0000000100000000 0x02a080 0x02a080   E 0x0
```

From this:

- There is **one PF_X segment and no rodata**.
- The text is file bytes `[0x78, 0x78+0x2a080)` = `[120, 172280)`: 172160 bytes,
  21520 slots.
- `text_vaddr = 0x1_0000_0000`.
- `entry_pc = 0x25118 / 8 = 18979`.

Every strict-parser condition holds, for example `p_offset = 64 + 56 = 120 = 0x78` and
`120 % 8 == 0`.

To extract the text, use `llvm-objcopy -O binary`. Note that it **produces 0 bytes**
here, because there are no sections. Use the program header instead:

```
dd if=libprogram_test.so of=text.bin bs=1 skip=120 count=172160
```

General recipe: parse `e_phoff`/`e_phnum` and choose the PF_X header as above. Then
take `bytes[p_offset : p_offset+p_filesz]`, with `vaddr = p_vaddr` and
`entry_pc = (e_entry - p_vaddr) / 8`.

`llvm-objdump -d` disassembles the `PT_LOAD#0` pseudo-section. Its left column is
`vaddr / 8`, so `pc = column − 536870912` (`0x20000000`).

Entry point (pc 18979):

```
536889891:  b7 06 00 00 01 00 00 00   r6 = 0x1
536889892:  79 13 08 00 00 00 00 00   r3 = *(u64 *)(r1 + 0x8)
536889893:  b7 02 00 00 10 00 00 00   r2 = 0x10
536889894:  2d 32 b5 00 00 00 00 00   if r2 > r3 goto +0xb5
536889895:  79 12 10 00 00 00 00 00   r2 = *(u64 *)(r1 + 0x10)
536889896:  07 03 00 00 f0 ff ff ff   r3 += -0x10
536889897:  7b 3a f8 ff 00 00 00 00   *(u64 *)(r10 - 0x8) = r3
...
536889902:  18 03 00 00 0c 56 34 29 00 00 00 00 41 30 2b d7   r3 = -0x28d4cfbed6cba9f4 ll   (lddw)
536889904:  6d 32 12 00 00 00 00 00   if r2 s> r3 goto +0x12
...
536889920:  85 10 00 00 99 c0 ff ff   call -0x3f67   ; src=1 internal: target = 19008+1-16231 = pc 2778 (preceded by exit)
```

A syscall and a `callx`:

```
536870979:  bf a1 00 00 00 00 00 00   r1 = r10
536870980:  07 01 00 00 f8 ff ff ff   r1 += -0x8
536870981:  b7 02 00 00 08 00 00 00   r2 = 0x8
536870982:  85 00 00 00 eb d3 26 a2   call -0x5dd92c15   ; src=0, imm=0xa226d3eb = sol_set_return_data
536871089:  85 00 00 00 ee 5a ef ed   call -0x1210a512   ; sol_remaining_compute_units
536871095:  8d 09 00 00 00 00 00 00   callx r9           ; dst=9 (V3), src=0, imm=0
536892395:  85 00 00 00 a3 c4 7c 71   call 0x717cc4a3    ; sol_memcpy_
```

**Opcode census of our `.so`** (one count per decoded instruction; `lddw` counts once):

- `71` ldxb 5222, `67` lsh64i 3111, `4f` or64r 3083, `73` stxb 2517, `7b` stxdw 1247,
  `79` ldxdw 1116, `bf` mov64r 1113, `b7` mov64i 505, `07` add64i 350, `05` ja 300
- `18` lddw 286, `2d` 251, `dc` **be** 224, `5d` 223, `77` 217, `15` 207, `1f` 143,
  `95` 136, `0f` 135, `55` 128, `85` 104 (75 syscalls, 29 internal), `1d` 83, `57` 78
- `5f` 68, `65` 65, `2f` mul64r 65, `6d` 35, `25` 35, `6f` 27, `3d` 26, `7f` 19,
  `47` 19, `3f` div64r 18, `af` 15, `8d` callx 15, `a7` 12, `63` 12, `61` 12,
  `9f` mod64r 6, `c7` 4, `87` **neg64** 2

The current build contains **no ALU32-class (0x04/0x0c) instructions and no JMP32
instructions**. The model must still implement them. `be` uses imm 16/32/64.

The linker behaviour above (no rodata segment, function pointers as `lddw` constants)
is observed from this one build of `sbpf-linker` 0.2.8. It was not checked against
`sbpf-linker` source.

---

## 8. Other details the Lean model must get exactly right

### 8.1 Interpreter vs JIT, and which one Mollusk uses

- The JIT exists only on `x86_64` and non-Windows targets (sbpf/lib.rs:38-41).
  `ProgramCacheEntry::load` JIT-compiles only there (rt/program_cache_entry.rs:222-232).
- `execute` asks for `ExecutionMode::PreferJit` (rt/vm.rs:281), which falls back to
  the interpreter when no compiled program exists (sbpf/vm.rs:441-473).
- **On this machine (macOS arm64) Mollusk runs the interpreter.** On x86_64 Linux CI
  it would run the JIT.
- For successful runs the JIT is designed to agree bit-for-bit and CU-for-CU. For
  example `lddw` compensation (sbpf/jit.rs:455-456) and `callx` alignment masking
  (sbpf/jit.rs:1609-1617).
- On CU exhaustion the JIT checks the meter only at branch, call and checkpoint
  boundaries, every 10000 instructions (sbpf/jit.rs:439-442, 996-1008). It may
  therefore run a few extra straight-line instructions before faulting. The outcome
  (error, meter depleted) is the same. Exact equivalence on every error path is
  **UNCONFIRMED**.

### 8.2 Checklist for the model

1. **Static verification is part of the semantics.** Programs the verifier rejects
   (§2.4) never run. A model may assume verified code: no imm div/mod by 0, imm shifts
   in range, no `dst=r10` writes, jump targets valid.
2. **32-bit ALU results.** add/sub/mul sign-extend. Everything else (div, mod, or, and,
   xor, shifts, arsh, neg, mov, le, be) zero-extends.
3. **Immediates.** They are sign-extended to 64 bits for all 64-bit ALU ops, 64-bit
   jumps, `div64/mod64` imm (unsigned division by a sign-extended value), `mov64 imm`
   and `stdw imm`.
4. **Loads** always zero-extend. Unaligned access is legal. Region bounds are exact and
   single-region.
5. **The code region is not readable.** Rodata is empty for our build.
6. **The stack** is one contiguous zero-filled 256 KiB region. r10 is
   `0x2_0000_1000 + 4096·depth` and changes only on call and exit.
7. **Calls.** `call` with `src=1` is relative: `target = pc + 1 + imm`. `callx` uses
   `reg[dst]` as an absolute vaddr. Depth limit: the 64th nested push faults. Saved
   registers are r6–r9 and r10. Return pc is `call_pc + 1`.
8. **Syscalls** preserve r1–r10 in the interpreter. Only r0 is written.
9. **CU accounting.** 1 per step (`lddw` = 1). Syscall costs are charged after the
   step that issued them. `sol_remaining_compute_units` sees the `call` step's 1 CU
   and its own 100 already deducted. An instruction runs only if `remaining >= 1`
   before it.
10. **memcmp** writes an i32 in [−255, 255] to memory and returns 0 in r0. **memcpy**
    faults on any VM-address overlap when `n > 0`. All mem ops cost
    `max(10, floor(n/250))`.
11. **End of program.** `exit` at depth 0 returns r0. Falling off the end faults
    `ExecutionOverrun`.
12. **Initial state.** `r1 = 0x4_0000_0000`, `r2 = 0x4_0000_0010`,
    `r10 = 0x2_0000_1000`, everything else 0, `pc = entry_pc = 18979` for the current
    build. The meter starts at 1,400,000 in Mollusk.

### 8.3 Open items (UNCONFIRMED)

- Whether `enable_register_tracing = true` (Mollusk `register-tracing` feature) changes
  loading of a section-less ELF. `load_with_strict_parser` calls
  `parse_section_header_table(..).unwrap()` when `enable_symbol_and_section_labels` is
  set (sbpf/elf.rs:600-608). This was not tested. Default Mollusk has it off.
- The host-alignment ⇔ VM-alignment equivalence for the memcmp result pointer (§6.6)
  is derived from `AlignedMemory<HOST_ALIGN=16>` buffers. It is not stated explicitly
  in source.
- `sbpf-linker` 0.2.8's general layout policy (it might emit a PF_R rodata segment
  for other programs) is inferred from one build only.
