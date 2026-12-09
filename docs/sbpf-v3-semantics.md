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

### 1.4 Constants

Every VM and runtime constant the model uses, and those a proof about a program will
want, is defined once in `Sbpf/Constants.lean` (namespace `Sbpf`), as a plain literal
with its source. `sbpf-run` prints them for the request `{"constants": true}`
(`Sbpf.Constants.table`), and `conformance/src/constants.rs`, run first by `make
difftest` (and as a unit test by `make test`), compares each one with the value of each
of its Rust sources: the crates' public constants, the loader's `Config`,
`SVMTransactionExecutionBudget::new_with_defaults(true)` and
`SVMTransactionExecutionCost::default()`, the runtime's behaviour (`calculate_heap_cost`,
`serialize_parameters`), or, for `MAX_SIGNERS`, `MAX_CPI_ACCOUNT_INFOS` and
`ACCOUNT_INFO_BYTE_SIZE`, which rt/cpi.rs keeps private, their definition in the locked
crate's source. It fails on a mismatch, on a constant the table misses, on a constant
without a Rust source and on a Rust source without a constant. When the VM changes,
bump the crate versions and `make difftest` lists every constant that moved.

ep = `solana-program-entrypoint` 3.1.1, sysi = `solana-system-interface` 3.3.0, addr =
`solana-address` 2.7.0, bme = `solana-big-mod-exp` 4.0.0.

**Memory map, VM, budget**

| Lean | Value | Source |
|---|---|---|
| `mmRegionSize` | 2^32 | `ebpf::MM_REGION_SIZE` (sbpf/ebpf.rs:41) |
| `mmRodataStart`, `mmBytecodeStart`, `mmStackStart`, `mmHeapStart`, `mmInputStart` | 0, 0x1_0000_0000, 0x2_0000_0000, 0x3_0000_0000, 0x4_0000_0000 | `ebpf::MM_*_START` (sbpf/ebpf.rs:43-51); heap also `HEAP_START_ADDRESS` (ep/lib.rs:37) |
| `hostAlign` | 16 | `ebpf::HOST_ALIGN` (sbpf/ebpf.rs:36) |
| `stackFrameSize` | 4096 | `Config::stack_frame_size` (§1.3) |
| `maxCallDepth` | 64 | `Config::max_call_depth`, `MAX_CALL_DEPTH` (rt/execution_budget.rs:24) |
| `stackSize` | 262144 (`stackFrameSize * maxCallDepth`) | `Config::stack_size()` (sbpf/vm.rs:149) |
| `instructionMeterCheckpointDistance` | 10000 | `Config` (sys/lib.rs:348; JIT only) |
| `maxSbpfVersion` | 3 | end of `Config::enabled_sbpf_versions` (sys/lib.rs:340) |
| `maxComputeUnitLimit` | 1,400,000 | `MAX_COMPUTE_UNIT_LIMIT`, `compute_unit_limit` (rt/execution_budget.rs:26) |
| `defaultInstructionComputeUnitLimit` | 200,000 | `DEFAULT_INSTRUCTION_COMPUTE_UNIT_LIMIT` (rt/execution_budget.rs:31) |
| `maxInstructionStackDepth` | 9 | `max_instruction_stack_depth` with SIMD-0268 (rt/execution_budget.rs:10) |
| `maxCpiDepth` | 8 (`maxInstructionStackDepth - 1`) | nested CPIs |
| `maxInstructionTraceLength` | 64 | `MAX_INSTRUCTION_TRACE_LENGTH` (txc/lib.rs:26) |
| `sha256MaxSlices` | 20000 | `sha256_max_slices` (rt/execution_budget.rs:79) |
| `defaultHeapSize` | 32768 | `HEAP_LENGTH` (ep/lib.rs:39), `heap_size` |
| `minHeapFrameBytes`, `maxHeapFrameBytes` | 32768, 262144 | rt/execution_budget.rs:35-36 |
| `heapPageSize` | 32768 | `calculate_heap_cost` (rt/vm.rs:35-46) |
| `logMessagesBytesLimit` | 10000 | `LogCollector::default().bytes_limit` (svm-log-collector lib.rs:5) |

**Accounts, instructions, input, CPI**

| Lean | Value | Source |
|---|---|---|
| `maxAccountsPerInstruction` | 255 | txc/lib.rs:17 |
| `maxAccountsPerTransaction` | 256 | txc/lib.rs:14 |
| `maxInstructionDataLen` | 10240 | `MAX_INSTRUCTION_DATA_LEN` (txc/lib.rs:18), also CPI's limit |
| `maxAccountDataLen` | 10 MiB | `MAX_ACCOUNT_DATA_LEN` (txc/lib.rs:19): the largest account (handler, CPI) |
| `maxPermittedDataLength` | 10 MiB | `MAX_PERMITTED_DATA_LENGTH` (sysi lib.rs:22): the largest account (deserialization) |
| `maxPermittedDataIncrease` | 10240 | `MAX_PERMITTED_DATA_INCREASE` (solana-account-info, ep): the largest resize per account and instruction |
| `maxAccountDataGrowthPerInstruction` | 10240 | txc/lib.rs:24 |
| `maxAccountDataGrowth` | 20 MiB (`Int`) | `MAX_ACCOUNT_DATA_GROWTH_PER_TRANSACTION` (txc/lib.rs:23) |
| `maxPermittedAccountsDataAllocationsPerTransaction` | 20 MiB | sysi lib.rs:30 |
| `bpfAlignOfU128` | 8 | `BPF_ALIGN_OF_U128` (ep/lib.rs:380) |
| `nonDupMarker` | 0xff | `NON_DUP_MARKER` (ep/lib.rs:42) |
| `serAccountHeaderLen`, `serDupAccountLen` | 88, 8 | the serializer's layout (rt/serialization.rs:555-590), measured |
| `maxSigners`, `maxCpiAccountInfos`, `accountInfoByteSize` | 16, 255, 80 | rt/cpi.rs:62, 106, 68 (private) |
| `accountMetaSize` | 34 | `size_of::<AccountMeta>()` |
| `maxReturnData` | 1024 | `MAX_RETURN_DATA` (solana-cpi lib.rs:330) |
| `maxSeeds`, `maxSeedLen` | 16, 32 | addr lib.rs:58-60 |
| `blsMaxPairs`, `poseidonMaxInputs` | 8, 12 | bls12-381-syscall pairing.rs:13; sys/lib.rs:2466 (and `hashv`) |
| `bigModExpMaxBytes`, `bigModExpMinExponentLength`, `bigModExpModReductionComplexityFactor` | 512, 75, 15 | bme lib.rs:23-27 |

**Costs** (`SVMTransactionExecutionCost::default()`, rt/execution_budget.rs:205-262)

| Lean | Value | Field |
|---|---|---|
| `syscallBaseCost`, `memOpBaseCost`, `cpiBytesPerUnit`, `sysvarBaseCost` | 100, 10, 250, 100 | `syscall_base_cost`, `mem_op_base_cost`, `cpi_bytes_per_unit`, `sysvar_base_cost` |
| `log64Units`, `logPubkeyUnits` | 100, 100 | `log_64_units`, `log_pubkey_units` |
| `createProgramAddressUnits`, `invokeUnits` | 1500, 946 | `create_program_address_units`, `invoke_units` |
| `sha256BaseCost`, `sha256ByteCost` | 85, 1 | `sha256_base_cost`, `sha256_byte_cost` |
| `heapPageCost` | 8 | `heap_cost` (`DEFAULT_HEAP_COST`) |
| `getRemainingComputeUnitsCost` | 100 | `get_remaining_compute_units_cost` (unused: the syscall charges `syscall_base_cost`) |
| `secp256k1RecoverCost` | 25000 | `secp256k1_recover_cost` |
| `edwards{Validate,Add,Sub,Mul,MsmBase,MsmIncremental}Cost` | 159, 473, 475, 2177, 2273, 758 | `curve25519_edwards_*` |
| `ristretto{Validate,Add,Sub,Mul,MsmBase,MsmIncremental}Cost` | 169, 521, 519, 2208, 2303, 788 | `curve25519_ristretto_*` |
| `bn254{G1Add,G2Add,G1Mul,G2Mul}Cost` | 334, 535, 3840, 15670 | `alt_bn128_g{1,2}_{addition,multiplication}_cost` |
| `bn254Pairing{First,Other}Cost` | 36364, 12121 | `alt_bn128_pairing_one_pair_cost_{first,other}` |
| `bn254{G1Compress,G1Decompress,G2Compress,G2Decompress}Cost` | 30, 398, 86, 13610 | `alt_bn128_g{1,2}_{compress,decompress}` |
| `bigModExpBaseCost`, `bigModExpCostDivisor` | 422, 189 | `big_modular_exponentiation_{base_cost,cost_divisor}` (also bme) |
| `poseidonCostA`, `poseidonCostC` | 61, 542 | `poseidon_cost_coefficient_{a,c}` |
| `blsG1{Add,Sub,Mul,Decompress,Validate}Cost` | 128, 129, 4627, 2100, 1565 | `bls12_381_g1_*` |
| `blsG2{Add,Sub,Mul,Decompress,Validate}Cost` | 203, 204, 8255, 3050, 1968 | `bls12_381_g2_*` |
| `blsOnePairCost`, `blsAdditionalPairCost` | 25445, 13023 | `bls12_381_{one,additional}_pair_cost` |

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

The registry holds the 42 syscalls of §6.1. In the model (`Sbpf/Syscalls/Basic.lean`,
`syscallOfHash`) every one of them is known and modelled (§6.15); the model-only
`Fault.unmodelled` (never a VM outcome) remains for a cross-program invocation whose
callee record (§6.18) is missing or disagrees, so no registered hash is mistaken for an
unknown one.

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

On a failed map by a load, a store or a syscall's *touch*, the access-violation
handler runs. For Mollusk's handler it is a no-op unless the region carries an account
payload, so it does nothing for stack, heap, input-header or 0-account inputs
(txc/transaction.rs:518-536); for an account's data region it may grow the region
(§4.5.4).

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

This is the 0-account case of §4.5.

### 4.5 Program input with accounts (group E; `Sbpf/Input.lean`)

`Sbpf.Input.serialize`, `initState`, `deserialize` and `finish` model
`serialize_parameters` / `deserialize_parameters` (rt/serialization.rs:239-334,
490-698) as `execute` (rt/vm.rs:184-475) calls them for an upgradeable-loader program,
with the access-violation handler (`Sbpf.accountGrow`, `Sbpf/Memory.lean`) in between.

#### 4.5.1 Configuration

`execute` passes `virtual_address_space_adjustments`, `account_data_direct_mapping` and
`direct_account_pointers_in_program_input` from the feature set (rt/vm.rs:205-220); all
three are on in `SVMFeatureSet::all_enabled()` (fs/lib.rs:61-62, 103). The program's
owner is `bpf_loader_upgradeable`, not `bpf_loader_deprecated`, so the ABI is v1
(`serialize_parameters_for_abiv1`). Only this combination is modelled: no copy of the
account data into the input buffer, and the data length field reserves
`MAX_PERMITTED_DATA_INCREASE = 10240` bytes of address space for growth. More than
`MAX_ACCOUNTS_PER_INSTRUCTION = 255` instruction accounts fail with
`MaxAccountsExceeded` before anything is written (rt/serialization.rs:253-256).

#### 4.5.2 Layout (rt/serialization.rs:78-233, 490-610)

The serializer writes one `AlignedMemory<16>` buffer from vaddr `0x4_0000_0000`
(`MM_INPUT_START`):

```
u64   number of instruction accounts N
per instruction account k:
  duplicate (the first instruction account with the same transaction index is j < k):
    u8 j, 7 zero bytes                                     (8 bytes)
  otherwise:
    u8 0xff (NON_DUP_MARKER)        <- metadata vm_addr
    u8 is_signer, u8 is_writable, u8 executable            (flags of instruction account k)
    4 zero bytes                    (the former original_data_len)
    32 key                          <- vm_key_addr
    32 owner                        <- vm_owner_addr
    u64 lamports                    <- vm_lamports_addr
    u64 data length (pre_len)
    [data: not in the buffer; mapped directly, see 4.5.3]   <- vm_data_addr
    8 zero bytes in the buffer, of which the next region skips 8 - align_offset(pre_len)
    u64 rent epoch = u64::MAX
u64   instruction data length L
L     instruction data              <- r2 (instruction_data_offset)
32    program id
P     zero bytes, P = align_offset(size) (SIMD-0449; size below)
8·N   u64 vm_addr of every instruction account (a duplicate repeats its original's)
```

`align_offset(n)` is `(8 - n % 8) % 8` (`BPF_ALIGN_OF_U128 = 8`). `size` is the
up-front size estimate before the pointer array, `8 + Σ(104 per non-duplicate, 8 per
duplicate) + 8 + L + 32` (rt/serialization.rs:509-546), which equals the bytes written
so far. Each non-duplicate occupies 104 bytes of the buffer, of which 88 precede the
data. The flags written are those of the instruction account at that position (the
first occurrence); a duplicate's own flags are never written.

Vaddrs are not buffer offsets: after each account's header the next vaddr jumps by
`pre_len + 10240` (the data and its growth reserve), and the region that follows starts
`8 - align_offset(pre_len)` bytes into the 8 padding bytes, so that its vaddr and its host
address are both 8-aligned again (`write_account`, rt/serialization.rs:146-208). The
rent epoch of an account whose data starts at vaddr `D` is therefore at
`D + pre_len + 10240 + align_offset(pre_len)`.

#### 4.5.3 Regions

`serialize` returns, in address order:

- *header regions*: the buffer from one `region_start` to the next (`push_region`,
  rt/serialization.rs:210-217): the first from offset 0 to the end of account 0's 88
  header bytes (or the whole buffer for 0 non-duplicates), then from each account's
  skipped padding to the next account's data, and the last to the end. Host-mutable,
  no payload, `hostOff = region_start mod 16`.
- *data regions*, one per non-duplicate, at `vm_data_addr`, of the data's length
  (`create_memory_region_of_account`, rt/serialization.rs:56-70; also for length 0). The
  account is *changeable* if its instruction account is writable and the program owns
  it (`can_data_be_changed`, txc/instruction_accounts.rs:338-349). Host-mutable iff
  changeable and not `is_shared()`; payload (the transaction index) iff changeable.
  `hostOff` is the data buffer's host address mod 16: not a property of the runtime but
  of the allocator, so `Placement.hostOff` is an input (0 for every non-empty data
  buffer the system allocators of macOS and glibc hand out; the difftest passes what it
  observes).

The VM's region list is `[rodata, stack, heap] ++` these (rt/vm.rs:144-160, 78-104);
`initState` builds it. In `Region`, a data region is **writable iff changeable**
(`InputRegion.toRegion`): a store to a changeable but shared region fails `map`, runs
the handler, which points the region at the (unshared) account data and makes it
mutable, and succeeds (txc/transaction.rs:614-622), so a program cannot tell the two
apart. Only the host address may change on unsharing or growth (a fresh allocation,
16-aligned under the allocators above; an empty account's data is a dangling pointer,
`hostOff` 1, until it grows): the handler sets `hostOff` to 0 (§4.5.4).
`Region.account` is the payload.

#### 4.5.4 The access-violation handler (txc/transaction.rs:518-623; sbpf/memory_region.rs:838-879)

`MemoryMapping::store` (and so `st`/`stx`) and the syscalls' touch
(`touch_type_mut` / `touch_slice_mut`, sys/lib.rs:631-656: used by `translate_mut!`,
which `sol_memset_` and `sol_memcmp_` use, and directly by `sol_memmove_`/`sol_memcpy_`,
sys/mem_ops.rs:146) call `map_with_access_violation_handler`; loads and other syscall
translations call `map`.
When `map` fails the handler gets a clone of the region `find_region` picked and
`max_len` = the next region's start minus this region's start (`u64::MAX` minus it for
the last). For a region with a payload, a store of `len` bytes at `addr`:

1. `requested = addr + len - start` (saturating); return if `requested > max_len`;
2. touch the account; if `requested` exceeds the region, resize the account data to
   `new_len = min(max_len, MAX_ACCOUNT_DATA_LEN = 10 MiB, old_len + remaining)` with
   zeros, `remaining = max(0, 20 MiB - resize_delta)`, and add `new_len - old_len` to
   `resize_delta`;
3. point the region at the account data, mutable, of the account's length.

Then `map` is retried on the clone, which replaces the region if it succeeds. For a
data region `max_len = pre_len + 10240`, so a store anywhere in the reserve grows the
account at once to `pre_len + 10240` (not to `requested`); a store that ends past the
reserve faults. A store that *starts* at or after the reserve's end is in the next
header region. When the retry fails (only when the 10 MiB cap or the transaction's
growth budget binds) the run ends with an access violation and the account change is
unobservable, so `Sbpf.accountGrow` only returns growth that makes the access fit.
Throughout a run that continues, an account's data length is its region's length.

The model runs the handler in `st`/`stx` (`Sbpf.storeH`), in `translate_mut!`'s touch
(`Sbpf.touchAccess`, so every syscall that writes through it) and in the touches of
`sol_memcpy_`/`sol_memmove_`/`sol_memset_` and `sol_memcmp_`'s result (`Sbpf.sysTouch`,
`Sbpf/Syscalls/Mem.lean`). A syscall whose touch grew an account and that then fails
(its source does not translate, say) leaves the grown region in the VM; the run ends
with the syscall's error, so that is unobservable too. For the proofs, a memory
syscall's body only grows a region when its destination does not already fit, so
`Syscall.body_keeps` (`Sbpf/Symbolic.lean`) takes `sysPre` (the destinations fit) and
keeps its conclusion; the VC generator already has `sysPre`.

#### 4.5.5 Deserialization and the balance check (rt/serialization.rs:612-698; txc/transaction.rs:461-492)

After the program exits with `r0 = 0` (rt/vm.rs:478-485), for each instruction account
in order, skipping duplicates, with the transaction's accounts as they are by then
(`Input.deserialize`):

1. read the owner and the lamports from the header (the buffer offsets deserialization
   computes are the fields' offsets; the header regions are slices of that buffer);
2. if the lamports changed, `set_lamports`: `ExternalAccountLamportSpend` if the program
   does not own the account and they decreased, else `ReadonlyLamportChange` if the
   instruction account is not writable; the change is added to the lamports delta;
3. read the data length field `post_len`: `InvalidRealloc` if it exceeds `pre_len` by
   more than 10240 or exceeds 10 MiB;
4. the data is the data region's bytes (direct mapping: the program's stores went into
   the account), of the region's current length; if that length differs from
   `post_len`, `set_data_length(post_len)`: `InvalidRealloc` above 10 MiB,
   `MaxAccountsDataAllocationsExceeded` if `resize_delta` would pass 20 MiB, then
   `ReadonlyDataModified` (not writable), `ExternalAccountDataModified` (not owned);
   otherwise truncate or zero-extend and update `resize_delta`;
5. if the owner changed, `set_owner`, last: `ModifiedProgramId` unless the program owns
   the account, it is writable and its (new) data is all zero.

The first error is the instruction's error. Key, flags, executable, rent epoch and
`original_data_len` are never read back. `TransactionContext::pop` then fails with
`UnbalancedInstruction` if the lamports delta is not 0 (`Input.finish`; the delta is 0
when a top-level instruction starts). `MaxAccountsDataAllocationsExceeded` and the
lamports delta's `ArithmeticOverflow` cannot happen within one top-level instruction
(255 accounts grow by at most 2.6 MB); the model has the first, not the second.

#### 4.5.6 Entry state

`Input.initState ix entry cu heapSize rodata rodataHostOff env`: the regions of 4.5.3
behind rodata, the 256 KiB stack and the heap, memory = the regions' contents (stack and
heap zero), `r1 = 0x4_0000_0000`, `r2` = the instruction data's vaddr, `r10 =
0x2_0000_1000` (rt/vm.rs:312-313; sbpf/vm.rs:381-387), `env.programId` = the program
account's key, `env.heapSize`, `env.input.metas`. `cu` is the meter when the VM starts:
`create_vm!` has already charged `Input.heapCost heapSize` (rt/vm.rs:35-46, 108-120).

#### 4.5.7 The account model shared with CPI (group D)

- `InputEnv.metas` is `accounts_metadata` (one entry per instruction account,
  duplicates repeat their original's); the CPI syscalls' address checks read it (§6.18).
- A data region is identified by `Region.account = some i` (transaction index i), its
  start is `vm_data_addr`, its reserve ends at the next region's start, and **its
  length is the account's current data length**. A CPI reads these regions back into the
  accounts, and after the call resizes the caller's account and replaces its region
  (`create_memory_region_of_account`) keeping the invariant, with zero bytes exposed by
  later growth; it updates `InputState.resizeDelta` (§6.18 steps 7 and 10).
- During the run, an account's lamports, owner and data length as the program sees them
  live in its header fields in memory; `Input.Instruction.accounts` is the state at
  serialization. A callee's changes reach the caller through those fields and the data
  region, as the runtime's `update_caller_account` writes them.

#### 4.5.8 The instructions sysvar (txc/transaction.rs:407-459)

`TransactionContext::push` runs before the program is serialized (`process_instruction`
pushes, then `process_executable_chain` serializes), at every top-level instruction and
every CPI. If the transaction has the instructions sysvar
(`Sysvar1nstructions1111111111111111111111111`; `find_index_of_account`, the first
account with that key), it borrows it mutably and

1. fails with `InvalidAccountOwner` unless it is owned by `Sysvar1111111111111111111111111111111111111`;
2. `store_current_index_checked` (solana-instructions-sysvar 4.0.0): fails with
   `AccountDataTooSmall` if the data has fewer than 2 bytes, else writes the index of
   the current **top-level** instruction (`next_top_level_instruction_index - 1`; a CPI
   writes its top-level instruction's index) as a `u16` LE into the **last two bytes**.

The rest of the data (the serialized instructions the transaction loader put there) is
untouched. The program reads the sysvar like any account: as an instruction account its
data is mapped directly (§4.5.3), so it sees the stored index; it can neither write the
data nor change the owner or length (it does not own the account), so later pushes write
the same bytes. In the model, `Input.push` (`Sbpf/Input.lean`, with `storeCurrentIndex`
of `Sbpf/Env/Input.lean`) applies this to the instruction's transaction accounts with
`Instruction.topIndex`; serialization, the run and `finish` see the pushed accounts, and a
failure is the instruction's error before anything is serialized. `Cpi.push` applies the
same step at a CPI (§6.18).

#### 4.5.9 Differential test (`conformance/src/input.rs`)

Each case: random transaction accounts (0 to 5 besides the loader and the program;
data lengths 0, small, unaligned, 10240±1, up to 40000 and one of 10 MiB - 16; owned by
the program or not; executable; shared or not), up to 7 instruction accounts with
duplicates and random flags, 0 to 40 bytes of instruction data, and up to 6 stores
(lamport transfers and changes, data length changes within and past the limits, owner
changes, data stores within and past the data and the reserve, header bytes, random
input addresses, memory syscalls); in one case in six the transaction also has the
instructions sysvar (data length 0 to 100, now and then owned by someone else), and the
instruction is the first to eighth top-level one (the earlier ones pushed and popped
first). The reference runs the real `push`, the real serializer, `MemoryMapping::store` with
the real handler, `deserialize_parameters` and `pop`. Compared: the buffer, every
region (vaddr, length, host mutability, payload, host offset, FNV of the bytes), the
metadata, `r2`, how many stores succeeded, the regions after them and `resize_delta`
(unless a store faulted) and the result (the error, or every account's lamports,
owner, executable flag, data length and data hash); or the push's error. The stores also include memory syscalls run through their real bodies
(`sol_memcpy_`, `sol_memmove_`, `sol_memset_`, `sol_memcmp_`'s result) with destinations
in the data, across its end, in the reserve and past it. 49 classes (`TARGETS`; the
instructions sysvar as an instruction account of the first and of a later top-level
instruction, and the push's two errors among them): each
has a directed case, and the phase fails unless every one is covered by an agreeing
case.
`sbpf-difftest --input-only N` runs only this phase.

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

## 6. Syscalls

§6.1-§6.9 cover the six syscalls our builtins use, §6.10-§6.11 the structure shared by
all syscalls in the model, §6.12-§6.14 the runtime syscalls (group A), §6.15 the coverage
of the registry and its one oracle, §6.16 hashes and program addresses (group B), §6.17
curves and big integers (group C), and §6.18 cross-program invocation (group D).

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

**The whole registry.** `create_program_runtime_environment` (sys/lib.rs:313-556) with
`SVMFeatureSet::all_enabled()` and `reject_deployment_of_broken_elfs = false` registers
**42** syscalls. `sol_get_fees_sysvar` is gated on `!disable_fees_sysvar` and
`disable_fees_sysvar` is on (fs/lib.rs:68), so it is **not** registered and its hash is
unknown (`UnsupportedInstruction`). `sol_alloc_free_` is gated on
`!reject_deployment_of_broken_elfs` and is registered. The model's `Syscall` has one
constructor per registered syscall; `Sbpf/Test/Syscalls.lean` checks the hashes of the
names by `decide`, and the difftest checks the list against the real loader
(`conformance/src/syscalls/mod.rs`, `registry_matches`).

| Syscall | Hash | Model |
|---|---|---|
| `abort` | `0xb6fc1a11` | §6.13 |
| `sol_panic_` | `0x686093bb` | §6.13 |
| `sol_log_` | `0x207559bd` | §6.12 |
| `sol_log_64_` | `0x5c2a3178` | §6.12 |
| `sol_log_pubkey` | `0x7ef088ca` | §6.12 |
| `sol_log_compute_units_` | `0x52ba5096` | §6.12 |
| `sol_log_data` | `0x7317b434` | §6.12 |
| `sol_memcpy_`, `sol_memmove_`, `sol_memset_`, `sol_memcmp_` | above | §6.3-§6.6 |
| `sol_remaining_compute_units` | `0xedef5aee` | §6.7 |
| `sol_set_return_data` | `0xa226d3eb` | §6.8 |
| `sol_get_return_data` | `0x5d2245e4` | §6.13 |
| `sol_get_stack_height` | `0x85532d94` | §6.13 |
| `sol_alloc_free_` | `0x83f00e8f` | §6.13 |
| `sol_get_processed_sibling_instruction` | `0xadb8efc8` | §6.13 |
| `sol_get_clock_sysvar` | `0xd56b5fe9` | §6.14 |
| `sol_get_epoch_schedule_sysvar` | `0x23a29a61` | §6.14 |
| `sol_get_rent_sysvar` | `0xbf7188f6` | §6.14 |
| `sol_get_last_restart_slot` | `0x188a0031` | §6.14 |
| `sol_get_epoch_rewards_sysvar` | `0xfdba2b3b` | §6.14 |
| `sol_get_sysvar` | `0x13c1b505` | §6.14 |
| `sol_get_epoch_stake` | `0x5be92f4a` | §6.14 |
| `sol_sha256`, `sol_keccak256`, `sol_blake3`, `sol_sha512` | `0x11f49d86`, `0xd7793abb`, `0x174c5122`, `0x9229cdcc` | §6.16 |
| `sol_create_program_address`, `sol_try_find_program_address` | `0x9377323c`, `0x48504a38` | §6.16 |
| `sol_secp256k1_recover` | `0x17e40350` | §6.17 |
| `sol_curve_validate_point`, `sol_curve_group_op`, `sol_curve_multiscalar_mul` | `0xaa2607ca`, `0xdd1c41a6`, `0x60a40880` | §6.17 |
| `sol_curve_decompress`, `sol_curve_pairing_map` | `0x080c98b0`, `0xf111a47e` | §6.17 |
| `sol_alt_bn128_group_op`, `sol_alt_bn128_compression` | `0xae0c318b`, `0x334fd5ed` | §6.17 |
| `sol_big_mod_exp`, `sol_poseidon` | `0x780e4c15`, `0xc4947c21` | §6.17 |
| `sol_invoke_signed_c`, `sol_invoke_signed_rust` | `0xa22b9c85`, `0xd7449092` | §6.18 |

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
   `result_ptr`, through `translate_mut!` (§6.11). The pointer must be mapped and
   writable, and **4-byte aligned on the host** when `check_aligned`, which is true for
   all non-deprecated loaders (rt/invoke_context.rs:800-810; rt/memory.rs:29-43): the
   model checks `(hostOff + (result_ptr - region start)) % 4 = 0` (§6.11). Stack, heap
   and input host buffers are `AlignedMemory<16>` (`hostOff = 0`), so there this is
   `result_ptr % 4 == 0` for regions at multiples of 2^32. A misaligned pointer fails
   with `MemoryTranslationError::UnalignedPointer`. The output is written even when
   `n = 0`.
5. Returns `r0 = 0`. The comparison result is **not** returned in r0.

### 6.7 `sol_remaining_compute_units()` (sys/lib.rs:2522-2539)

The cost is 100. It returns the remaining CUs after that charge, as described in §5.3.

### 6.8 `sol_set_return_data(addr, len)` (sys/lib.rs:1912-1959)

1. **Cost:** `100 + len / 250`, charged **before** the size check.
2. If `len > 1024` (`MAX_RETURN_DATA`, cpi/lib.rs:330), it fails with
   `ReturnDataTooLarge`.
3. If `len == 0`, the return data becomes empty and there are no memory checks.
   Otherwise it translates `addr[0..len]` as a load and copies it.
4. It replaces the transaction's return data with `(program_id, data)` (the program id
   is the current instruction's, `Env.programId`; in the model `State.returnData` and
   `State.sys.returnProgram`), then returns 0. This happens for `len == 0` too.

### 6.9 Translation rules shared by all syscalls (rt/memory.rs:63-124)

- A `len == 0` slice is never translated.
- If the total size exceeds `isize::MAX`, translation fails with `InvalidLength`.
- Otherwise the mapping goes through `MemoryMapping::map`, with the same
  single-region bounds and writability rules as §4.2.
- Alignment is checked for `T`'s alignment, which is 1 for `u8` and 4 for the memcmp
  `i32`.

Errors are `SyscallError`s, so they do not deplete CUs (§5.4).

### 6.10 The syscall model: environment, monad, log (`Sbpf/Syscalls/Basic.lean`, `Sbpf/Env.lean`)

**Execution.** A syscall's body is `SysM Unit = StateT State (Except SysErr)`. A failure
is `SysErr.fail t`, a `SyscallError` with `t` the state **at the failure point**, or
`SysErr.unmodelled`. Of `t` only the meter and the log survive (the runtime discards a
failed instruction's memory and return data), and the meter matters because several
syscalls charge in **stages** (e.g. `sol_log_data`, `sol_get_return_data`): the CU the
runtime reports after a `SyscallError` is the meter after the charges made before the
failure (`Sbpf.cuAfterFault` reads it from the failed run). `consume n` is
`ComputeMeter::consume_checked` (rt/invoke_context.rs:200-209): with fewer than `n`
units left the meter is set to **0** (`saturating_sub`) and the syscall fails with
`ComputationalBudgetExceeded`; otherwise `n` is subtracted.

**Environment.** `State.env : Env` is what the runtime provides and never changes during
a run: the program id, the stack height (`get_stack_height()`), the log collector's byte
limit, the allocator's heap size, and per syscall group a sub-structure
(`Sbpf/Env/<Group>.lean`): for the runtime group the sysvar cache (the sysvars' raw
account data), the epoch stakes and the instruction trace (§6.13-§6.14). `State.sys` is
the syscalls' other mutable state (the return data's program id, the allocator's
position, per-group sub-structures).

**Log.** `State.log` is the transaction's `LogCollector` (svm-log-collector/src/lib.rs:
7-44): the messages in order, the bytes counted, and whether `Log truncated` was
emitted. `log(m)` with a limit `L` (default `Some(10 000)`; the mock `InvokeContext` uses
the default): if `bytes + |m| >= L` the message is dropped, and the first such drop
pushes the message `Log truncated` (not counted); otherwise `m` is pushed and counted.
Without a limit every message is pushed. Lengths are UTF-8 byte lengths. A later short
message can still be accepted after a truncation.

### 6.11 Host alignment and `translate_mut!` (rt/memory.rs; sys/lib.rs:563-713)

- `translate_type` / `translate_slice` (§6.9) check the **host** alignment of the
  pointer for `T`'s alignment. The host address of `addr` in region `r` is the region's
  host buffer plus `addr - r.start`. The model keeps, per region, `hostOff`: the host
  address of the region's start modulo 16. Stack, heap and the serialized input are
  `AlignedMemory<16>` (0); rodata is borrowed from the ELF bytes, an
  `AlignedMemory<16>`, at the rodata segment's file offset (sbpf/elf.rs:254, 579), so
  its `hostOff` is that offset modulo 16 (0 for the difftest's ELFs).
- `translate_mut!(…)` (sys/lib.rs:662-713) takes a list of `&mut T` / `&mut [T]`
  references. It first **touches** each one for store, in order
  (`map_with_access_violation_handler`, which may grow an account's data region,
  §4.5.4; an empty slice is not touched), then
  translates each for store with the alignment check, then fails with
  `CopyOverlapping` if two host ranges overlap (`is_nonoverlapping`). Distinct regions
  are distinct host buffers and an empty slice is a dangling pointer of length 0, so two
  references overlap iff both are non-empty, in the same region, and their VM ranges
  overlap.
- `translate_string_and_do` (sys/lib.rs:581-597): a `u8` load slice, then
  `str::from_utf8`; invalid UTF-8 (Unicode table 3-7: overlong forms, surrogates, code
  points above U+10FFFF, truncated sequences) fails with `InvalidString`.

### 6.12 Logging (sys/logging.rs; `Sbpf/Syscalls/Log.lean`)

All return `r0 = 0`. `Program log: ` is `stable_log::program_log` (rt/stable_log.rs:42-44).

| Syscall | Charges, in order | Then |
|---|---|---|
| `sol_log_(addr, len)` (4-36) | `max(100, len)` | string at `[addr, addr+len)` (§6.11); log `Program log: <msg>` |
| `sol_log_64_(a1..a5)` (38-58) | 100 | log `Program log: {a1:#x}, …, {a5:#x}` (`0x` + lowercase hex, `0x0` for 0) |
| `sol_log_compute_units_()` (60-81) | 100 | log `Program consumption: <r> units remaining`, `r` the meter **after** the charge, no `Program log: ` prefix |
| `sol_log_pubkey(addr)` (83-107) | 100 | translate a `Pubkey` (32 bytes, align 1, load); log `Program log: <base58>` (five8: one `1` per leading zero byte) |
| `sol_log_data(addr, n)` (109-154) | 100; then `100·n`; then `Σ lenᵢ` (both saturating) | between the first and second charge, translate `n` `VmSlice<u8>` (16 bytes, align 8) at `addr` (`n·16 > isize::MAX`: `InvalidLength`); after the third, translate each `(ptrᵢ, lenᵢ)`; log `Program data: ` and the base64 (standard, padded) of each field joined by single spaces (`Program data: ` with nothing after for `n = 0`) |

### 6.13 Runtime (sys/lib.rs; `Sbpf/Syscalls/Runtime.lean`)

- **`abort()`** (717-731): fails with `SyscallError::Abort`, charging **nothing** (the
  meter after the `call`'s own CU is reported).
- **`sol_panic_(file, len, line, col)`** (733-756): charge `len`; translate the file
  name as a string (§6.11: invalid UTF-8 is `InvalidString`); then always fail with
  `SyscallError::Panic`. Nothing is logged by the syscall.
- **`sol_get_return_data(addr, length, pid)`** (1960-2005): charge 100;
  `n = min(length, |return data|)`; if `n ≠ 0`: charge `(n + 32) / 250` (often 0),
  `translate_mut!` `&mut [u8; n]` at `addr` and `&mut Pubkey` at `pid`, copy the first
  `n` bytes and the return data's program id. Returns the **full** length of the return
  data. With no return data (initially) nothing is translated.
- **`sol_get_stack_height()`** (2107-2122): charge 100, return the stack height (1 for
  a top-level instruction).
- **`sol_alloc_free_(size, free_addr)`** (758-791): registered (§6.1) and callable from
  v3. **No charge.** `Layout::from_size_align(size, 8)` (8 = `BPF_ALIGN_OF_U128`, as
  `check_aligned`) fails iff `size > isize::MAX - 7`: return 0. `free_addr ≠ 0`
  ("unimplemented"): return 0. Otherwise `BpfAllocator::alloc` (rt/invoke_context.rs:
  133-160): `pad = (8 - pos % 8) % 8`; if `pos + pad + size ≤ heap_size` (saturating),
  `pos += pad`, return `MM_HEAP_START + pos` and `pos += size`; else return 0 (`pos`
  unchanged). `pos` starts at 0 per instruction and `heap_size` is the compute budget's
  heap size, which is the heap region's length (rt/vm.rs:152-180).
- **`sol_get_processed_sibling_instruction(index, meta, pid, data, accounts)`**
  (2007-2105): charge 100. Search the instruction trace (txc/transaction.rs:186-228) in
  reverse over `0..next_top_level_instruction_index` at stack height 1, else over the
  last `number_of_cpis_in_trace` entries: skip entries whose caller differs from the
  current instruction's, stop at an entry of lower stack height, and count entries at
  the current height from 0 (the current instruction itself); the one with count
  `index + 1` (saturating) is found. None found: return 0. Found: `translate_mut!` the
  `ProcessedSiblingInstruction` header (`{data_len: u64, accounts_len: u64}`, 16 bytes,
  align 8) at `meta` and read it. If both lengths equal the instruction's,
  `translate_mut!` `&mut Pubkey` at `pid`, `&mut [u8; data_len]` at `data`,
  `&mut [AccountMeta; accounts_len]` at `accounts` (34 bytes each: key, `is_signer`,
  `is_writable` as 0/1, align 1) and the header again (overlap rejected), then write the
  program id, the data and the account metas. Otherwise write the instruction's two
  lengths into the header. Return 1 either way. The model reads the trace from the
  environment as `get_instruction_context_at_index_in_trace` presents it (the difftest
  exports it from the real `TransactionContext`, where all top-level instructions are
  configured before any runs, as the transaction processor does).

### 6.14 Sysvars and epoch stake (sys/sysvar.rs; sys/lib.rs:2788-2862; `Sbpf/Syscalls/Sysvar.lean`)

The sysvar cache (rt/sysvar_cache.rs) holds each sysvar's **raw account data** (only
data that deserializes is admitted, `fill_missing_entries`). The typed getters
deserialize it with bincode (`get_sysvar_obj`; trailing bytes allowed; a `bool` must be
0 or 1) and write the `repr(C)` in-memory value, whose padding is **zero**
(`CloneZeroed`):

| Syscall | Type | Size, align | In-memory bytes from bincode `b` |
|---|---|---|---|
| `sol_get_clock_sysvar` | `Clock` | 40, 8 | `b[0..40]` |
| `sol_get_epoch_schedule_sysvar` | `EpochSchedule` | 40, 8 | `b[0..17] ++ 0⁷ ++ b[17..33]` (padding after `warmup`) |
| `sol_get_rent_sysvar` | `Rent` | 24, 8 | `b[0..17] ++ 0⁷` |
| `sol_get_epoch_rewards_sysvar` | `EpochRewards` (`align(16)`) | 96, 16 | `b[0..81] ++ 0¹⁵` |
| `sol_get_last_restart_slot` | `LastRestartSlot` | 8, 8 | `b[0..8]` |

**Typed getter** (`get_sysvar`, sys/sysvar.rs:7-49): charge `100 + size`; (`check_aligned`
holds); `var_addr ≥ MM_INPUT_START` fails with `InvalidPointer`
(`syscall_parameter_address_restrictions` is on); `translate_mut!` `&mut T` at
`var_addr` (writable, host-aligned to `align`); an absent sysvar fails with
`UnsupportedSysvar` (**after** the translation); write; return 0.

**`sol_get_sysvar(id, var_addr, offset, length)`** (sys/sysvar.rs:170-264): charge
`100 + 32/250 + max(length/250, 10)`; `var_addr ≥ MM_INPUT_START`: `InvalidPointer`;
`translate_mut!` `&mut [u8; length]` at `var_addr`; translate the 32-byte id (load);
`offset + length > u64::MAX` or `var_addr + length > u64::MAX`: `ArithmeticOverflow`;
an id other than clock, epoch schedule, epoch rewards, rent, slot hashes, stake history,
last restart slot, or one not in the cache: return **2**; `offset + length >` the
account data's length: return **1**; else copy the raw bytes
`data[offset, offset + length)` and return 0. Slot hashes and stake history are reachable
only here.

**`sol_get_epoch_stake(var_addr)`** (2788-2862): `var_addr = 0`: charge 100, return the
total epoch stake. Else charge `100 + 32/250 + 10 = 110`, translate a 32-byte vote
address (load), return its stake (0 if unknown). Both come from the
`InvokeContextCallback` (the environment's `epochStake`, `voteStakes`).

### 6.15 Coverage of the registry

Every registered syscall is modelled; none is `SyscallImpl.unmodelled` any more, and
every syscall's mathematics is concrete Lean — the hashes (§6.16) and all of group C
including the bn254 pairing, BLS12-381 and Poseidon (§6.17). The one oracle left is the
**callee of a cross-program invocation** (`CpiEnv.callees`, §6.18): it is another program,
so its behaviour is an input of the caller's run, not part of the caller's semantics. The
caller side is concrete; the model checks the record's entry against it and fails as
`Fault.unmodelled` if it is missing or disagrees. The differential test records the
callee from a real run.

| Group | Files | Section |
|---|---|---|
| A | `Log.lean`, `Runtime.lean`, `Sysvar.lean`, `Mem.lean` | §6.3-6.14 |
| B | `Hash.lean`, `Pda.lean` | §6.16 |
| C | `Curve.lean`, `Curve/*.lean` | §6.17 |
| D | `Cpi.lean` | §6.18 |

Group E (the program input, §4.5) adds no syscall; it gives `translate_mut!`'s touch
the access-violation handler (§4.5.4).

### 6.16 Hashes and program-derived addresses (sys/lib.rs; `Sbpf/Syscalls/Hash.lean`, `Sbpf/Syscalls/Pda.lean`)

The four hash functions and the ed25519 curve check are implemented **concretely** in
Lean (`Sbpf.Crypto`), not supplied by the environment (`HashEnv` is empty); the
difftest compares their output with the Rust crates on every call, and
`Sbpf/Test/Hash.lean` pins NIST/Keccak/BLAKE3 vectors (including multi-chunk BLAKE3
trees and inputs around Keccak's 136-byte rate) and the program addresses of
solana-syscalls' `test_create_program_address`.

| Syscall | Hasher (off-chain crate) | Output |
|---|---|---|
| `sol_sha256` | `sha2::Sha256` (solana-sha256-hasher 3.1.0) | 32 |
| `sol_keccak256` | `sha3::Keccak256` (solana-keccak-hasher 3.1.0): **original Keccak padding** `0x01 … 0x80` (`0x81` for one byte), rate 136, not SHA3-256 | 32 |
| `sol_blake3` | `blake3::Hasher::new()` (solana-blake3-hasher 3.1.0, blake3 1.8.5): unkeyed, default 32-byte output, full chunk tree (1024-byte chunks, left subtree = largest power of two of chunks below the count) | 32 |
| `sol_sha512` | `sha2::Sha512` (solana-sha512-hasher 1.0.1) | 64 (`Hash512`) |

**`SyscallHash<H>(vals, n, result)`** (2717-2788), the same for all four, with
`sha256_base_cost = 85`, `sha256_byte_cost = 1`, `sha256_max_slices = 20 000` and
`mem_op_base_cost = 10` for every hasher (lib.rs:193-299; rt/execution_budget.rs:79,
211-214, 233):

1. `n > 20 000`: log (`ic_msg!`, no `Program log: ` prefix)
   `<Name> Hashing <n> sequences in one syscall is over the limit 20000`
   (`Name` = `Sha256`, `Keccak256`, `Blake3`, `Sha512`) and fail (`TooManySlices`),
   **charging nothing**.
2. Charge 85.
3. `translate_mut!` the result `&mut [u8; out]` (store, align 1): an early check, so a
   bad result pointer fails before any slice is charged.
4. If `n > 0`: translate the `VmSlice<u8>` array (16 bytes each, align 8, load). For
   each slice **in order**: translate it (load; empty: never), **then** charge
   `max(10, len / 2)` (saturating), then absorb it. The digest is that of the
   concatenation.
5. `translate_mut!` the result again, write the digest, `r0 = 0`.

The result may overlap the inputs (nothing checks it; the digest is computed before
the write).

**Program addresses.** `create_program_address(seeds, pid)` (solana-address 2.7.0
src/syscalls.rs:392-423, the off-chain branch): more than 16 seeds or a seed over 32
bytes is `MaxSeedLengthExceeded`; otherwise `h = sha256(seed₀ ‖ … ‖ pid ‖
"ProgramDerivedAddress")`, and `h` on the curve is `InvalidSeeds`, else `h` is the
address. "On the curve" is `CompressedEdwardsY(h).decompress().is_some()`
(solana-address src/lib.rs:188-199; curve25519-dalek 4.1.3 edwards.rs:194-220,
field.rs:243-289): `y` = the low 255 bits of `h` (little-endian; bit 255, the sign bit,
is ignored) **taken mod p** (`p = 2²⁵⁵ - 19`; a non-canonical `y ≥ p` is accepted),
`u = y² - 1`, `v = d·y² + 1`, `r = u·v³·(u·v⁷)^((p-5)/8)`, `check = v·r²`; valid iff
`check = u` or `check = -u` (i.e. `u/v` is a square, 0 included). dalek 4 does not
reject `x = 0` with the sign bit set. About half of all digests are on the curve.

**`translate_and_check_program_address_inputs`** (795-818): translate the seed array
(`VmSlice<u8>`, 16 bytes, align 8, load; empty: never); `n > 16`: fail (`BadSeeds`,
after that translation); for each seed in order: `len > 32` fails (`BadSeeds`) before
its translation (load); then the 32-byte program id (load, align 1).

**`sol_create_program_address(seeds, n, pid, address)`** (820-857): charge 1500;
the inputs; no address (on the curve): `r0 = 1`, nothing written or translated;
otherwise `translate_mut!` `&mut [u8; 32]` at `address`, write, `r0 = 0`.

**`sol_try_find_program_address(seeds, n, pid, address, bump)`** (859-910): charge
1500; the inputs; then `for _ in 0..255` with the bump starting at 255: derive with the
bump appended as one more seed (`[bump]`); if valid, `translate_mut!` `&mut u8` at
`bump` and `&mut [u8; 32]` at `address` (touch both, translate both, `CopyOverlapping`
if they overlap), write the bump byte and the address, `r0 = 0`; otherwise
`bump -= 1` (saturating) and charge 1500 **after every failed try, the last one
included**. After 255 failures (bumps 255…1; 0 is never tried) `r0 = 1`. With 16
seeds the appended bump makes 17, every try fails with `MaxSeedLengthExceeded`, which
the loop treats as a failed try: the call charges `256 · 1500 = 384 000` and returns 1
without translating the outputs. Every failure is a `SyscallError` with the meter
after the charges so far.

### 6.17 Curves and big integers (sys/lib.rs:911-2700; `Sbpf/Syscalls/Curve.lean`, `Sbpf/Syscalls/Curve/*.lean`)

`all_enabled` turns on BLS12-381 (`enable_bls12_381_syscall`), the alt_bn128
little-endian and G2 operations and `abort_on_invalid_curve` (fs/lib.rs:57-100), so an
unknown curve id or operation is **always** a `SyscallError` (`InvalidAttribute`),
before any charge; `r0 = 1` means only "the inputs are not valid". Every syscall
charges once, except `sol_big_mod_exp` (two charges). Bit 7 of an id selects the other
byte order: **big-endian** for the BLS12-381 curve ids (`5 | 0x80` …), **little-endian**
for the alt_bn128 operations (`LE_FLAG`). Costs are `SVMTransactionExecutionCost::default`
(rt/execution_budget.rs:207-262). All pointers are `u8` arrays (alignment 1) except the
`BigModExpParams` and the Poseidon `VmSlice`s (alignment 8). "`translate_mut!` check"
below is the mapping-only `translate_mut!` some syscalls do before computing ("for error
compatibility"); a result is written through a second `translate_mut!` after a
successful computation.

| Syscall | Ids / ops | Cost | Translations, in order | Result |
|---|---|---|---|---|
| `sol_secp256k1_recover(hash, id, sig, res)` (911-977) | — | 25 000 | `translate_mut!` check res 64; hash 32; sig 64 | 0 and `x‖y` (BE), or 2 (id ≥ 4, also id > 255), 3 (bad signature) |
| `sol_curve_validate_point(curve, pt)` (979-1115) | 0 Edwards, 1 Ristretto, 5/0x85 BLS G1, 6/0x86 BLS G2 | 159, 169, 1 565, 1 968 | pt 32 / 96 / 192 | 0 valid, 1 not |
| `sol_curve_group_op(curve, op, l, r, res)` (1215-1707) | curves as above; op 0 add, 1 sub, 2 mul (l = 32-byte scalar) | Ed 473/475/2 177, Rist 521/519/2 208, G1 128/129/4 627, G2 203/204/8 255 | l, r; then res (point size) | 0 and the point, or 1 |
| `sol_curve_multiscalar_mul(curve, s, p, n, res)` (1709-1826) | 0, 1 | `2 273 + 758(n-1)` / `2 303 + 788(n-1)` (saturating) | n > 512: `InvalidLength` **before the curve check**; scalars 32n; points 32n; res 32 | 0 and `Σ sᵢPᵢ` (identity for n = 0), or 1 |
| `sol_curve_decompress(curve, pt, res)` (1117-1214) | 5/0x85, 6/0x86 only | 2 100, 3 050 | pt 48 / 96; res 96 / 192 | 0 and the point, or 1 |
| `sol_curve_pairing_map(curve, n, g1, g2, res)` (1828-1910) | 4/0x84 only | `25 445 + 13 023(n-1)` | g1 96n; g2 192n; res 576 | 0 and the Gt element, or 1 (n > 8, bad point) |
| `sol_alt_bn128_group_op(op, in, len, res)` (2126-2268) | 0 G1 add, 4 G2 add, 2 G1 mul, 6 G2 mul, 3 pairing (`\|0x80` LE); 1, 5 (sub) are unknown | 334, 535, 3 840, 15 670, pairing `36 364 + 12 121(len/192 - 1) + 85 + len + 32` | `translate_mut!` check res (64/128/64/128/32); input len | 0 and the result, or 1 |
| `sol_alt_bn128_compression(op, in, len, res)` (2538-2700) | 0 G1 compress, 1 G1 decompress, 2 G2 compress, 3 G2 decompress (`\|0x80` LE) | `100 +` 30, 398, 86, 13 610 | `translate_mut!` check res (32/64/64/128); input len | 0 and the result, or 1 |
| `sol_big_mod_exp(params, res)` (2368-2445) | — | 422, then the operation cost | params 48 (align 8); a length > 512: `InvalidLength`; exponent; **charge**; base; modulus; invalid modulus: `InvalidAttribute`; res `modulus_len` | 0 |
| `sol_poseidon(params, endian, vals, n, res)` (2449-2510) | params 0; endian 0 BE, 1 LE | `61n² + 542` | params ≠ 0 or endian > 1: fail, no charge; n > 12: log `Poseidon hashing n sequences is not supported`, `InvalidLength`; `translate_mut!` check res 32; vals 16n (align 8); each input | 0 and the hash, or 1 |

**big_mod_exp** (solana-big-mod-exp 4.0.0): numbers are **little-endian**; the modulus
must be odd and > 1 (an empty one is invalid); the result is `base^exp mod m` padded to
`modulus_len`. Operation cost (sys/lib.rs:2286-2366): `ℓ = max(base_len, modulus_len)`,
`mc = ℓ²` (ℓ ≤ 64) or `ℓ²/4 + 96ℓ - 3072`; `oc = 15·mc` if the exponent is exactly 1
(LE: first byte 1, rest 0) else `mc · max(adj, 75)` with `adj` the index of the
exponent's highest set bit (for > 32 bytes: `8(len-32)` + that index in the top 32
bytes); cost `⌈oc / 189⌉`. A cost above `u64::MAX` (impossible with lengths ≤ 512)
drains the meter.

**secp256k1** (libsecp256k1 0.7.2): the hash is reduced mod n (never `InvalidHash`);
`r, s < n` (`parse_standard`; high s accepted); `r, s ≠ 0`; id bit 1 uses `x = r + n`,
requiring `r < p - n`; `R` must exist with id bit 0 as y parity; `Q = r⁻¹(sR - mG) ≠ O`.

**Curve25519** (curve25519-dalek 4.1.3): Edwards decoding takes `y` from the low 255
bits **unreduced** and needs `(y²-1)/(dy²+1)` square (a sign bit on `x = 0` is
accepted; no torsion check); Ristretto decoding is RFC 9496 (canonical, non-negative
`s`; `t` non-negative, `y ≠ 0`); scalars must be canonical (`< ℓ`); results are
re-encoded.

**bn254** (solana-bn254 3.2.1, ark 0.5): field elements are 32-byte LE `< p` (BE
inputs reverse each 32-byte field for G1, each 64-byte `Fp2` for G2); the `y` of an
uncompressed point (the `x` of a compressed one; in `Fp2` its `c1`) carries flags in
bits 7 (negative) and 6 (infinity) of its last byte: both set is an error, the set bit
is removed before the `< p` check, infinity makes the point the identity. All-zero
input is the identity; the identity is output as zeros. G1 add (BE ≤ 128 bytes,
zero-padded; LE exactly 128) and G1 mul (BE ≤ 96, LE exactly 96; the scalar is any
256-bit integer) check the curve equation; G2 add (exactly 256) checks only the curve
equation; G2 mul (exactly 160) and the pairing (a multiple of 192) also check the G2
subgroup. Compression parses with no check at all and sets the negative flag when
`y > -y` (`Fp2` compares `c1` first); decompression picks the smaller root, the larger
with the negative flag.

**bn254 pairing** (`Bn254.pairing`, `Sbpf/Syscalls/Curve/Pairing.lean`): the result is
1 if the product of the pairings of the pairs is 1 in `F_p¹²` (no pairs: 1), else 0, as a
32-byte integer in the call's byte order. Only "is the product 1" is observable, so the
model need not reproduce ark's optimal ate pairing value: it computes the ate pairing with
loop `t - 1 = 6u²` (Miller loop on the twist, lines evaluated through the D-type untwist,
exact final exponentiation `(p¹² - 1) / r`). Both are non-degenerate bilinear maps
`G1 × G2 → μ_r`, hence powers of each other by an exponent prime to `r`, so a product is 1
under one exactly when it is under the other (non-degeneracy: `e(G1, G2) ≠ 1`, pinned in
`Sbpf/Test/Curve.lean`). Identity points contribute 1.

**BLS12-381** (solana-bls12-381-syscall 0.1.1, blstrs 0.7.1, blst 0.3.17;
`Sbpf/Syscalls/Curve/Bls12381.lean`). The crate works on the Zcash big-endian encoding
(48-byte elements, a G2 coordinate as `c1 ‖ c0`); the little-endian ids (5, 6, 4) reverse
every 48-byte element and put `c0` before `c1`, inputs and outputs alike.

- *Uncompressed point* (`to_affine_subgroup_unchecked`): the first BE byte must carry
  neither the compression (`0x80`) nor the sign (`0x20`) flag; with the infinity flag
  (`0x40`) every other bit must be 0 (the identity); otherwise `x`, `y` (each element
  `< p`) must be on the curve, and in G1 `x = 0` (the points `(0, ±2)`) is rejected. All
  zeros is **invalid** (not on the curve). `to_affine` adds the subgroup check (blst's
  endomorphism tests, equivalent on the curve to `r·P = O`; the identity passes).
- *validate* = `to_affine`; *add*, *sub* use `to_affine_subgroup_unchecked` (points
  outside the subgroup are accepted and added with the group law); *mul* uses
  `to_affine`, then the scalar: 32 bytes in the call's byte order, `< r` (0 allowed).
- *decompress* (`blst_p{1,2}_uncompress`, then the subgroup check): the compression flag
  is required; the infinity flag needs every other bit 0; `x` is the low 381 bits (the
  flag bits cleared), every element `< p`; `y = √(x³ + b)` must exist, and is negated
  unless its `sgn0` (`y > (p-1)/2`; in `F_p²` that of `c1`, or `c0` if `c1 = 0`) equals
  the `0x20` flag; G1 rejects `x = 0`.
- Outputs (`to_uncompressed`): the identity is `0x40` and zeros, else `x ‖ y`.
- *pairing map* (`n ≤ 8`, else 1; every point fully checked; no pairs: the identity):
  `Bls12::multi_miller_loop` then `final_exponentiation`. blst's Miller loop runs over
  `|z|` and conjugates (`z` is negative), and its final exponentiation raises to
  `3 (p¹² - 1) / r`, so the value is `conj(f_{|z|,Q}(P) ^ (3 (p¹² - 1) / r))` with the
  M-type untwist (`ξ = 1 + u`). It is written as blst's `fp12` (`c0.c0.c0, c0.c0.c1,
  c0.c1.c0, …, c1.c2.c1`, each `F_p` 48 bytes LE); big-endian reverses all 576 bytes.

**Poseidon** (solana-poseidon 4.0.0 `hashv`, light-poseidon 0.4.0 `new_circom`;
`Sbpf/Syscalls/Curve/Poseidon.lean`): the circom Poseidon over the bn254 scalar field,
`x⁵`, width `t = n + 1` (2…13), 8 full rounds and `R_P = 56, 57, 56, 60, 60, 63, 64,
63, 60, 66, 60, 65` partial rounds, state `0 ‖ inputs`, the hash is the first element.
The round constants and MDS matrices are **generated** by the procedure light-poseidon's
tables come from (`generate_parameters_grain.sage 1 0 254 t 8 R_P r`: the Grain LFSR,
rejection-sampled 254-bit constants, a Cauchy matrix `1 / (xᵢ + yⱼ)`), not embedded; for
these widths the script's resampling never triggers, and the generated tables equal the
crate's (every width is difftested, `nK-ok`). Checks: `n ≥ 1`; every input exactly 32
bytes, `< r` in the call's byte order. The hash is written in the same byte order.

**Differential test** (`conformance/src/syscalls/curve.rs`): every case runs the model
with nothing supplied (`CurveEnv` is empty). Besides each curve / operation / byte order
with its result, the translations and the budgets, the classes cover the edge inputs,
judged on the input bytes: BLS uncompressed points that are the identity, all zeros,
flagged, non-canonical, `x = 0`, off the curve or outside the subgroup (validate); add /
sub with an identity, a left identity in sub, a point outside the subgroup, `P + P`,
`P - P`; mul with a point outside the subgroup or a scalar `≥ r`; compressed points
without the compression flag, a bad infinity encoding, non-canonical, `x = 0`, off the
curve or outside the subgroup; pairing maps with 8 pairs, an identity, a point outside
the subgroup; bn254 pairings with an identity and with 4-6 pairs; Poseidon with every
width 1-12, a wrong input length, an input equal to the modulus and one equal to
`modulus - 1`. Generated programs call BLS12-381, both pairings and Poseidon of every
width too.

### 6.18 Cross-program invocation (rt/cpi.rs, sys/cpi.rs; `Sbpf/Syscalls/Cpi.lean`)

`sol_invoke_signed_c` and `sol_invoke_signed_rust` (sys/cpi.rs:11-86) both run
`cpi_common` (rt/cpi.rs:773-892); they differ only in the layouts they translate. Under
`SVMFeatureSet::all_enabled()` the three feature flags that shape it are all on:
`syscall_parameter_address_restrictions`, `virtual_address_space_adjustments` and
`account_data_direct_mapping` (fs/lib.rs:60-62); `check_aligned` is true (the caller is
not owned by the deprecated loader). The model is the **caller side**, exact; the
**callee** is an oracle (below).

**Steps, in source order** (every failure is a `SyscallError` that keeps the meter as it
is; only the charges move it):

1. Charge `invoke_units = 946` (rt/execution_budget.rs:21).
2. Translate the instruction.
   - Rust (rt/cpi.rs:538-601): `StableInstruction` (80 bytes, align 8: `accounts` and
     `data` as `StableVec {addr, cap, len}`, then `program_id`), the `AccountMeta` slice
     (34 bytes each, align 1: pubkey, is_signer, is_writable; `repr(C)`), the data slice.
   - C (rt/cpi.rs:676-742): `SolInstruction` (40 bytes, align 8: program_id_addr,
     accounts_addr, accounts_len, data_addr, data_len), the program id (32 bytes, align
     1), the `SolAccountMeta` slice (16 bytes, align 8: pubkey_addr, **is_writable,
     is_signer**), the data slice.
   - Then `check_instruction_size`: at most 255 metas (`MAX_ACCOUNTS_PER_INSTRUCTION`) and
     10 240 data bytes; then **charge** `data_len / 250 + (metas × 34) / 250`; then per
     meta its two flag bytes must be 0 or 1 (`InvalidArgument`), and in C its pubkey is
     translated (32 bytes, align 1) right after its check.
3. `translate_signers` (rt/cpi.rs:631-674), no charge: with `signers_len > 0`, the
   `VmSlice<VmSlice<u8>>` slice (16 bytes, align 8), at most 16 signers
   (`TooManySigners`); per signer its seed slice, at most 16 seeds
   (`MaxSeedLengthExceeded`), each seed's bytes, then
   `create_program_address(seeds, caller_program_id)` (a seed above 32 bytes or an
   ed25519 point: `BadSeeds`), signer by signer, with group B's
   `Sbpf.Crypto.createProgramAddress` (§6.16).
4. `check_authorized_program` (rt/cpi.rs:159-187): not the native loader, BPF loader,
   deprecated loader, nor the upgradeable loader except its upgrade (3), set-authority
   (4), set-authority-checked (7) and close (5) instructions; not a precompile
   (`InvokeContextCallback::is_precompile`, false in the mock: `CpiEnv.precompiles`).
5. `prepare_next_cpi_instruction` (rt/invoke_context.rs:349-485): each meta's key must
   be a transaction account (else log `Instruction references an unknown account <key>`,
   `MissingAccount`); a repeated account gets the union of the flags of all its metas
   (every occurrence); for each first occurrence in order, it must be a caller
   instruction account (`MissingAccount`, no log), and neither writable unless writable
   in the caller (log `<key>'s writable privilege escalated`) nor signer unless signer in
   the caller or a derived signer (log `<key>'s signer privilege escalated`), both
   `PrivilegeEscalation`; then the program must be a caller instruction account (log
   `Unknown program <id>`, `MissingAccount`). Keys are base 58.
6. Translate the account infos (rt/cpi.rs:901-1106): `addr + len × size` (saturating;
   48 bytes Rust, 56 bytes C) must lie below `MM_INPUT_START` (`InvalidPointer`); the
   slice (align 8); at most 255 infos; **charge** `len × 80 / 250` (SIMD-0339); each
   info's key (32 bytes). Then for each callee account that is not a repeat: an
   executable one is **charged** `data_len / 250` and skipped; otherwise the first info
   with its key (none: log `Instruction references an unknown account`,
   `MissingAccount`), its serialized metadata (none: log `Internal error: index mismatch
   for account`, `MissingAccount`), then:
   - Rust `AccountInfo` (rt/cpi.rs:272-406; key ptr, lamports `Rc`, data `Rc`, owner
     ptr, …): key and owner pointers must equal the serialized addresses (log
     ``Invalid account info pointer `key': 0x… != 0x…``, `InvalidPointer`); the lamports
     `RefCell` value is at the `Rc` + 24 (strong, weak, borrow flag): it is translated as
     a `u64` (align 8), must lie below the input region (`InvalidPointer`, no log), and
     its value must be the serialized lamports address (log); that address is translated
     for store (align 8), and the owner for store (align 1). The data `RefCell` value
     (`Rc` + 24) must lie below the input region (no log), is translated as `&[u8]` (16
     bytes, align 8), its pointer must be the serialized data address (log); the length
     field 8 bytes further must lie below the input region and is translated for store
     **without** the alignment check.
   - C `SolAccountInfo` (rt/cpi.rs:408-536): key, owner, lamports and data addresses
     must equal the serialized ones (in that order, logged); lamports and owner are
     translated for store; the `data_len` field (info + 16) must lie below the input
     region and is translated for store without the alignment check.
   - `get_serialized_data` (rt/cpi.rs:216-270): the length in the info may not exceed
     `original_data_len + 10 240` (`InvalidRealloc`, no log); with direct mapping nothing
     else is translated.
   - **Charge** the length in the info `/ 250`.
7. `update_callee_account` (rt/cpi.rs:1108-1177) per translated account, through the
   **caller's** instruction account (its flags; "owned" means owned by the caller
   program): lamports from the caller's memory (`set_lamports`: a decrease needs
   ownership, `ExternalAccountLamportSpend`; any change needs writable,
   `ReadonlyLamportChange`); a different length in the info (`set_data_length`: at most
   10 MiB, the transaction's growth at most 20 MiB, then writable
   `ReadonlyDataModified` and owned `ExternalAccountDataModified`; zero-filled); a
   different owner in memory (`set_owner`: owned, writable, data all zero, else
   `ModifiedProgramId`). With direct mapping no data is copied: the caller's data region
   is the account's buffer, so the account's data and length at this point are its
   region's (including growth by the access-violation handler, §4.5.4). `set_data_length`
   updates `resize_delta` (`sys.input.resizeDelta`). A length or owner change, or the
   callee account being writable, makes the region be replaced after the call.
8. `process_instruction` (rt/invoke_context.rs:603-616): `push` (rt/invoke_context.rs:
   275-306, txc/transaction.rs:407-459): reentrancy (the callee program on the stack and
   not the caller: `ReentrancyNotAllowed`), the transaction's lamports must balance
   (`UnbalancedInstruction`), `next_top_level + cpis < 64` (trace capacity), then the
   nesting level must be below 9 (`CallDepth`); the callee; `pop` (lamports balanced).
9. `update_caller_account` (rt/cpi.rs:1235-1329) for the accounts writable in the
   callee: write the account's lamports and owner into the caller's memory; a length
   above `original + 10 240` fails (log `Account data size realloc limited to 10240 in
   inner instructions`, `InvalidRealloc`); a changed length is written to the info's
   length field and to the serialized length 8 bytes before the data (translated for
   store, align 8).
10. `update_caller_account_region` (rt/cpi.rs:1179-1233) for the flagged accounts: the
    region holding the data address is replaced by one at the same start on the
    account's buffer, of the data's length, with the handler payload and writable iff
    the caller may change the data (`create_memory_region_of_account`,
    rt/serialization.rs:56-70; a shared buffer starts host-read-only but the handler
    unshares it, so the model calls it writable as in §4.5.3), host offset 0 for
    non-empty data; it may not reach the next region (`InvalidMemoryRegion`,
    sbpf/memory_region.rs:961-984). Return 0. The region's growth reserve is unchanged:
    a later store past the new length grows the account through the handler (§4.5.4).

**The callee oracle.** `process_executable_chain` of the `k`-th invocation is
`CpiEnv.callees[k]` (`Sbpf/Env/Cpi.lean`): what the real callee saw on entry (program,
stack height, instruction accounts with their flags, data, every transaction account)
and did (success, consumed CUs, the messages it logged including `Program … invoke [h]`
and `Program … success` / `failed: …`, return data, every account after it). The model
checks the entry against its own caller-side state, and fails as `unmodelled` (a status
mismatch in the difftest) if they differ or the entry is missing, so the caller side's
effect on the callee is compared too. Its logs survive a failure.

**One account model with group E (§4.5, §4.5.7).** The caller's input is the serialized
input of `Sbpf.Input`: the metadata the address checks compare with is `env.input.metas`,
and a region with a payload (`Region.account = some t`) is account `t`'s data, whose
length is the account's data length. At each CPI the model reads those regions back into
the transaction accounts it keeps (`CpiState.accounts`; lamports and owner as the runtime
holds them, the header fields being the program's view), so data written or grown
through the access-violation handler before the call reaches the callee; `resize_delta`
is `sys.input.resizeDelta`, updated by the handler, by the caller-side
`set_data_length` and by the callee's length changes; and the replaced regions keep the
invariant (length = data length, the bytes a later growth exposes are zero). `push` also
updates the instructions sysvar if the transaction has it (§4.5.8): the same owner and
length checks as the top-level push, and the same index written again (the top-level push
stored it and the program can change neither the sysvar's owner, length nor data), so
it never changes the data.

**Differential test** (`conformance/src/syscalls/cpi.rs`): the callee is a real builtin
(`Callee`, registered in the mock `InvokeContext`'s program cache, and for self-invocation
as the caller's loader) running a script of `BorrowedInstructionAccount` operations; it
records the oracle. The caller's input is the real `serialize_parameters` of the current
instruction (shared accounts included), mapped with the real access-violation handler;
the model gets the same regions and metadata. A case may edit the serialized header
fields before the program starts (what the program's own stores there would do) and,
for the checks the real layout cannot reach (a read-only or unmapped lamports, owner or
serialized-length field, missing metadata), override metadata entries; a region placed
in a growth reserve reaches `InvalidMemoryRegion`. After a successful run every input
region (start, length, writability, payload, host offset, bytes) is compared. Coverage:
82 classes for the C ABI and 84 for the Rust one (success variants, including a shared
account, a call after handler growth, self-invocation and a store into the reserve after
a resize; every limit, translation failure, pointer check, privilege and account error,
push/callee/pop failure, write-back failure, and the budget classes per charge) through
the sweep, 200 deep randomized cases in `tests/regressions/cpi/`, and random calls in
generated programs.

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

### 7.3 The loader in Lean (`Sbpf/Elf.lean`, group F)

`Sbpf.loadElf : ByteArray → Except LoadError (Program × Rodata × Nat)` is what the
program cache does with the bytes of an account (rt/program_cache_entry.rs:207-216):
`Executable::load` (sbpf/elf.rs:470-485) then `Executable::verify::<RequisiteVerifier>`
(sbpf/elf.rs:379-386, sbpf/verifier.rs:214-413). It returns the text (bytes and vaddr,
as `Program`), the rodata (`Rodata`: the read-only `Region` at `MM_RODATA_START` with
its `hostOff`, and its bytes) and the entry pc, or the first error. `Sbpf.initState`
builds the VM's state at the entry from that and the input regions: regions rodata,
stack (`4096 · 64` bytes, writable), heap (`env.heapSize`) then the input
(rt/vm.rs:60-101); `r1 = MM_INPUT_START`, `r2` given (rt/vm.rs:312-313), `r10 =
MM_STACK_START + 4096` (sbpf/vm.rs:381-387), the rest 0.

Steps and errors, in source order (the error text is the Rust `Debug`, which the
difftest compares):

| Check | Error |
|---|---|
| fewer than 52 bytes (`get_sbpf_version` reads `e_flags` at 48, sbpf/elf.rs:1279-1295) | `ValueOutOfBounds` |
| `e_flags ≥ 4` (V4 and Reserved are not in `V0..=V3`) | `UnsupportedSBPFVersion` |
| `e_flags ∈ {0,1,2}` | lenient parser: **not modelled** (`LoadError.lenient`) |
| fewer than 64 bytes (`parse_file_header`, sbpf/elf_parser/mod.rs:272-289) | `ValueOutOfBounds` |
| the file-header condition of §7.1 (sbpf/elf.rs:505-528) | `FailedToParse("invalid file header")` |
| `phdr[0].p_flags = PF_R` but `e_phnum < 2` (sbpf/elf.rs:537-545) | `FailedToParse("invalid file header")` |
| each *expected* header (1 or 2, sbpf/elf.rs:546-566) | `InvalidProgramHeader` |
| `e_entry + 7` (saturating) outside `[p_vaddr, p_vaddr + p_memsz)` of the text, or `e_entry % 8 ≠ 0` (sbpf/elf.rs:583-591) | `FailedToParse("invalid file header")` |
| the verifier, slot by slot | `VerifierError` (below) |

The alignment checks of `parse_file_header` and `slice_from_bytes` cannot fail (the
bytes are first copied into an `AlignedMemory<16>`, sbpf/elf.rs:497). Program headers
after the expected ones are never read: an ELF with 3 headers whose last is garbage
loads. `e_type`, `e_shoff`, `e_shentsize`, `e_shnum`, `e_shstrndx` and `p_align` are
never checked. The text segment's `p_offset` must be the end of the previous
segment (or of the header table), so the layout is fixed by the sizes.

**Rodata host alignment.** The rodata region borrows the aligned copy, so its host
address modulo 16 is its file offset modulo 16. With a `PF_R` header that offset is
`64 + 56 · e_phnum`, so it is 8 when `e_phnum` is odd (e.g. 3 headers), else 0. Without
one the region is empty (at offset `64 + 56 · e_phnum`). This is `Region.hostOff`.

**Function registry.** Empty: `enable_symbol_and_section_labels` is off, so the strict
parser registers no symbols (sbpf/elf.rs:598-664). Static syscalls resolve by hash
when executed (§3.6, §3.9).

**Verifier for v3** (`Sbpf.Elf.verifyE`; `Sbpf.verify` is the same check as a `Bool`,
and `verifyE_ok` proves they accept the same programs). Per slot, the opcode's own
check first, then `check_registers`:

- unknown opcode (not in §2.4, including `0x00`) → `UnknownOpCode(opc, pc)`;
- `lddw`: `(pc + 1) · 8 ≥ len` → `LDDWCannotBeLast`; next slot's opcode ≠ 0 →
  `IncompleteLDDW(pc)`; the loop then skips the second slot, whose other fields are
  never checked;
- jumps (class 5 except `call`/`callx`/`exit`, and JMP32): the target `pc + 1 + off`
  outside `[0, len/8)` → `JumpOutOfCode(target as usize, pc)` (a negative target
  prints as `2^64 - k`); a target slot with opcode 0 → `JumpToMiddleOfLDDW(target,
  pc)`. **Any** opcode-0 slot counts, not only an `lddw` tail; one that is not an
  `lddw` tail fails `UnknownOpCode` itself, unless the jump comes first;
- `div`/`mod` by immediate (`0x34 0x94 0x37 0x97`) with `imm = 0` → `DivisionByZero`;
- immediate shifts with `imm < 0` or `imm ≥ 32/64` → `ShiftWithOverflow(imm as u64,
  32|64, pc)` (the sign-extended value);
- `le`/`be` with `imm ∉ {16, 32, 64}` → `UnsupportedLEBEArgument`;
- `callx` with `dst > 9` → `InvalidRegister` (before the register check);
- then `src > 10` → `InvalidSourceRegister`; `dst = 10` on a non-store →
  `CannotWriteR10`; `dst > 10` → `InvalidDestinationRegister`.

**Surprise:** an `lddw`'s register errors name its **second** slot (`pc + 1`): the
`lddw` arm increments `insn_ptr` before `check_registers(&insn, …, insn_ptr)`
(sbpf/verifier.rs:232-235, 410). Found by the differential test.

Not checked by the v3 verifier: `call imm` targets (an out-of-range `src = 1` call or
an unknown syscall hash fails only when executed, §3.6), the last instruction (no
"must end in `exit`/`ja`" rule; running off the end is `ExecutionOverrun` at run time),
`callx` targets, and the second slot of `lddw` beyond its opcode. `ProgramLengthNotMultiple`
and `NoProgram` cannot follow a successful load (the text header is a non-empty
multiple of 8), and the final `insn_ptr != len / 8` check cannot fire. On x86_64 the
program cache then JIT-compiles (rt/program_cache_entry.rs:222-232); its errors are not
modelled (the reference here runs on arm64).

**Differential test** (`conformance/src/elf_load.rs`, run by `make difftest` after the
generated phase, as many ELFs as generated cases): valid ELFs built like `elf::build`
(sometimes with 1-2 extra random program headers) holding a generated program and
random rodata, then mutated (header fields, program-header fields, entry, truncation,
appended bytes, opcodes, registers, immediates, jump offsets, `lddw` halves). Both
sides must agree on the outcome (the error's `Debug` text, or the text bytes and vaddr,
the rodata bytes, vaddr and host offset, the text's offset relative to the rodata and
the entry), and every outcome kind in `elf_load::KINDS` must be reached.
`sbpf-difftest --elf FILE` compares real files (and, for an accepted file, checks that
`elf::parse`, the reader `xtask extract` uses, takes the same text, rodata and entry).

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
8. **Syscalls** preserve r1–r10 in the interpreter. Only r0 is written. A failed
   syscall reports the meter at its failure point (staged charges, §6.10).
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
- The host alignment of each region (`hostOff`, §6.11) is derived from
  `AlignedMemory<HOST_ALIGN=16>` buffers and the ELF layout. It is not stated explicitly
  in source. Account-data regions under direct mapping (serialized input with
  accounts) point at the accounts' own buffers; their `hostOff` is for the input
  model (group E) to supply.
- `sbpf-linker` 0.2.8's general layout policy (it might emit a PF_R rodata segment
  for other programs) is inferred from one build only.
