/-!
# VM and runtime constants

Every constant of `solana-sbpf` 0.23.0, `solana-program-runtime` / `solana-syscalls` /
`solana-transaction-context` 4.3.0 and the SDK crates they lock, under Mollusk's
`SVMFeatureSet::all_enabled()` configuration, that the model uses or that a proof about a
program will want: the memory map, the stack and the heap, the instruction and
transaction limits (account sizes, resizes, CPI depth and sizes, seeds, return data, the
log), the compute-unit limits and every syscall cost. The note
(`docs/sbpf-v3-semantics.md` §1.4) lists them.

Each constant's doc names its source (`crate`, file:line; `sbpf/` is `solana-sbpf` 0.23.0,
`rt/` `solana-program-runtime` 4.3.0, `sys/` `solana-syscalls` 4.3.0, `txc/`
`solana-transaction-context` 4.3.0). The definitions are plain literals so that proofs
unfold them to numbers (`simp only [stackFrameSize]`, `decide`).

**Keeping them in step with the VM.** `Constants.table` lists every constant with its
value; `sbpf-run` prints it for the request `{"constants": true}`, and the conformance
check (`conformance/src/constants.rs`, run by `make difftest` and `make test`) compares
each one with the value the real crates give (their public constants, the runtime's
`Config`, `SVMTransactionExecutionBudget` and `SVMTransactionExecutionCost`, or the
runtime's behaviour), and fails on a mismatch, on a constant of this file the table
misses, or on one it has no Rust source for. After bumping the crate versions,
`make difftest` lists every constant that moved.
-/

namespace Sbpf

/-! ## Memory map (sbpf/ebpf.rs:36-51) -/

/-- `ebpf::MM_REGION_SIZE` (sbpf/ebpf.rs:41): each region's 4 GiB slot. -/
def mmRegionSize : Nat := 2 ^ 32
/-- `ebpf::MM_RODATA_START` (sbpf/ebpf.rs:43). -/
def mmRodataStart : BitVec 64 := 0
/-- `ebpf::MM_BYTECODE_START` (sbpf/ebpf.rs:45). -/
def mmBytecodeStart : BitVec 64 := 0x100000000
/-- `ebpf::MM_STACK_START` (sbpf/ebpf.rs:47). -/
def mmStackStart : BitVec 64 := 0x200000000
/-- `ebpf::MM_HEAP_START` (sbpf/ebpf.rs:49); also `HEAP_START_ADDRESS`
(solana-program-entrypoint 3.1.1, lib.rs:37). -/
def mmHeapStart : BitVec 64 := 0x300000000
/-- `ebpf::MM_INPUT_START` (sbpf/ebpf.rs:51). -/
def mmInputStart : BitVec 64 := 0x400000000
/-- The alignment of the host buffers behind the regions (`ebpf::HOST_ALIGN`,
sbpf/ebpf.rs:36; `AlignedMemory<16>`): every alignment a syscall checks divides it. -/
def hostAlign : Nat := 16

/-! ## The VM's `Config` (sys/lib.rs:343-359) -/

/-- `Config::stack_frame_size` (`SVMTransactionExecutionBudget::stack_frame_size`,
rt/execution_budget.rs:81; `DEFAULT_STACK_FRAME_SIZE`, sbpf/vm.rs:52). -/
def stackFrameSize : Nat := 4096
/-- `Config::max_call_depth` (`MAX_CALL_DEPTH`, rt/execution_budget.rs:24): the 64th
nested `call` faults. -/
def maxCallDepth : Nat := 64
/-- `Config::stack_size()` (sbpf/vm.rs:149-151): the stack region's length, 256 KiB. -/
def stackSize : Nat := stackFrameSize * maxCallDepth
/-- `Config::instruction_meter_checkpoint_distance` (sys/lib.rs:348). Not observable:
the interpreter meters every instruction exactly (note §5). -/
def instructionMeterCheckpointDistance : Nat := 10000
/-- The newest SBPF version the loader accepts: `Config::enabled_sbpf_versions` ends at
`SBPFVersion::V3` (sys/lib.rs:340). -/
def maxSbpfVersion : Nat := 3

/-! ## Compute budget (rt/execution_budget.rs:8-80) -/

/-- `MAX_COMPUTE_UNIT_LIMIT` (rt/execution_budget.rs:26), the transaction's compute-unit
limit (`SVMTransactionExecutionBudget::compute_unit_limit`) and what Mollusk gives an
instruction. -/
def maxComputeUnitLimit : Nat := 1400000
/-- `DEFAULT_INSTRUCTION_COMPUTE_UNIT_LIMIT` (rt/execution_budget.rs:31): an
instruction's limit without a compute-budget instruction. -/
def defaultInstructionComputeUnitLimit : Nat := 200000
/-- `max_instruction_stack_depth` with `raise_cpi_nesting_limit_to_8` (SIMD-0268;
`MAX_INSTRUCTION_STACK_DEPTH_SIMD_0268`, rt/execution_budget.rs:10): the largest
`get_stack_height()`, a top-level instruction being 1. -/
def maxInstructionStackDepth : Nat := 9
/-- The deepest CPI nesting: `maxInstructionStackDepth - 1` = 8 nested invocations
(SIMD-0268). -/
def maxCpiDepth : Nat := maxInstructionStackDepth - 1
/-- `MAX_INSTRUCTION_TRACE_LENGTH` (txc/lib.rs:26;
`SVMTransactionExecutionBudget::max_instruction_trace_length`): instructions per
transaction, top-level and CPI together. -/
def maxInstructionTraceLength : Nat := 64
/-- `sha256_max_slices` (rt/execution_budget.rs:79): slices per hash syscall. -/
def sha256MaxSlices : Nat := 20000

/-! ## Heap (rt/execution_budget.rs:28-36, rt/vm.rs:35-46) -/

/-- `HEAP_LENGTH` (solana-program-entrypoint 3.1.1, lib.rs:39;
`SVMTransactionExecutionBudget::heap_size`): the heap without a `RequestHeapFrame`. -/
def defaultHeapSize : Nat := 32 * 1024
/-- `MIN_HEAP_FRAME_BYTES` (rt/execution_budget.rs:36). -/
def minHeapFrameBytes : Nat := 32 * 1024
/-- `MAX_HEAP_FRAME_BYTES` (rt/execution_budget.rs:35): the largest heap. -/
def maxHeapFrameBytes : Nat := 256 * 1024
/-- `PAGE_SIZE_KB * KIBIBYTE` of `calculate_heap_cost` (rt/vm.rs:36-37): the heap is
charged per 32 KiB page beyond the first. -/
def heapPageSize : Nat := 32 * 1024

/-! ## Log (svm-log-collector/src/lib.rs:5) -/

/-- `LOG_MESSAGES_BYTES_LIMIT`, the default `LogCollector::bytes_limit`. -/
def logMessagesBytesLimit : Nat := 10000

/-! ## Accounts and instructions -/

/-- `MAX_ACCOUNTS_PER_INSTRUCTION` (txc/lib.rs:17). -/
def maxAccountsPerInstruction : Nat := 255
/-- `MAX_ACCOUNTS_PER_TRANSACTION` (txc/lib.rs:14). -/
def maxAccountsPerTransaction : Nat := 256
/-- `MAX_INSTRUCTION_DATA_LEN` (txc/lib.rs:18): the largest instruction data, also of
a CPI. -/
def maxInstructionDataLen : Nat := 10 * 1024
/-- `MAX_ACCOUNT_DATA_LEN` (txc/lib.rs:19): the largest account, 10 MiB (the
access-violation handler and CPI's resize check). -/
def maxAccountDataLen : Nat := 10 * 1024 * 1024
/-- `MAX_PERMITTED_DATA_LENGTH` (solana-system-interface 3.3.0, lib.rs:22): the largest
account, 10 MiB (deserialization's check). -/
def maxPermittedDataLength : Nat := 10 * 1024 * 1024
/-- `MAX_PERMITTED_DATA_INCREASE` (solana-account-info 3.1.1, lib.rs:23;
solana-program-entrypoint): the largest growth of one account in one instruction,
10 KiB, and the address space the serializer reserves after each account's data. -/
def maxPermittedDataIncrease : Nat := 10 * 1024
/-- `MAX_ACCOUNT_DATA_GROWTH_PER_INSTRUCTION` (txc/lib.rs:24). -/
def maxAccountDataGrowthPerInstruction : Nat := 10 * 1024
/-- `MAX_ACCOUNT_DATA_GROWTH_PER_TRANSACTION` (txc/lib.rs:23): 20 MiB of account growth
per transaction. -/
def maxAccountDataGrowth : Int := 2 * 10 * 1024 * 1024
/-- `MAX_PERMITTED_ACCOUNTS_DATA_ALLOCATIONS_PER_TRANSACTION` (solana-system-interface
3.3.0, lib.rs:30). -/
def maxPermittedAccountsDataAllocationsPerTransaction : Nat := 2 * 10 * 1024 * 1024

/-! ## Program input (solana-program-entrypoint 3.1.1; rt/serialization.rs) -/

/-- `BPF_ALIGN_OF_U128` (solana-program-entrypoint, lib.rs:380): the serializer's
alignment, and the allocator's when `check_aligned`. -/
def bpfAlignOfU128 : Nat := 8
/-- `NON_DUP_MARKER` (solana-program-entrypoint, lib.rs:42): the first byte of a
serialized account that is not a duplicate. -/
def nonDupMarker : Nat := 0xff
/-- A serialized (non-duplicate) account's bytes before its data (rt/serialization.rs:
560-570): marker, signer, writable, executable, 4 bytes of padding, key, owner,
lamports, data length. -/
def serAccountHeaderLen : Nat := 88
/-- A serialized duplicate account (rt/serialization.rs:581-584): its index and 7 bytes
of padding. -/
def serDupAccountLen : Nat := 8

/-! ## Cross-program invocation (rt/cpi.rs; solana-cpi 3.1.0; solana-address 2.7.0) -/

/-- `MAX_SIGNERS` (rt/cpi.rs:62). -/
def maxSigners : Nat := 16
/-- `MAX_CPI_ACCOUNT_INFOS` (rt/cpi.rs:106). -/
def maxCpiAccountInfos : Nat := 255
/-- `ACCOUNT_INFO_BYTE_SIZE` (rt/cpi.rs:68): the bytes each account info is charged as. -/
def accountInfoByteSize : Nat := 80
/-- `size_of::<AccountMeta>()` (solana-instruction 3.5.0): pubkey, is_signer,
is_writable. -/
def accountMetaSize : Nat := 34
/-- `MAX_RETURN_DATA` (solana-cpi, lib.rs:330). -/
def maxReturnData : Nat := 1024
/-- `MAX_SEEDS` (solana-address, lib.rs:60): seeds of a program address. -/
def maxSeeds : Nat := 16
/-- `MAX_SEED_LEN` (solana-address, lib.rs:58). -/
def maxSeedLen : Nat := 32

/-! ## Big-integer modular exponentiation (solana-big-mod-exp 4.0.0, lib.rs:23-27) -/

/-- `BIG_MOD_EXP_MAX_BYTES`. -/
def bigModExpMaxBytes : Nat := 512
/-- `BIG_MOD_EXP_MIN_EXPONENT_LENGTH`. -/
def bigModExpMinExponentLength : Nat := 75
/-- `BIG_MOD_EXP_MOD_REDUCTION_COMPLEXITY_FACTOR`. -/
def bigModExpModReductionComplexityFactor : Nat := 15

/-! ## Curve syscall limits -/

/-- `MAX_PAIRING_LENGTH` (solana-bls12-381-syscall 0.1.1, pairing.rs:13): the most
pairs `sol_curve_pairing_map` accepts. -/
def blsMaxPairs : Nat := 8
/-- The most inputs `sol_poseidon` hashes (sys/lib.rs:2466, `vals_len > 12`; also
light-poseidon 0.4.0's widest parameters, `MAX_X5_LEN - 1`). -/
def poseidonMaxInputs : Nat := 12

/-! ## Costs: `SVMTransactionExecutionCost::default()` (rt/execution_budget.rs:205-262) -/

/-- `syscall_base_cost`. -/
def syscallBaseCost : Nat := 100
/-- `mem_op_base_cost`. -/
def memOpBaseCost : Nat := 10
/-- `cpi_bytes_per_unit`. -/
def cpiBytesPerUnit : Nat := 250
/-- `sysvar_base_cost`. -/
def sysvarBaseCost : Nat := 100
/-- `log_64_units`. -/
def log64Units : Nat := 100
/-- `log_pubkey_units`. -/
def logPubkeyUnits : Nat := 100
/-- `create_program_address_units`. -/
def createProgramAddressUnits : Nat := 1500
/-- `invoke_units` (`DEFAULT_INVOCATION_COST`, rt/execution_budget.rs:21). -/
def invokeUnits : Nat := 946
/-- `sha256_base_cost`, charged by all four hashes. -/
def sha256BaseCost : Nat := 85
/-- `sha256_byte_cost`. -/
def sha256ByteCost : Nat := 1
/-- `heap_cost` (`DEFAULT_HEAP_COST`, rt/execution_budget.rs:30): per heap page beyond
the first. -/
def heapPageCost : Nat := 8
/-- `get_remaining_compute_units_cost`. Not charged: `sol_remaining_compute_units`
charges `syscall_base_cost` (sys/lib.rs:2534). -/
def getRemainingComputeUnitsCost : Nat := 100
/-- `secp256k1_recover_cost`. -/
def secp256k1RecoverCost : Nat := 25000
/-- `curve25519_edwards_validate_point_cost`. -/
def edwardsValidateCost : Nat := 159
/-- `curve25519_edwards_add_cost`. -/
def edwardsAddCost : Nat := 473
/-- `curve25519_edwards_subtract_cost`. -/
def edwardsSubCost : Nat := 475
/-- `curve25519_edwards_multiply_cost`. -/
def edwardsMulCost : Nat := 2177
/-- `curve25519_edwards_msm_base_cost`. -/
def edwardsMsmBaseCost : Nat := 2273
/-- `curve25519_edwards_msm_incremental_cost`. -/
def edwardsMsmIncrementalCost : Nat := 758
/-- `curve25519_ristretto_validate_point_cost`. -/
def ristrettoValidateCost : Nat := 169
/-- `curve25519_ristretto_add_cost`. -/
def ristrettoAddCost : Nat := 521
/-- `curve25519_ristretto_subtract_cost`. -/
def ristrettoSubCost : Nat := 519
/-- `curve25519_ristretto_multiply_cost`. -/
def ristrettoMulCost : Nat := 2208
/-- `curve25519_ristretto_msm_base_cost`. -/
def ristrettoMsmBaseCost : Nat := 2303
/-- `curve25519_ristretto_msm_incremental_cost`. -/
def ristrettoMsmIncrementalCost : Nat := 788
/-- `alt_bn128_g1_addition_cost`. -/
def bn254G1AddCost : Nat := 334
/-- `alt_bn128_g2_addition_cost`. -/
def bn254G2AddCost : Nat := 535
/-- `alt_bn128_g1_multiplication_cost`. -/
def bn254G1MulCost : Nat := 3840
/-- `alt_bn128_g2_multiplication_cost`. -/
def bn254G2MulCost : Nat := 15670
/-- `alt_bn128_pairing_one_pair_cost_first`. -/
def bn254PairingFirstCost : Nat := 36364
/-- `alt_bn128_pairing_one_pair_cost_other`. -/
def bn254PairingOtherCost : Nat := 12121
/-- `alt_bn128_g1_compress`. -/
def bn254G1CompressCost : Nat := 30
/-- `alt_bn128_g1_decompress`. -/
def bn254G1DecompressCost : Nat := 398
/-- `alt_bn128_g2_compress`. -/
def bn254G2CompressCost : Nat := 86
/-- `alt_bn128_g2_decompress`. -/
def bn254G2DecompressCost : Nat := 13610
/-- `big_modular_exponentiation_base_cost` (also `BIG_MOD_EXP_BASE_CU`). -/
def bigModExpBaseCost : Nat := 422
/-- `big_modular_exponentiation_cost_divisor` (also `BIG_MOD_EXP_CU_DIVISOR`). -/
def bigModExpCostDivisor : Nat := 189
/-- `poseidon_cost_coefficient_a`. -/
def poseidonCostA : Nat := 61
/-- `poseidon_cost_coefficient_c`. -/
def poseidonCostC : Nat := 542
/-- `bls12_381_g1_add_cost`. -/
def blsG1AddCost : Nat := 128
/-- `bls12_381_g2_add_cost`. -/
def blsG2AddCost : Nat := 203
/-- `bls12_381_g1_subtract_cost`. -/
def blsG1SubCost : Nat := 129
/-- `bls12_381_g2_subtract_cost`. -/
def blsG2SubCost : Nat := 204
/-- `bls12_381_g1_multiply_cost`. -/
def blsG1MulCost : Nat := 4627
/-- `bls12_381_g2_multiply_cost`. -/
def blsG2MulCost : Nat := 8255
/-- `bls12_381_g1_decompress_cost`. -/
def blsG1DecompressCost : Nat := 2100
/-- `bls12_381_g2_decompress_cost`. -/
def blsG2DecompressCost : Nat := 3050
/-- `bls12_381_g1_validate_cost`. -/
def blsG1ValidateCost : Nat := 1565
/-- `bls12_381_g2_validate_cost`. -/
def blsG2ValidateCost : Nat := 1968
/-- `bls12_381_one_pair_cost`. -/
def blsOnePairCost : Nat := 25445
/-- `bls12_381_additional_pair_cost`. -/
def blsAdditionalPairCost : Nat := 13023

/-! ## The table the conformance check reads -/

namespace Constants

/-- Every constant of this file and its value (an `Int` or a `BitVec` as its natural
number). `sbpf-run` prints it for `{"constants": true}`; the conformance check fails if
a constant of this file is missing here. -/
def table : List (String × Nat) :=
  [("mmRegionSize", mmRegionSize), ("mmRodataStart", mmRodataStart.toNat),
   ("mmBytecodeStart", mmBytecodeStart.toNat), ("mmStackStart", mmStackStart.toNat),
   ("mmHeapStart", mmHeapStart.toNat), ("mmInputStart", mmInputStart.toNat),
   ("hostAlign", hostAlign),
   ("stackFrameSize", stackFrameSize), ("maxCallDepth", maxCallDepth),
   ("stackSize", stackSize),
   ("instructionMeterCheckpointDistance", instructionMeterCheckpointDistance),
   ("maxSbpfVersion", maxSbpfVersion),
   ("maxComputeUnitLimit", maxComputeUnitLimit),
   ("defaultInstructionComputeUnitLimit", defaultInstructionComputeUnitLimit),
   ("maxInstructionStackDepth", maxInstructionStackDepth), ("maxCpiDepth", maxCpiDepth),
   ("maxInstructionTraceLength", maxInstructionTraceLength),
   ("sha256MaxSlices", sha256MaxSlices),
   ("defaultHeapSize", defaultHeapSize), ("minHeapFrameBytes", minHeapFrameBytes),
   ("maxHeapFrameBytes", maxHeapFrameBytes), ("heapPageSize", heapPageSize),
   ("logMessagesBytesLimit", logMessagesBytesLimit),
   ("maxAccountsPerInstruction", maxAccountsPerInstruction),
   ("maxAccountsPerTransaction", maxAccountsPerTransaction),
   ("maxInstructionDataLen", maxInstructionDataLen),
   ("maxAccountDataLen", maxAccountDataLen),
   ("maxPermittedDataLength", maxPermittedDataLength),
   ("maxPermittedDataIncrease", maxPermittedDataIncrease),
   ("maxAccountDataGrowthPerInstruction", maxAccountDataGrowthPerInstruction),
   ("maxAccountDataGrowth", maxAccountDataGrowth.toNat),
   ("maxPermittedAccountsDataAllocationsPerTransaction",
     maxPermittedAccountsDataAllocationsPerTransaction),
   ("bpfAlignOfU128", bpfAlignOfU128), ("nonDupMarker", nonDupMarker),
   ("serAccountHeaderLen", serAccountHeaderLen), ("serDupAccountLen", serDupAccountLen),
   ("maxSigners", maxSigners), ("maxCpiAccountInfos", maxCpiAccountInfos),
   ("accountInfoByteSize", accountInfoByteSize), ("accountMetaSize", accountMetaSize),
   ("maxReturnData", maxReturnData), ("maxSeeds", maxSeeds), ("maxSeedLen", maxSeedLen),
   ("blsMaxPairs", blsMaxPairs), ("poseidonMaxInputs", poseidonMaxInputs),
   ("bigModExpMaxBytes", bigModExpMaxBytes),
   ("bigModExpMinExponentLength", bigModExpMinExponentLength),
   ("bigModExpModReductionComplexityFactor", bigModExpModReductionComplexityFactor),
   ("syscallBaseCost", syscallBaseCost), ("memOpBaseCost", memOpBaseCost),
   ("cpiBytesPerUnit", cpiBytesPerUnit), ("sysvarBaseCost", sysvarBaseCost),
   ("log64Units", log64Units), ("logPubkeyUnits", logPubkeyUnits),
   ("createProgramAddressUnits", createProgramAddressUnits), ("invokeUnits", invokeUnits),
   ("sha256BaseCost", sha256BaseCost), ("sha256ByteCost", sha256ByteCost),
   ("heapPageCost", heapPageCost),
   ("getRemainingComputeUnitsCost", getRemainingComputeUnitsCost),
   ("secp256k1RecoverCost", secp256k1RecoverCost),
   ("edwardsValidateCost", edwardsValidateCost), ("edwardsAddCost", edwardsAddCost),
   ("edwardsSubCost", edwardsSubCost), ("edwardsMulCost", edwardsMulCost),
   ("edwardsMsmBaseCost", edwardsMsmBaseCost),
   ("edwardsMsmIncrementalCost", edwardsMsmIncrementalCost),
   ("ristrettoValidateCost", ristrettoValidateCost), ("ristrettoAddCost", ristrettoAddCost),
   ("ristrettoSubCost", ristrettoSubCost), ("ristrettoMulCost", ristrettoMulCost),
   ("ristrettoMsmBaseCost", ristrettoMsmBaseCost),
   ("ristrettoMsmIncrementalCost", ristrettoMsmIncrementalCost),
   ("bn254G1AddCost", bn254G1AddCost), ("bn254G2AddCost", bn254G2AddCost),
   ("bn254G1MulCost", bn254G1MulCost), ("bn254G2MulCost", bn254G2MulCost),
   ("bn254PairingFirstCost", bn254PairingFirstCost),
   ("bn254PairingOtherCost", bn254PairingOtherCost),
   ("bn254G1CompressCost", bn254G1CompressCost),
   ("bn254G1DecompressCost", bn254G1DecompressCost),
   ("bn254G2CompressCost", bn254G2CompressCost),
   ("bn254G2DecompressCost", bn254G2DecompressCost),
   ("bigModExpBaseCost", bigModExpBaseCost), ("bigModExpCostDivisor", bigModExpCostDivisor),
   ("poseidonCostA", poseidonCostA), ("poseidonCostC", poseidonCostC),
   ("blsG1AddCost", blsG1AddCost), ("blsG2AddCost", blsG2AddCost),
   ("blsG1SubCost", blsG1SubCost), ("blsG2SubCost", blsG2SubCost),
   ("blsG1MulCost", blsG1MulCost), ("blsG2MulCost", blsG2MulCost),
   ("blsG1DecompressCost", blsG1DecompressCost), ("blsG2DecompressCost", blsG2DecompressCost),
   ("blsG1ValidateCost", blsG1ValidateCost), ("blsG2ValidateCost", blsG2ValidateCost),
   ("blsOnePairCost", blsOnePairCost), ("blsAdditionalPairCost", blsAdditionalPairCost)]

end Constants

end Sbpf
