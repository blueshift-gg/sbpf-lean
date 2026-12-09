//! The model's VM and runtime constants (`Sbpf/Constants.lean`) against the
//! real crates.
//!
//! `sbpf-run` prints `Sbpf.Constants.table` for the request
//! `{"constants": true}`. Every constant must equal the value of each of its
//! Rust sources (`reference`): a public constant of the crate, a field of the
//! runtime's `Config`, `SVMTransactionExecutionBudget` or
//! `SVMTransactionExecutionCost`, the runtime's behaviour (the heap page, the
//! serializer's layout), or, for the few constants the crates keep private, the
//! constant's definition in the locked crate's source (`private_const`). The
//! check fails on a mismatch, on a `def` of `Sbpf/Constants.lean` that the
//! table misses, on a constant without a Rust source, and on a Rust source
//! without a constant. So after bumping the crate versions, `make difftest`
//! lists every constant that moved.

use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
    process::Command,
};

use serde_json::{json, Value};
use solana_program_runtime::execution_budget::{
    self as eb, SVMTransactionExecutionBudget, SVMTransactionExecutionCost,
};
use solana_sbpf::ebpf;

use crate::{difftest::Model, input, vm};

/// The model's constants file (the `def`s the table must list).
pub fn constants_path() -> PathBuf {
    crate::package_dir().join("Sbpf/Constants.lean")
}

/// The names of the constants `Sbpf/Constants.lean` defines: every top-level
/// `def NAME :` (the table itself excepted).
pub fn declared(src: &str) -> Vec<String> {
    src.lines()
        .filter_map(|l| {
            let l = l
                .strip_prefix("def ")
                .or_else(|| l.strip_prefix("abbrev "))?;
            let name = l.split([' ', ':']).next()?;
            (name != "table").then(|| name.to_string())
        })
        .collect()
}

/// The source directory of the locked crate `name` (`cargo metadata` of this
/// crate: offline first, then with network access, for a fresh machine whose
/// registry cache lacks some locked package, e.g. one only another platform
/// uses).
fn crate_dir(name: &str) -> Result<PathBuf, String> {
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR")).join("Cargo.toml");
    let metadata = |offline: bool| {
        let mut c = Command::new(&cargo);
        c.args(["metadata", "--format-version", "1", "--manifest-path"])
            .arg(&manifest);
        if offline {
            c.arg("--offline");
        }
        c.output().map_err(|e| format!("cargo metadata: {e}"))
    };
    let mut out = metadata(true)?;
    if !out.status.success() {
        out = metadata(false)?;
    }
    if !out.status.success() {
        return Err(format!(
            "cargo metadata: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let v: Value = serde_json::from_slice(&out.stdout).map_err(|e| e.to_string())?;
    let pkgs = v["packages"]
        .as_array()
        .ok_or("cargo metadata: no packages")?;
    let p = pkgs
        .iter()
        .find(|p| p["name"] == name)
        .ok_or_else(|| format!("cargo metadata: no package {name}"))?;
    let m = PathBuf::from(p["manifest_path"].as_str().unwrap_or_default());
    Ok(m.parent().unwrap_or(Path::new(".")).to_path_buf())
}

/// A private `const NAME: T = <integer literal>;` of `file` in the locked
/// crate `krate`.
fn private_const(krate: &str, file: &str, name: &str) -> Result<u64, String> {
    let path = crate_dir(krate)?.join(file);
    let src = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let pat = format!("const {name}:");
    let line = src
        .lines()
        .find(|l| l.trim_start().starts_with(&pat))
        .ok_or_else(|| format!("{krate} {file}: no `{pat}`"))?;
    let rhs = line
        .split_once('=')
        .map(|(_, r)| r.trim().trim_end_matches(';').replace('_', ""))
        .unwrap_or_default();
    rhs.parse()
        .map_err(|_| format!("{krate} {file}: `{name}` is not an integer literal: {line}"))
}

/// The most pairs `bls12_381_pairing_map` accepts (identity points).
fn bls_max_pairs() -> u64 {
    use solana_bls12_381_syscall as bls;
    let mut g1 = [0u8; 96];
    g1[0] = 0x40;
    let mut g2 = [0u8; 192];
    g2[0] = 0x40;
    (0..64u64)
        .take_while(|&n| {
            let a = vec![bls::PodG1Point(g1); n as usize];
            let b = vec![bls::PodG2Point(g2); n as usize];
            bls::bls12_381_pairing_map(bls::Version::V0, &a, &b, bls::Endianness::BE).is_some()
        })
        .last()
        .unwrap_or(0)
}

/// The most inputs `solana_poseidon::hashv` hashes.
fn poseidon_max_inputs() -> u64 {
    let v = [0u8; 32];
    (1..64u64)
        .take_while(|&n| {
            let vals = vec![&v[..]; n as usize];
            solana_poseidon::hashv(
                solana_poseidon::Parameters::Bn254X5,
                solana_poseidon::Endianness::BigEndian,
                &vals,
            )
            .is_ok()
        })
        .last()
        .unwrap_or(0)
}

/// `PAGE_SIZE_KB * KIBIBYTE` of `calculate_heap_cost` (rt/vm.rs:35-46): the
/// largest heap that costs nothing extra is one page.
fn heap_page_size() -> u64 {
    use solana_program_runtime::vm::calculate_heap_cost;
    let (mut lo, mut hi) = (1u64, u64::from(u32::MAX));
    // the largest size with cost 0 (cost is monotone in the size)
    while lo < hi {
        let mid = lo + (hi - lo).div_ceil(2);
        if calculate_heap_cost(mid as u32, 1) == 0 {
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    lo
}

/// The serializer's layout (rt/serialization.rs:555-590), measured on real
/// `serialize_parameters` runs: (bytes of a non-duplicate account before its
/// data, bytes of a duplicate account).
fn serialization_layout(loaders: &vm::Loaders) -> (u64, u64) {
    let acct = input::Acct {
        key: [7; 32],
        lamports: 1,
        data: vec![],
        len: 0,
        owner: [9; 32],
        executable: false,
        shared: false,
    };
    let case = |ix: Vec<(u16, bool, bool)>| input::InputCase {
        name: "constants".into(),
        accounts: vec![acct.clone()],
        ix,
        data: vec![],
        edits: vec![],
        top: 0,
    };
    let one = input::reference(&case(vec![(2, false, false)]), loaders);
    let two = input::reference(&case(vec![(2, false, false), (2, false, false)]), loaders);
    // metas: [vm_addr, original_data_len, key, lamports, owner, data]
    let header = one.metas[0][5] - one.metas[0][0];
    let ix = |r: &input::Reference| r.out["ix_data"].as_u64().unwrap_or(0);
    (header, ix(&two) - ix(&one))
}

/// Each constant's Rust sources: name ↦ [(source, value)].
pub type Reference = BTreeMap<&'static str, Vec<(String, u64)>>;

/// Every constant's Rust sources.
pub fn reference() -> Result<Reference, String> {
    let loaders = vm::loaders();
    let config = loaders.exact.get_config().clone();
    let budget = SVMTransactionExecutionBudget::new_with_defaults(true);
    let cost = SVMTransactionExecutionCost::default();
    let log = solana_svm_log_collector::LogCollector::default();
    let (ser_header, ser_dup) = serialization_layout(&loaders);
    let rt_cpi = |name: &str| private_const("solana-program-runtime", "src/cpi.rs", name);

    let mut m = Reference::new();
    let mut add = |name: &'static str, src: &str, v: u64| {
        m.entry(name).or_default().push((src.to_string(), v));
    };
    // Memory map
    add("mmRegionSize", "ebpf::MM_REGION_SIZE", ebpf::MM_REGION_SIZE);
    add(
        "mmRodataStart",
        "ebpf::MM_RODATA_START",
        ebpf::MM_RODATA_START,
    );
    add(
        "mmBytecodeStart",
        "ebpf::MM_BYTECODE_START",
        ebpf::MM_BYTECODE_START,
    );
    add("mmStackStart", "ebpf::MM_STACK_START", ebpf::MM_STACK_START);
    add("mmHeapStart", "ebpf::MM_HEAP_START", ebpf::MM_HEAP_START);
    add(
        "mmHeapStart",
        "solana_program_entrypoint::HEAP_START_ADDRESS",
        solana_program_entrypoint::HEAP_START_ADDRESS,
    );
    add("mmInputStart", "ebpf::MM_INPUT_START", ebpf::MM_INPUT_START);
    add("hostAlign", "ebpf::HOST_ALIGN", ebpf::HOST_ALIGN as u64);
    // The VM's Config
    let c = "create_program_runtime_environment Config";
    add(
        "stackFrameSize",
        &format!("{c}.stack_frame_size"),
        config.stack_frame_size as u64,
    );
    add(
        "stackFrameSize",
        "budget.stack_frame_size",
        budget.stack_frame_size as u64,
    );
    add(
        "maxCallDepth",
        &format!("{c}.max_call_depth"),
        config.max_call_depth as u64,
    );
    add(
        "maxCallDepth",
        "execution_budget::MAX_CALL_DEPTH",
        eb::MAX_CALL_DEPTH as u64,
    );
    add(
        "stackSize",
        &format!("{c}.stack_size()"),
        config.stack_size() as u64,
    );
    add(
        "instructionMeterCheckpointDistance",
        &format!("{c}.instruction_meter_checkpoint_distance"),
        config.instruction_meter_checkpoint_distance as u64,
    );
    add(
        "maxSbpfVersion",
        &format!("{c}.enabled_sbpf_versions.end()"),
        *config.enabled_sbpf_versions.end() as u64,
    );
    // Compute budget
    add(
        "maxComputeUnitLimit",
        "MAX_COMPUTE_UNIT_LIMIT",
        eb::MAX_COMPUTE_UNIT_LIMIT.into(),
    );
    add(
        "maxComputeUnitLimit",
        "budget.compute_unit_limit",
        budget.compute_unit_limit,
    );
    add(
        "defaultInstructionComputeUnitLimit",
        "DEFAULT_INSTRUCTION_COMPUTE_UNIT_LIMIT",
        eb::DEFAULT_INSTRUCTION_COMPUTE_UNIT_LIMIT.into(),
    );
    let depth = budget.max_instruction_stack_depth as u64;
    add(
        "maxInstructionStackDepth",
        "budget.max_instruction_stack_depth",
        depth,
    );
    add(
        "maxCpiDepth",
        "budget.max_instruction_stack_depth - 1",
        depth - 1,
    );
    add(
        "maxInstructionTraceLength",
        "budget.max_instruction_trace_length",
        budget.max_instruction_trace_length as u64,
    );
    add(
        "maxInstructionTraceLength",
        "solana_transaction_context::MAX_INSTRUCTION_TRACE_LENGTH",
        solana_transaction_context::MAX_INSTRUCTION_TRACE_LENGTH as u64,
    );
    add(
        "sha256MaxSlices",
        "budget.sha256_max_slices",
        budget.sha256_max_slices,
    );
    // Heap
    add(
        "defaultHeapSize",
        "budget.heap_size",
        budget.heap_size.into(),
    );
    add(
        "defaultHeapSize",
        "solana_program_entrypoint::HEAP_LENGTH",
        solana_program_entrypoint::HEAP_LENGTH as u64,
    );
    add(
        "minHeapFrameBytes",
        "MIN_HEAP_FRAME_BYTES",
        eb::MIN_HEAP_FRAME_BYTES.into(),
    );
    add(
        "maxHeapFrameBytes",
        "MAX_HEAP_FRAME_BYTES",
        eb::MAX_HEAP_FRAME_BYTES.into(),
    );
    add("heapPageSize", "calculate_heap_cost", heap_page_size());
    // Log
    add(
        "logMessagesBytesLimit",
        "LogCollector::default().bytes_limit",
        log.bytes_limit.map_or(0, |l| l as u64),
    );
    // Accounts and instructions
    use solana_transaction_context as txc;
    add(
        "maxAccountsPerInstruction",
        "txc::MAX_ACCOUNTS_PER_INSTRUCTION",
        txc::MAX_ACCOUNTS_PER_INSTRUCTION as u64,
    );
    add(
        "maxAccountsPerTransaction",
        "txc::MAX_ACCOUNTS_PER_TRANSACTION",
        txc::MAX_ACCOUNTS_PER_TRANSACTION as u64,
    );
    add(
        "maxInstructionDataLen",
        "txc::MAX_INSTRUCTION_DATA_LEN",
        txc::MAX_INSTRUCTION_DATA_LEN as u64,
    );
    add(
        "maxAccountDataLen",
        "txc::MAX_ACCOUNT_DATA_LEN",
        txc::MAX_ACCOUNT_DATA_LEN,
    );
    add(
        "maxPermittedDataLength",
        "solana_system_interface::MAX_PERMITTED_DATA_LENGTH",
        solana_system_interface::MAX_PERMITTED_DATA_LENGTH,
    );
    add(
        "maxPermittedDataIncrease",
        "solana_account_info::MAX_PERMITTED_DATA_INCREASE",
        solana_account_info::MAX_PERMITTED_DATA_INCREASE as u64,
    );
    add(
        "maxPermittedDataIncrease",
        "solana_program_entrypoint::MAX_PERMITTED_DATA_INCREASE",
        solana_program_entrypoint::MAX_PERMITTED_DATA_INCREASE as u64,
    );
    add(
        "maxAccountDataGrowthPerInstruction",
        "txc::MAX_ACCOUNT_DATA_GROWTH_PER_INSTRUCTION",
        txc::MAX_ACCOUNT_DATA_GROWTH_PER_INSTRUCTION as u64,
    );
    add(
        "maxAccountDataGrowth",
        "txc::MAX_ACCOUNT_DATA_GROWTH_PER_TRANSACTION",
        txc::MAX_ACCOUNT_DATA_GROWTH_PER_TRANSACTION as u64,
    );
    add(
        "maxPermittedAccountsDataAllocationsPerTransaction",
        "solana_system_interface::MAX_PERMITTED_ACCOUNTS_DATA_ALLOCATIONS_PER_TRANSACTION",
        solana_system_interface::MAX_PERMITTED_ACCOUNTS_DATA_ALLOCATIONS_PER_TRANSACTION as u64,
    );
    // Program input
    add(
        "bpfAlignOfU128",
        "solana_program_entrypoint::BPF_ALIGN_OF_U128",
        solana_program_entrypoint::BPF_ALIGN_OF_U128 as u64,
    );
    add(
        "nonDupMarker",
        "solana_program_entrypoint::NON_DUP_MARKER",
        solana_program_entrypoint::NON_DUP_MARKER.into(),
    );
    add(
        "serAccountHeaderLen",
        "serialize_parameters: vm_data_addr - vm_addr",
        ser_header,
    );
    add(
        "serDupAccountLen",
        "serialize_parameters: a duplicate's bytes",
        ser_dup,
    );
    // Cross-program invocation
    let src = "solana-program-runtime src/cpi.rs";
    add(
        "maxSigners",
        &format!("{src} MAX_SIGNERS"),
        rt_cpi("MAX_SIGNERS")?,
    );
    add(
        "maxCpiAccountInfos",
        &format!("{src} MAX_CPI_ACCOUNT_INFOS"),
        rt_cpi("MAX_CPI_ACCOUNT_INFOS")?,
    );
    add(
        "accountInfoByteSize",
        &format!("{src} ACCOUNT_INFO_BYTE_SIZE"),
        rt_cpi("ACCOUNT_INFO_BYTE_SIZE")?,
    );
    add(
        "accountMetaSize",
        "size_of::<solana_instruction::AccountMeta>()",
        std::mem::size_of::<solana_instruction::AccountMeta>() as u64,
    );
    add(
        "maxReturnData",
        "solana_cpi::MAX_RETURN_DATA",
        solana_cpi::MAX_RETURN_DATA as u64,
    );
    add(
        "maxSeeds",
        "solana_pubkey::MAX_SEEDS",
        solana_pubkey::MAX_SEEDS as u64,
    );
    add(
        "maxSeedLen",
        "solana_pubkey::MAX_SEED_LEN",
        solana_pubkey::MAX_SEED_LEN as u64,
    );
    // Curve syscall limits
    add(
        "blsMaxPairs",
        "solana-bls12-381-syscall MAX_PAIRING_LENGTH",
        private_const(
            "solana-bls12-381-syscall",
            "src/pairing.rs",
            "MAX_PAIRING_LENGTH",
        )?,
    );
    add(
        "blsMaxPairs",
        "bls12_381_pairing_map: the most identity pairs accepted",
        bls_max_pairs(),
    );
    add(
        "poseidonMaxInputs",
        "solana_poseidon::hashv: the most inputs accepted",
        poseidon_max_inputs(),
    );
    // Big-integer modular exponentiation
    use solana_big_mod_exp as bme;
    add(
        "bigModExpMaxBytes",
        "BIG_MOD_EXP_MAX_BYTES",
        bme::BIG_MOD_EXP_MAX_BYTES,
    );
    add(
        "bigModExpMinExponentLength",
        "BIG_MOD_EXP_MIN_EXPONENT_LENGTH",
        bme::BIG_MOD_EXP_MIN_EXPONENT_LENGTH,
    );
    add(
        "bigModExpModReductionComplexityFactor",
        "BIG_MOD_EXP_MOD_REDUCTION_COMPLEXITY_FACTOR",
        bme::BIG_MOD_EXP_MOD_REDUCTION_COMPLEXITY_FACTOR,
    );
    add(
        "bigModExpBaseCost",
        "BIG_MOD_EXP_BASE_CU",
        bme::BIG_MOD_EXP_BASE_CU,
    );
    add(
        "bigModExpCostDivisor",
        "BIG_MOD_EXP_CU_DIVISOR",
        bme::BIG_MOD_EXP_CU_DIVISOR,
    );
    // Costs
    let costs: [(&'static str, &str, u64); 50] = [
        (
            "syscallBaseCost",
            "syscall_base_cost",
            cost.syscall_base_cost,
        ),
        ("memOpBaseCost", "mem_op_base_cost", cost.mem_op_base_cost),
        (
            "cpiBytesPerUnit",
            "cpi_bytes_per_unit",
            cost.cpi_bytes_per_unit,
        ),
        ("sysvarBaseCost", "sysvar_base_cost", cost.sysvar_base_cost),
        ("log64Units", "log_64_units", cost.log_64_units),
        ("logPubkeyUnits", "log_pubkey_units", cost.log_pubkey_units),
        (
            "createProgramAddressUnits",
            "create_program_address_units",
            cost.create_program_address_units,
        ),
        ("invokeUnits", "invoke_units", cost.invoke_units),
        (
            "invokeUnits",
            "DEFAULT_INVOCATION_COST",
            eb::DEFAULT_INVOCATION_COST,
        ),
        ("sha256BaseCost", "sha256_base_cost", cost.sha256_base_cost),
        ("sha256ByteCost", "sha256_byte_cost", cost.sha256_byte_cost),
        ("heapPageCost", "heap_cost", cost.heap_cost),
        ("heapPageCost", "DEFAULT_HEAP_COST", eb::DEFAULT_HEAP_COST),
        (
            "getRemainingComputeUnitsCost",
            "get_remaining_compute_units_cost",
            cost.get_remaining_compute_units_cost,
        ),
        (
            "secp256k1RecoverCost",
            "secp256k1_recover_cost",
            cost.secp256k1_recover_cost,
        ),
        (
            "edwardsValidateCost",
            "curve25519_edwards_validate_point_cost",
            cost.curve25519_edwards_validate_point_cost,
        ),
        (
            "edwardsAddCost",
            "curve25519_edwards_add_cost",
            cost.curve25519_edwards_add_cost,
        ),
        (
            "edwardsSubCost",
            "curve25519_edwards_subtract_cost",
            cost.curve25519_edwards_subtract_cost,
        ),
        (
            "edwardsMulCost",
            "curve25519_edwards_multiply_cost",
            cost.curve25519_edwards_multiply_cost,
        ),
        (
            "edwardsMsmBaseCost",
            "curve25519_edwards_msm_base_cost",
            cost.curve25519_edwards_msm_base_cost,
        ),
        (
            "edwardsMsmIncrementalCost",
            "curve25519_edwards_msm_incremental_cost",
            cost.curve25519_edwards_msm_incremental_cost,
        ),
        (
            "ristrettoValidateCost",
            "curve25519_ristretto_validate_point_cost",
            cost.curve25519_ristretto_validate_point_cost,
        ),
        (
            "ristrettoAddCost",
            "curve25519_ristretto_add_cost",
            cost.curve25519_ristretto_add_cost,
        ),
        (
            "ristrettoSubCost",
            "curve25519_ristretto_subtract_cost",
            cost.curve25519_ristretto_subtract_cost,
        ),
        (
            "ristrettoMulCost",
            "curve25519_ristretto_multiply_cost",
            cost.curve25519_ristretto_multiply_cost,
        ),
        (
            "ristrettoMsmBaseCost",
            "curve25519_ristretto_msm_base_cost",
            cost.curve25519_ristretto_msm_base_cost,
        ),
        (
            "ristrettoMsmIncrementalCost",
            "curve25519_ristretto_msm_incremental_cost",
            cost.curve25519_ristretto_msm_incremental_cost,
        ),
        (
            "bn254G1AddCost",
            "alt_bn128_g1_addition_cost",
            cost.alt_bn128_g1_addition_cost,
        ),
        (
            "bn254G2AddCost",
            "alt_bn128_g2_addition_cost",
            cost.alt_bn128_g2_addition_cost,
        ),
        (
            "bn254G1MulCost",
            "alt_bn128_g1_multiplication_cost",
            cost.alt_bn128_g1_multiplication_cost,
        ),
        (
            "bn254G2MulCost",
            "alt_bn128_g2_multiplication_cost",
            cost.alt_bn128_g2_multiplication_cost,
        ),
        (
            "bn254PairingFirstCost",
            "alt_bn128_pairing_one_pair_cost_first",
            cost.alt_bn128_pairing_one_pair_cost_first,
        ),
        (
            "bn254PairingOtherCost",
            "alt_bn128_pairing_one_pair_cost_other",
            cost.alt_bn128_pairing_one_pair_cost_other,
        ),
        (
            "bn254G1CompressCost",
            "alt_bn128_g1_compress",
            cost.alt_bn128_g1_compress,
        ),
        (
            "bn254G1DecompressCost",
            "alt_bn128_g1_decompress",
            cost.alt_bn128_g1_decompress,
        ),
        (
            "bn254G2CompressCost",
            "alt_bn128_g2_compress",
            cost.alt_bn128_g2_compress,
        ),
        (
            "bn254G2DecompressCost",
            "alt_bn128_g2_decompress",
            cost.alt_bn128_g2_decompress,
        ),
        (
            "bigModExpBaseCost",
            "big_modular_exponentiation_base_cost",
            cost.big_modular_exponentiation_base_cost,
        ),
        (
            "bigModExpCostDivisor",
            "big_modular_exponentiation_cost_divisor",
            cost.big_modular_exponentiation_cost_divisor,
        ),
        (
            "poseidonCostA",
            "poseidon_cost_coefficient_a",
            cost.poseidon_cost_coefficient_a,
        ),
        (
            "poseidonCostC",
            "poseidon_cost_coefficient_c",
            cost.poseidon_cost_coefficient_c,
        ),
        (
            "blsG1AddCost",
            "bls12_381_g1_add_cost",
            cost.bls12_381_g1_add_cost,
        ),
        (
            "blsG2AddCost",
            "bls12_381_g2_add_cost",
            cost.bls12_381_g2_add_cost,
        ),
        (
            "blsG1SubCost",
            "bls12_381_g1_subtract_cost",
            cost.bls12_381_g1_subtract_cost,
        ),
        (
            "blsG2SubCost",
            "bls12_381_g2_subtract_cost",
            cost.bls12_381_g2_subtract_cost,
        ),
        (
            "blsG1MulCost",
            "bls12_381_g1_multiply_cost",
            cost.bls12_381_g1_multiply_cost,
        ),
        (
            "blsG2MulCost",
            "bls12_381_g2_multiply_cost",
            cost.bls12_381_g2_multiply_cost,
        ),
        (
            "blsG1DecompressCost",
            "bls12_381_g1_decompress_cost",
            cost.bls12_381_g1_decompress_cost,
        ),
        (
            "blsG2DecompressCost",
            "bls12_381_g2_decompress_cost",
            cost.bls12_381_g2_decompress_cost,
        ),
        (
            "blsG1ValidateCost",
            "bls12_381_g1_validate_cost",
            cost.bls12_381_g1_validate_cost,
        ),
    ];
    for (name, field, v) in costs {
        let src = if field.chars().all(|c| c.is_ascii_uppercase() || c == '_') {
            format!("execution_budget::{field}")
        } else {
            format!("SVMTransactionExecutionCost::default().{field}")
        };
        add(name, &src, v);
    }
    let d = "SVMTransactionExecutionCost::default()";
    add(
        "blsG2ValidateCost",
        &format!("{d}.bls12_381_g2_validate_cost"),
        cost.bls12_381_g2_validate_cost,
    );
    add(
        "blsOnePairCost",
        &format!("{d}.bls12_381_one_pair_cost"),
        cost.bls12_381_one_pair_cost,
    );
    add(
        "blsAdditionalPairCost",
        &format!("{d}.bls12_381_additional_pair_cost"),
        cost.bls12_381_additional_pair_cost,
    );
    Ok(m)
}

/// The model's table (`{"constants": true}`).
pub fn model(sbpf_run: &Path) -> Result<BTreeMap<String, u64>, String> {
    let mut model = Model::spawn(sbpf_run)?;
    let v = model.request(&json!({ "constants": true }))?;
    let obj = v["constants"]
        .as_object()
        .ok_or("sbpf-run: no `constants` object")?;
    obj.iter()
        .map(|(k, v)| {
            v.as_u64()
                .map(|n| (k.clone(), n))
                .ok_or_else(|| format!("constant {k}: {v} is not a u64"))
        })
        .collect()
}

/// Compare: the problems found (empty when the model follows the VM).
pub fn compare(
    declared: &[String],
    model: &BTreeMap<String, u64>,
    reference: &Reference,
) -> Vec<String> {
    let mut problems = Vec::new();
    let declared_set: BTreeSet<&str> = declared.iter().map(|s| s.as_str()).collect();
    for name in declared {
        match model.get(name) {
            None => problems.push(format!(
                "{name}: defined in Sbpf/Constants.lean but missing from Sbpf.Constants.table"
            )),
            Some(&v) => match reference.get(name.as_str()) {
                None => problems.push(format!(
                    "{name} = {v}: unchecked (no Rust source in conformance/src/constants.rs)"
                )),
                Some(srcs) => {
                    for (src, r) in srcs {
                        if *r != v {
                            problems.push(format!("{name}: model {v}, {src} = {r}"));
                        }
                    }
                }
            },
        }
    }
    for name in model.keys() {
        if !declared_set.contains(name.as_str()) {
            problems.push(format!(
                "{name}: in Sbpf.Constants.table but not a `def` of Sbpf/Constants.lean"
            ));
        }
    }
    for name in reference.keys() {
        if !declared_set.contains(name) {
            problems.push(format!(
                "{name}: has a Rust source but no constant in Sbpf/Constants.lean"
            ));
        }
    }
    problems
}

/// The whole check: `Ok(number of constants)` or the problems, one per line.
pub fn check(sbpf_run: &Path) -> Result<usize, String> {
    let path = constants_path();
    let src = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let declared = declared(&src);
    let model = model(sbpf_run)?;
    let reference = reference()?;
    let problems = compare(&declared, &model, &reference);
    if problems.is_empty() {
        Ok(declared.len())
    } else {
        Err(problems.join("\n"))
    }
}

/// Run `check` and print its line; returns whether it passed.
pub fn report(sbpf_run: &Path) -> bool {
    match check(sbpf_run) {
        Ok(n) => {
            println!(
                "constants: {n} constants of Sbpf/Constants.lean equal the VM's and the runtime's"
            );
            true
        }
        Err(e) => {
            println!("constants: MISMATCH\n  {}", e.replace('\n', "\n  "));
            false
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The model's constants against the crates (needs `lake build sbpf-run`).
    #[test]
    fn constants_follow_the_vm() {
        let sbpf_run = crate::default_sbpf_run();
        assert!(
            sbpf_run.is_file(),
            "no model at {} (run `lake build sbpf-run`)",
            sbpf_run.display()
        );
        if let Err(e) = check(&sbpf_run) {
            panic!("constants:\n{e}");
        }
    }

    #[test]
    fn compare_reports_every_kind_of_problem() {
        let declared = vec!["a".to_string(), "b".to_string(), "c".to_string()];
        let model: BTreeMap<String, u64> = [
            ("a".to_string(), 1),
            ("b".to_string(), 2),
            ("x".to_string(), 0),
        ]
        .into();
        let mut reference = Reference::new();
        reference.insert("a", vec![("A".into(), 1)]);
        reference.insert("c", vec![("C".into(), 3)]);
        reference.insert("y", vec![("Y".into(), 4)]);
        let p = compare(&declared, &model, &reference);
        // b unchecked, c missing from the table, x not declared, y without constant
        assert_eq!(p.len(), 4, "{p:#?}");
        reference.insert("b", vec![("B".into(), 5)]);
        let p = compare(&declared, &model, &reference);
        assert!(p.iter().any(|l| l == "b: model 2, B = 5"), "{p:#?}");
    }
}
