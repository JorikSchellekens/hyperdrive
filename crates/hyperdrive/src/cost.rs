//! Starknet L2 gas of a call, from the resources the local runner measured.
//!
//! Constants are those of Starknet v0.14.5: `blockifier_versioned_constants_0_14_5.json`
//! in starkware-libs/sequencer (`os_constants.step_gas_cost`, `builtin_gas_costs`,
//! `os_resources.execute_syscalls`, `archival_data_gas_costs`, and the limits
//! `execute_max_sierra_gas` and `gateway.max_contract_bytecode_size`).
//!
//! What the model covers: the contract's own steps and builtins (measured),
//! the Starknet OS's fixed work per syscall (from the table, by syscall
//! count), and calldata and event data. What it leaves out: the account's
//! `__validate__` and fee transfer (the same for any contract, native or
//! compiled), and L1 data gas for state diffs, which is a separate resource
//! reported as storage writes (an upper bound on the felts that change).
//! A keccak syscall is charged one round (inputs up to 135 bytes, as in
//! mapping slots); longer inputs cost more, so keccak is a lower bound.

use hd_cairo::Usage;

pub const STARKNET_VERSION: &str = "0.14.5";
/// L2 gas per Cairo step.
pub const STEP_GAS: u64 = 100;
/// The most L2 gas one transaction's execution may use.
pub const MAX_EXECUTE_GAS: u64 = 1_110_000_000;
/// The most felts of CASM bytecode a class may have (the other declare
/// limits: hd_cairo::declare_limits).
pub const MAX_BYTECODE_FELTS: usize = hd_cairo::declare_limits::CASM_FELTS.max;
/// L2 gas per felt of calldata or event data (event keys count twice).
pub const DATA_FELT_GAS: u64 = 5_120;

/// L2 gas of one builtin instance.
pub fn builtin_gas(name: &str) -> u64 {
    match name.trim_end_matches("_builtin") {
        "range_check" => 70,
        "range_check96" => 56,
        "keccak" => 136_189,
        "pedersen" => 4_050,
        "bitwise" => 583,
        "ec_op" | "ecop" => 4_085,
        "poseidon" => 491,
        "add_mod" => 230,
        "mul_mod" => 604,
        "ecdsa" => 10_561,
        _ => 0,
    }
}

/// The Starknet OS's work for one syscall: (steps, [(builtin, count)]),
/// generated from `os_resources.execute_syscalls` (Deploy: its constant part).
fn syscall_os(name: &str) -> (u64, &'static [(&'static str, u64)]) {
    match name {
        "CallContract" => (901, &[("range_check", 18)]),
        "DelegateCall" => (713, &[("range_check", 19)]),
        "DelegateL1Handler" => (692, &[("range_check", 15)]),
        "Deploy" => (1173, &[("pedersen", 7), ("range_check", 21)]),
        "EmitEvent" => (47, &[("range_check", 1)]),
        "GetBlockHash" => (106, &[("range_check", 3)]),
        "GetBlockNumber" => (40, &[]),
        "GetBlockTimestamp" => (38, &[]),
        "GetCallerAddress" => (125, &[("range_check", 2)]),
        "GetClassHashAt" => (75, &[("range_check", 1)]),
        "GetContractAddress" => (125, &[("range_check", 2)]),
        "GetExecutionInfo" => (111, &[("range_check", 2)]),
        "GetSequencerAddress" => (34, &[]),
        "GetTxInfo" => (125, &[("range_check", 2)]),
        "GetTxSignature" => (44, &[]),
        // The call plus one round (KeccakRound).
        "Keccak" => (323, &[("bitwise", 6), ("keccak", 1), ("range_check", 45)]),
        "LibraryCall" => (874, &[("range_check", 18)]),
        "LibraryCallL1Handler" => (659, &[("range_check", 15)]),
        "ReplaceClass" => (92, &[("range_check", 1)]),
        "Secp256k1Add" => (400, &[("range_check", 29)]),
        "Secp256k1GetPointFromX" => (384, &[("range_check", 30)]),
        "Secp256k1GetXy" => (197, &[("range_check", 11)]),
        "Secp256k1Mul" => (76495, &[("range_check", 7045)]),
        "Secp256k1New" => (445, &[("range_check", 35)]),
        "Secp256r1Add" => (585, &[("range_check", 57)]),
        "Secp256r1GetPointFromX" => (503, &[("range_check", 44)]),
        "Secp256r1GetXy" => (199, &[("range_check", 11)]),
        "Secp256r1Mul" => (125336, &[("range_check", 13961)]),
        "Secp256r1New" => (564, &[("range_check", 49)]),
        "Sha256ProcessBlock" => (1854, &[("bitwise", 1115), ("range_check", 65)]),
        "Sha512ProcessBlock" => (4737, &[("bitwise", 3320), ("range_check", 65)]),
        "StorageRead" => (240, &[("range_check", 1)]),
        "StorageWrite" => (599, &[("range_check", 1)]),
        _ => (0, &[]),
    }
}

/// L2 gas of one call, split into what it is spent on.
#[derive(Debug, Clone, Default)]
pub struct Gas {
    /// Contract code: steps and builtins.
    pub code: u64,
    /// Starknet OS work for the syscalls.
    pub os: u64,
    /// Calldata and event data.
    pub data: u64,
}

impl Gas {
    pub fn total(&self) -> u64 {
        self.code + self.os + self.data
    }
}

pub fn gas(u: &Usage, calldata_felts: usize, event_keys: usize, event_data: usize) -> Gas {
    let code = u.steps as u64 * STEP_GAS + u.builtins.iter().map(|(k, n)| builtin_gas(k) * *n as u64).sum::<u64>();
    let os = u
        .syscalls
        .iter()
        .map(|(name, n)| {
            let (steps, builtins) = syscall_os(name);
            *n as u64 * (steps * STEP_GAS + builtins.iter().map(|(b, k)| builtin_gas(b) * k).sum::<u64>())
        })
        .sum();
    let data = (calldata_felts as u64 + 2 * event_keys as u64 + event_data as u64) * DATA_FELT_GAS;
    Gas { code, os, data }
}
