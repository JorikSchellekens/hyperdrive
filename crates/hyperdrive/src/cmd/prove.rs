//! `hyperdrive prove`: check the Lean proof of the lowering and, given a
//! contract, write a certificate of what is proved for it and under which
//! hypotheses.
//!
//! The Lean sources (proofs/) are embedded in the binary and built with the
//! user's `lake` in `~/.hyperdrive/proofs/<hash>/`, so the check runs from
//! any installed hyperdrive and always matches the lowering it ships with.

use std::fmt::Write as _;
use std::path::Path;
use std::process::Command;
use std::time::Instant;

use anyhow::{Context, Result, bail};
use sha2::{Digest, Sha256};

use crate::pipeline;
use crate::project::Options;
use crate::ui;

const SOURCES: &[(&str, &str)] = &[
    ("lean-toolchain", include_str!("../../../../proofs/lean-toolchain")),
    ("lakefile.toml", include_str!("../../../../proofs/lakefile.toml")),
    ("Hyperdrive.lean", include_str!("../../../../proofs/Hyperdrive.lean")),
    ("Hyperdrive/Syntax.lean", include_str!("../../../../proofs/Hyperdrive/Syntax.lean")),
    ("Hyperdrive/Semantics.lean", include_str!("../../../../proofs/Hyperdrive/Semantics.lean")),
    ("Hyperdrive/Lower.lean", include_str!("../../../../proofs/Hyperdrive/Lower.lean")),
    ("Hyperdrive/Correct.lean", include_str!("../../../../proofs/Hyperdrive/Correct.lean")),
    ("Hyperdrive/Functions.lean", include_str!("../../../../proofs/Hyperdrive/Functions.lean")),
    ("Hyperdrive/Word.lean", include_str!("../../../../proofs/Hyperdrive/Word.lean")),
    ("Hyperdrive/Memory.lean", include_str!("../../../../proofs/Hyperdrive/Memory.lean")),
    ("Hyperdrive/Keccak.lean", include_str!("../../../../proofs/Hyperdrive/Keccak.lean")),
    ("Hyperdrive/Storage.lean", include_str!("../../../../proofs/Hyperdrive/Storage.lean")),
    ("Hyperdrive/Boundary.lean", include_str!("../../../../proofs/Hyperdrive/Boundary.lean")),
    ("Hyperdrive/Registry.lean", include_str!("../../../../proofs/Hyperdrive/Registry.lean")),
    ("Hyperdrive/Create.lean", include_str!("../../../../proofs/Hyperdrive/Create.lean")),
    ("Hyperdrive/TloadProbe.lean", include_str!("../../../../proofs/Hyperdrive/TloadProbe.lean")),
    ("Hyperdrive/Clones.lean", include_str!("../../../../proofs/Hyperdrive/Clones.lean")),
    ("Hyperdrive/StoredCode.lean", include_str!("../../../../proofs/Hyperdrive/StoredCode.lean")),
    ("Hyperdrive/Frames.lean", include_str!("../../../../proofs/Hyperdrive/Frames.lean")),
    ("Hyperdrive/Passes.lean", include_str!("../../../../proofs/Hyperdrive/Passes.lean")),
    ("Hyperdrive/Slots.lean", include_str!("../../../../proofs/Hyperdrive/Slots.lean")),
    ("Hyperdrive/AbiBuf.lean", include_str!("../../../../proofs/Hyperdrive/AbiBuf.lean")),
    ("Hyperdrive/AbiCodec.lean", include_str!("../../../../proofs/Hyperdrive/AbiCodec.lean")),
    ("Hyperdrive/AbiDecode.lean", include_str!("../../../../proofs/Hyperdrive/AbiDecode.lean")),
    ("Hyperdrive/Value.lean", include_str!("../../../../proofs/Hyperdrive/Value.lean")),
    ("Hyperdrive/Env.lean", include_str!("../../../../proofs/Hyperdrive/Env.lean")),
    ("Hyperdrive/AbiFast.lean", include_str!("../../../../proofs/Hyperdrive/AbiFast.lean")),
    ("Hyperdrive/Precompiles/Modexp.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/Modexp.lean")),
    ("Hyperdrive/Precompiles/Blake2f.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/Blake2f.lean")),
    ("Hyperdrive/Precompiles/Ripemd.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/Ripemd.lean")),
    ("Hyperdrive/Precompiles/Prime.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/Prime.lean")),
    ("Hyperdrive/Precompiles/PrimeCerts.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/PrimeCerts.lean")),
    ("Hyperdrive/Precompiles/Bn254.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/Bn254.lean")),
    ("Hyperdrive/Precompiles/Guards.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/Guards.lean")),
    ("Hyperdrive/Precompiles/Wrappers.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/Wrappers.lean")),
    ("Hyperdrive/Precompiles/Circuit.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/Circuit.lean")),
    ("Hyperdrive/Precompiles/CircuitRef.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/CircuitRef.lean")),
    ("Hyperdrive/Precompiles/Tower.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/Tower.lean")),
    ("Hyperdrive/Precompiles/Circuits/Bn254.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/Circuits/Bn254.lean")),
    ("Hyperdrive/Precompiles/Circuits/Bls.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/Circuits/Bls.lean")),
    ("Hyperdrive/Precompiles/Circuits/Ecdsa.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/Circuits/Ecdsa.lean")),
    ("Hyperdrive/Precompiles/BnRef.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/BnRef.lean")),
    ("Hyperdrive/Precompiles/BnTower.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/BnTower.lean")),
    ("Hyperdrive/Precompiles/BlsRef.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/BlsRef.lean")),
    ("Hyperdrive/Precompiles/BlsTower.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/BlsTower.lean")),
    ("Hyperdrive/Precompiles/EcdsaCurve.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/EcdsaCurve.lean")),
    ("Hyperdrive/Ring.lean", include_str!("../../../../proofs/Hyperdrive/Ring.lean")),
    ("Hyperdrive/Precompiles/Field.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/Field.lean")),
    ("Hyperdrive/Precompiles/Twist.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/Twist.lean")),
    ("Hyperdrive/Precompiles/F12Ring.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/F12Ring.lean")),
    ("Hyperdrive/Precompiles/FinalFrob.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/FinalFrob.lean")),
    ("Hyperdrive/Precompiles/BnFinal.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/BnFinal.lean")),
    ("Hyperdrive/Precompiles/BlsFinal.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/BlsFinal.lean")),
    ("Hyperdrive/Precompiles/BlsMapRef.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/BlsMapRef.lean")),
    ("Hyperdrive/Precompiles/BlsMapField.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/BlsMapField.lean")),
    ("Hyperdrive/Precompiles/BlsMap.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/BlsMap.lean")),
    ("Hyperdrive/Precompiles/BlsMapDriver.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/BlsMapDriver.lean")),
    ("Hyperdrive/Precompiles/MillerCore.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/MillerCore.lean")),
    ("Hyperdrive/Precompiles/BnMiller.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/BnMiller.lean")),
    ("Hyperdrive/Precompiles/BlsMiller.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/BlsMiller.lean")),
    ("Hyperdrive/Precompiles/MillerAlg.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/MillerAlg.lean")),
    ("Hyperdrive/Precompiles/MillerTwist.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/MillerTwist.lean")),
    ("Hyperdrive/Precompiles/MillerBnRef.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/MillerBnRef.lean")),
    ("Hyperdrive/Precompiles/MillerBlsRef.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/MillerBlsRef.lean")),
    ("Hyperdrive/Precompiles/MillerFp12.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/MillerFp12.lean")),
    ("Hyperdrive/Precompiles/MillerFinal.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/MillerFinal.lean")),
    ("MillerDiff.lean", include_str!("../../../../proofs/MillerDiff.lean")),
    ("Hyperdrive/Precompiles/FinalComp.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/FinalComp.lean")),
    ("FinalDiff.lean", include_str!("../../../../proofs/FinalDiff.lean")),
    ("Hyperdrive/Precompiles/EcGroup.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/EcGroup.lean")),
    ("Hyperdrive/Precompiles/EcAssoc.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/EcAssoc.lean")),
    ("Hyperdrive/Precompiles/EcScalar.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/EcScalar.lean")),
    ("Hyperdrive/Precompiles/EcStraus.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/EcStraus.lean")),
    ("Hyperdrive/Precompiles/EcOrder.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/EcOrder.lean")),
    ("Hyperdrive/Precompiles/EcModule.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/EcModule.lean")),
    ("Hyperdrive/Precompiles/BlsG2.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/BlsG2.lean")),
    ("Hyperdrive/Precompiles/EcCount.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/EcCount.lean")),
    ("Hyperdrive/Precompiles/GroupPrimes.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/GroupPrimes.lean")),
    ("Hyperdrive/Precompiles/BlsE2Order.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/BlsE2Order.lean")),
    ("Hyperdrive/Precompiles/G2Subgroup.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/G2Subgroup.lean")),
    ("Hyperdrive/Precompiles/ProvedMode.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/ProvedMode.lean")),
    ("Hyperdrive/Precompiles/SubgroupOrder.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/SubgroupOrder.lean")),
    ("Hyperdrive/Precompiles/BnE2Order.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/BnE2Order.lean")),
    ("Hyperdrive/Precompiles/G1Order.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/G1Order.lean")),
    ("Hyperdrive/Precompiles/G2Smul.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/G2Smul.lean")),
    ("Hyperdrive/Precompiles/G1Smul.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/G1Smul.lean")),
    ("Hyperdrive/Precompiles/KzgEval.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/KzgEval.lean")),
    ("Hyperdrive/Precompiles/BlsMillerOk.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/BlsMillerOk.lean")),
    ("Hyperdrive/Precompiles/F12Norm.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/F12Norm.lean")),
    ("Hyperdrive/Precompiles/BlsEasyOk.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/BlsEasyOk.lean")),
    ("Hyperdrive/Precompiles/BnMillerOk.lean", include_str!("../../../../proofs/Hyperdrive/Precompiles/BnMillerOk.lean")),
    ("Hyperdrive/Surface.lean", include_str!("../../../../proofs/Hyperdrive/Surface.lean")),
    ("Hyperdrive/Printer.lean", include_str!("../../../../proofs/Hyperdrive/Printer.lean")),
    ("Hyperdrive/PrinterProof.lean", include_str!("../../../../proofs/Hyperdrive/PrinterProof.lean")),
    ("Hyperdrive/PrinterCond.lean", include_str!("../../../../proofs/Hyperdrive/PrinterCond.lean")),
    ("Hyperdrive/PrinterCorrect.lean", include_str!("../../../../proofs/Hyperdrive/PrinterCorrect.lean")),
    ("Hyperdrive/PrinterMain.lean", include_str!("../../../../proofs/Hyperdrive/PrinterMain.lean")),
    ("Hyperdrive/PrinterSim.lean", include_str!("../../../../proofs/Hyperdrive/PrinterSim.lean")),
    ("Hyperdrive/PrinterLower.lean", include_str!("../../../../proofs/Hyperdrive/PrinterLower.lean")),
    ("Hyperdrive/PrinterQ.lean", include_str!("../../../../proofs/Hyperdrive/PrinterQ.lean")),
    ("Hyperdrive/PrinterProgram.lean", include_str!("../../../../proofs/Hyperdrive/PrinterProgram.lean")),
    ("Hyperdrive/Render.lean", include_str!("../../../../proofs/Hyperdrive/Render.lean")),
    ("Diff.lean", include_str!("../../../../proofs/Diff.lean")),
    ("Hyperdrive/LibCall.lean", include_str!("../../../../proofs/Hyperdrive/LibCall.lean")),
    ("Hyperdrive/SplitSel.lean", include_str!("../../../../proofs/Hyperdrive/SplitSel.lean")),
    ("Hyperdrive/Split.lean", include_str!("../../../../proofs/Hyperdrive/Split.lean")),
    ("Hyperdrive/Outline.lean", include_str!("../../../../proofs/Hyperdrive/Outline.lean")),
    ("Hyperdrive/OutlineRt.lean", include_str!("../../../../proofs/Hyperdrive/OutlineRt.lean")),
    ("Hyperdrive/OutlineEnv.lean", include_str!("../../../../proofs/Hyperdrive/OutlineEnv.lean")),
    ("Hyperdrive/Link.lean", include_str!("../../../../proofs/Hyperdrive/Link.lean")),
    ("Hyperdrive/Pipeline/Sim.lean", include_str!("../../../../proofs/Hyperdrive/Pipeline/Sim.lean")),
    ("Hyperdrive/Pipeline/Fix.lean", include_str!("../../../../proofs/Hyperdrive/Pipeline/Fix.lean")),
    ("Hyperdrive/Pipeline/Fold.lean", include_str!("../../../../proofs/Hyperdrive/Pipeline/Fold.lean")),
    ("Hyperdrive/Pipeline/Halts.lean", include_str!("../../../../proofs/Hyperdrive/Pipeline/Halts.lean")),
    ("Hyperdrive/Pipeline/Cond.lean", include_str!("../../../../proofs/Hyperdrive/Pipeline/Cond.lean")),
    ("Hyperdrive/Pipeline/Scratch.lean", include_str!("../../../../proofs/Hyperdrive/Pipeline/Scratch.lean")),
    ("Hyperdrive/Pipeline/MemFwd.lean", include_str!("../../../../proofs/Hyperdrive/Pipeline/MemFwd.lean")),
    ("Hyperdrive/Pipeline/WF.lean", include_str!("../../../../proofs/Hyperdrive/Pipeline/WF.lean")),
    ("Hyperdrive/Pipeline/Passes.lean", include_str!("../../../../proofs/Hyperdrive/Pipeline/Passes.lean")),
    ("Hyperdrive/Pipeline/DataProp.lean", include_str!("../../../../proofs/Hyperdrive/Pipeline/DataProp.lean")),
    ("Hyperdrive/Pipeline/Builtins.lean", include_str!("../../../../proofs/Hyperdrive/Pipeline/Builtins.lean")),
];

/// The theorems the certificate rests on, with a one-line reading.
pub const THEOREMS: &[(&str, &str)] = &[
    (
        "lower_correct",
        "every Yul statement execution is matched by its Cairo-Core lowering: same final state, corresponding outcome (normal, break, continue, leave, halt)",
    ),
    (
        "call_correct",
        "a lowered function returns what the Yul function returns, or halts the same way",
    ),
    (
        "program_correct",
        "for a whole program of user functions over any builtin semantics, Yul executions are simulated by the lowered program at every call depth",
    ),
    ("WordProof.sub_eq", "runtime `sub` is the EVM's subtraction mod 2^256"),
    (
        "WordProof.not_eq",
        "runtime `not` (complementing both 128-bit halves) is the EVM's bitwise not",
    ),
    (
        "WordProof.slt_eq",
        "runtime `slt` (sign bits from the high half) is the EVM's signed less-than",
    ),
    (
        "WordProof.sdiv_eq",
        "runtime `sdiv` is the EVM's signed division, truncating, with -2^255 / -1 = -2^255",
    ),
    (
        "WordProof.smod_eq",
        "runtime `smod` is the EVM's signed remainder (sign of the dividend)",
    ),
    ("WordProof.exp_eq", "runtime `exp` (square and multiply) is x^y mod 2^256"),
    ("WordProof.addmod_eq", "runtime `addmod` (without overflow) is (x + y) mod n"),
    ("WordProof.shl_eq", "runtime `shl` (on the 128-bit halves) is the EVM's shift left"),
    (
        "WordProof.shr_eq",
        "runtime `shr` (on the 128-bit halves) is the EVM's logical shift right",
    ),
    (
        "WordProof.sar_eq",
        "runtime `sar` (via complements) is the EVM's arithmetic shift right (floor division)",
    ),
    ("WordProof.byte_eq", "runtime `byte` is the EVM's byte extraction"),
    (
        "WordProof.signextend_eq",
        "runtime `signextend` (bit masks) reads the low 8(i+1) bits as a signed number",
    ),
    (
        "MemoryProof.load_eq",
        "runtime `mload` over 16-byte chunks reads the EVM's 32 bytes, at aligned and unaligned offsets",
    ),
    (
        "MemoryProof.store_eq",
        "after runtime `mstore`, every memory byte is the EVM's: the 32 written, all others unchanged",
    ),
    (
        "MemoryProof.storeByte_eq",
        "runtime `mstore8` / single-byte stores change exactly the addressed byte",
    ),
    (
        "MemoryProof.copy_eq",
        "runtime `copy_from_bytes` (calldatacopy, codecopy, returndatacopy, mcopy), head bytes, whole-chunk windows at any source alignment and tail bytes, writes the source bytes (zero past its end) and nothing else",
    ),
    (
        "MemoryProof.read_eq",
        "runtime memory `read` (return, revert, keccak256, mcopy) builds the bytes memory[p..p+n] chunk by chunk, zero past n",
    ),
    (
        "KeccakProof.keccak_input_eq",
        "runtime `keccak256` packs exactly memory[p..p+n], in order, into the keccak syscall's little-endian u64 words (byte-reversed 16-byte chunks)",
    ),
    (
        "KeccakProof.input_u64",
        "every packed keccak input word fits in a u64, and the last partial word in its byte count",
    ),
    ("KeccakProof.digest_eq", "the digest's byte reversal yields the EVM's big-endian word"),
    (
        "PassesProof.fold_call",
        "constant folding: a pure builtin applied to literals evaluates exactly like the literal of its value",
    ),
    (
        "PassesProof.mload_mstore",
        "memory forwarding: mload(o) right after mstore(o, v) returns v",
    ),
    (
        "PassesProof.mload_frame",
        "memory forwarding: a write that leaves bytes [o, o + 32) alone does not change mload(o)",
    ),
    (
        "KeccakProof.cache_eq",
        "runtime `keccak256`'s per-frame digest cache returns the digest of the current input and stays sound, given an injective cache key",
    ),
    (
        "StorageProof.write_eq",
        "runtime `sstore`/`tstore` (one felt per word below 2^251, a tag and two felts above) update exactly one EVM word, given injective slot addresses",
    ),
    (
        "StorageProof.decode_encode",
        "`read_slot` decodes what `write_slot` encoded, for every 256-bit word",
    ),
    ("StorageProof.fresh", "fresh Starknet storage reads as the EVM's all-zero storage"),
    (
        "StorageProof.fresh_wf",
        "fresh Starknet storage is well formed (felts below P, every tag followed by a u128)",
    ),
    (
        "StorageProof.write_wf",
        "every stored felt is below P and `write_slot` keeps storage well formed, so `sload`'s u128 conversion never fails",
    ),
    (
        "BoundaryProof.decode_eq",
        "calldata, return data, revert data and event data decode to exactly the sender's bytes, zero past their length",
    ),
    (
        "BoundaryProof.topic_eq",
        "event topics split into (high, low) felts recombine exactly",
    ),
    (
        "MemoryProof.pow2_128_eq",
        "the runtime's `pow2_128` (a constant table) is 2^s for every s < 128",
    ),
    (
        "RegistryProof.register_ok",
        "`register` and `claim` keep the alias registry consistent: every alias resolves back to its address",
    ),
    ("RegistryProof.link_ok", "`link` keeps the alias registry consistent"),
    ("RegistryProof.alias_injective", "two registered addresses never share an alias"),
    (
        "RegistryProof.register_with_ok",
        "`register_with` in every address mode keeps the registry consistent, and the low-bits index points at contracts with those low bits",
    ),
    (
        "RegistryProof.resolve_accounts_mode",
        "with claims ignored, a registered contract resolves back from its alias, and an account (claimed or not) from its low 160 bits",
    ),
    (
        "RegistryProof.resolve_starknet_mode",
        "with contract_aliases = \"starknet\", every registered contract resolves back from the low 160 bits of its address",
    ),
    (
        "RegistryProof.resolve_registered",
        "resolving the alias of a registered contract or account gives it back (msg.sender, address(this))",
    ),
    (
        "RegistryProof.resolveTx_eq",
        "the transaction-account rule of resolve changes nothing for other aliases or for accounts below 2^160",
    ),
    (
        "RegistryProof.resolve_tx_account",
        "the transaction's account resolves back from the alias the contract sees for it, at any size, in every address mode (A-ALIAS for its low bits)",
    ),
    (
        "RegistryProof.resolve_tx_default",
        "by default, the transaction's account resolves back from msg.sender at any size, claimed or not (A-ALIAS for its low bits)",
    ),
    (
        "RegistryProof.adapter_sound",
        "an adapter's address argument is the alias's registered address, a contract with its low bits, the transaction's account, or a deployed contract at its number; otherwise the call reverts",
    ),
    (
        "RegistryProof.payee_sound",
        "value sent to an address without code goes only to the alias's registered address, a contract with its low bits, the transaction's account, or a deployed contract at its number; otherwise the payment fails",
    ),
    (
        "RegistryProof.register_account_ok",
        "`register_account` keeps the accounts index sound (an entry is an account with those low 160 bits) and disjoint from aliases and contracts' low bits",
    ),
    (
        "RegistryProof.register_with_acfree",
        "a contract's registration, with its guards, leaves registered accounts' low 160 bits free",
    ),
    ("RegistryProof.claim_acfree", "`claim` leaves registered accounts' low 160 bits free"),
    ("RegistryProof.link_acfree", "`link`, with its guards, leaves registered accounts' low 160 bits free"),
    (
        "RegistryProof.resolve_registered_account",
        "an account that registered its low 160 bits resolves back from them at any size, in every address mode, for every transaction",
    ),
    (
        "RegistryProof.adapter_registered_account",
        "a native token behind an adapter reaches an account that registered its low 160 bits, whoever sends the transaction",
    ),
    (
        "RegistryProof.payee_registered_account",
        "value reaches an account that registered its low 160 bits, at any size, whoever sends the transaction",
    ),
    (
        "RegistryProof.payee_tx",
        "value reaches the transaction's account from its alias, at any size (A-ALIAS for its low bits)",
    ),
    (
        "RegistryProof.adapter_tx",
        "a native token behind an adapter reaches the transaction's account from its alias, at any size (A-ALIAS for its low bits)",
    ),
    (
        "RegistryProof.adapter_registered",
        "a native token behind an adapter reaches a registered contract from its alias",
    ),
    (
        "CreateProof.create_rlp",
        "the CREATE preimage is the Yellow Paper's RLP([sender, nonce]) for every 64-bit nonce",
    ),
    (
        "CreateProof.create2_layout",
        "the CREATE2 preimage is EIP-1014's 0xff ++ sender ++ salt ++ inithash",
    ),
    (
        "CreateProof.BE_minimal",
        "nonces are encoded big-endian without leading zeros, as RLP requires",
    ),
    (
        "CreateProof.create_nonce",
        "a CREATE advances the creator's EVM nonce by one whether the constructor succeeds or reverts, with the EVM's address and return data",
    ),
    (
        "CreateProof.init_twice",
        "the deferred Solidity constructor (`__hd_init`) runs at most once",
    ),
    (
        "TloadProbeProof.probe_init",
        "Seaport's TLOAD probe init code 0x6002601e613d5c3d52f3 returns the runtime code 0x3d5c (RETURNDATASIZE TLOAD)",
    ),
    (
        "TloadProbeProof.probe_runtime",
        "with transient storage, the probe's runtime code stops with no output and changes nothing: what the shared class HdTloadProbe does (a shim outside the lowering)",
    ),
    (
        "TloadProbeProof.probe_runtime_no_tload",
        "without TLOAD the probe's runtime code halts exceptionally, which is what Seaport's probe detects",
    ),
    (
        "TloadProbeProof.known_init_exact",
        "rt::create::known_init accepts exactly the probe's 10 bytes; any other raw init code still reverts",
    ),
    (
        "ClonesProof.init_returns_oz_form",
        "OpenZeppelin Clones' EIP-1167 init code (3d60 L 80600a3d3981f3) returns the L bytes after it, zero padded as CODECOPY does, whatever follows",
    ),
    (
        "ClonesProof.init_returns_solady_form",
        "Solady LibClone's init code (60 L 3d8160093d39f3, also 0xSplits v2's) returns the L bytes after it",
    ),
    (
        "ClonesProof.init_returns_push0_form",
        "Solady LibClone `clone_PUSH0`'s init code (60 L 5f8160095f39f3) returns the L bytes after it",
    ),
    (
        "ClonesProof.init_returns_args_form",
        "the PUSH2 init code (61 LLLL 3d81600a3d39f3: OpenZeppelin `cloneWithImmutableArgs`, Solady `clone(impl, args)`, wighawag ClonesWithImmutableArgs) returns the LLLL bytes after it",
    ),
    (
        "ClonesProof.init_returns_meta",
        "the EIP-3448 MetaProxy init code (600b380380600b3d393df3) returns everything after it",
    ),
    (
        "ClonesProof.init_1967",
        "Solady's ERC-1967 proxy init code stores the implementation in the ERC-1967 slot and returns the 61-byte runtime",
    ),
    (
        "ClonesProof.runtime_forwards_oz",
        "the EIP-1167 runtime makes exactly one call, a DELEGATECALL of the implementation with the whole calldata, then returns its return data or reverts with it: what the shared class HdClone does (a shim outside the lowering)",
    ),
    (
        "ClonesProof.runtime_forwards_solady",
        "Solady's 44-byte clone runtime forwards in the same way",
    ),
    (
        "ClonesProof.runtime_forwards_push0",
        "Solady's PUSH0 clone runtime forwards in the same way",
    ),
    (
        "ClonesProof.runtime_forwards_splits",
        "0xSplits v2's clone runtime forwards nonempty calldata in the same way",
    ),
    (
        "ClonesProof.runtime_receive_splits",
        "with empty calldata 0xSplits v2's clone runtime makes no call and emits one LOG1 with its topic and the call value",
    ),
    (
        "ClonesProof.runtime_forwards_cwia",
        "wighawag ClonesWithImmutableArgs' runtime forwards the calldata followed by its E immutable bytes and the 2-byte length",
    ),
    (
        "ClonesProof.runtime_forwards_meta",
        "the EIP-3448 runtime forwards the calldata followed by all the metadata after it",
    ),
    (
        "ClonesProof.runtime_forwards_1967",
        "Solady's ERC-1967 proxy runtime forwards to the address in the ERC-1967 slot of the executing storage",
    ),
    (
        "ClonesProof.initForm_sound",
        "every init form rt::create::clone_of reads returns the runtime code at the offset and length it reads",
    ),
    (
        "ClonesProof.runtimeForm_sound",
        "every runtime form rt::create::runtime_form reads behaves as HdClone runs the record: forward the calldata and suffix, or emit the receive event",
    ),
    (
        "ClonesProof.clone_of_sound",
        "every init code rt::create::clone_of accepts returns the runtime code it records (and an ERC-1967 proxy's stores the implementation), and that runtime behaves as HdClone runs it",
    ),
    (
        "ClonesProof.clone_of_complete",
        "rt::create::clone_of accepts the init code of OpenZeppelin, Solady, 0xSplits v2 (with its 15 trailing bytes), ClonesWithImmutableArgs, EIP-3448, ERC-6551 and Solady ERC-1967 clones, for every implementation address, topic and args",
    ),
    (
        "StoredCodeProof.init_returns_deployer",
        "Balancer v2's CodeDeployer init code (602038038060206000396000f3 fe*19) returns the bytes after it",
    ),
    (
        "StoredCodeProof.clone_of_d_sound",
        "every init code rt::create::clone_of accepts, CodeDeployer's included, returns the code it records, and HdClone runs that code as a proxy or, for code data, stops at once exactly when the code is empty or starts with STOP",
    ),
    (
        "StoredCodeProof.clone_of_d_complete",
        "with the CodeDeployer form in front, rt::create::clone_of still accepts every library proxy init code it accepted before",
    ),
    (
        "StoredCodeProof.stored_of_sound",
        "rt::create::stored_of matches init code only as a recorded creation code followed by the rest (A-KECCAK), so create deploys that contract's class with the rest as constructor arguments",
    ),
    (
        "StoredCodeProof.stored_of_complete",
        "rt::create::stored_of matches every recorded creation code followed by any bytes",
    ),
    (
        "FramesProof.call_outcome",
        "a callee's return, revert or halt reaches the caller as the EVM's success flag and return data, byte for byte",
    ),
    (
        "FramesProof.rollback",
        "a failed call leaves the world as the EVM does, under Starknet's inner-call revert",
    ),
    (
        "FramesProof.value_call",
        "a call with value moves exactly the EVM's balances and leaves no token approval behind",
    ),
    (
        "SlotsProof.slot_hashing_preserves_storage",
        "the slot hashing pass (keccak256 mapping slots renamed to Poseidon slots) reads and leaves the same storage words, given separated hash regions on both sides (A-SLOT-HASH)",
    ),
    (
        "SlotsProof.poseidon_small_consts",
        "Poseidon slots (at or above 2^255) never meet a constant slot below 2^255",
    ),
    (
        "AbiProof.put_spec",
        "typed ABI `put`: the buffer gains exactly the n big-endian bytes of v, and its u128 chunks never overflow",
    ),
    ("AbiProof.put_u256_spec", "typed ABI `put_u256` appends the 32-byte big-endian word"),
    (
        "AbiProof.put_i128_spec",
        "typed ABI `put_i128` appends the value sign-extended to 256 bits (two's complement)",
    ),
    (
        "AbiProof.put_bytes_n_spec",
        "typed ABI `put_bytes_n` appends a bytesN left-aligned in its word, zero padded",
    ),
    (
        "AbiProof.put_byte_array_spec",
        "typed ABI `put_byte_array` (bytes, string) appends the length word, the bytes of the ByteArray and zeros to a multiple of 32",
    ),
    ("AbiProof.append_spec", "typed ABI `append` concatenates two buffers"),
    (
        "AbiProof.finish_eq",
        "typed ABI `finish` writes `[len, chunks...]` of the buffer's bytes, the wire format `__evm_call` reads",
    ),
    (
        "AbiProof.chunks_byteOf",
        "the wire chunks read as memory chunks give back exactly the bytes, zero past their end",
    ),
    (
        "AbiProof.encode_ok",
        "the codec's `encode`, walking the Rust generator's type descriptor, consumes exactly the Serde felts of a well-formed value of any supported type and appends exactly its Solidity ABI encoding (heads, offsets, tails)",
    ),
    (
        "AbiProof.typed_calldata_eq",
        "a typed entry point's calldata is the selector followed by the Solidity ABI encoding of its arguments, for uintN, intN, bool, address in every mode, bytesN, bytes, string, T[], T[k] and structs, nested",
    ),
    (
        "AbiProof.typed_ctor_args_eq",
        "the typed constructor passes exactly the Solidity ABI encoding of its arguments",
    ),
    (
        "AbiProof.decode_ok",
        "the codec's `decode`, walking the type descriptor, reads the Solidity ABI encoding of a well-formed result value of any supported type back into exactly its Serde felts (addresses as 160-bit EthAddress)",
    ),
    (
        "AbiProof.typed_result_eq",
        "a typed entry point returns exactly the Serde felts of the results solc encoded, for every supported result type",
    ),
    (
        "ValueProof.no_token",
        "without a value token every balance is 0 and every value transfer fails, the EVM in a world without balances",
    ),
    (
        "ValueProof.receive_eq",
        "`__evm_call_value`'s entry hook pulls exactly the approved value from the caller and uses up the approval",
    ),
    (
        "ValueProof.call_value_eq",
        "a call with value ends as the EVM's in every branch (static halt, insufficient balance, known account without code, callee returns or fails with rollback): same success flag and balances, no approval left behind, under H-ERC20",
    ),
    (
        "ValueProof.value_native_halts",
        "value sent to a precompile or a native link halts the frame instead of moving tokens wrongly",
    ),
    (
        "ValueProof.value_unknown_fails",
        "value sent to an address with no known Starknet account fails the call (or halts a static frame) and moves nothing, instead of paying the alias's number",
    ),
    (
        "ValueProof.selfdestruct_unknown",
        "selfdestruct to a beneficiary with no known Starknet account moves nothing",
    ),
    (
        "ValueProof.create_value_eq",
        "`new C{value: v}` (escrow in the registry, payout on registration, refund in `create_failed`) moves exactly the EVM's balances and leaves no escrow behind",
    ),
    (
        "ValueProof.selfdestruct_eq",
        "selfdestruct moves exactly the EIP-6780 balances (whole balance to a contract or known account, nothing to itself, halts in a static frame)",
    ),
    (
        "EnvProof.calldataload_eq",
        "runtime `calldataload` reads the EVM's 32 calldata bytes, zero past the end, at every offset",
    ),
    (
        "EnvProof.calldatacopy_eq",
        "`calldatacopy` and `codecopy` (clamped source offset) write calldata[f + d], zero past the end, at [t, t + s) and nothing else",
    ),
    (
        "EnvProof.returndatacopy_halts",
        "`returndatacopy` halts exactly when f + s exceeds the returndata size (EIP-211)",
    ),
    (
        "EnvProof.returndatacopy_eq",
        "an in-range `returndatacopy` copies returndata[f..f+s] exactly",
    ),
    (
        "EnvProof.expand_eq",
        "msize after any access is 32 times the Yellow Paper's active words",
    ),
    (
        "EnvProof.frame_reads",
        "calldatasize, returndatasize, codesize, callvalue, memoryguard, datasize/dataoffset and gas return the documented frame values",
    ),
    (
        "EnvProof.dispatch_eq",
        "`dispatch_value` (w.high / 2^96) is shr(224, calldataload(0))",
    ),
    (
        "EnvProof.selector_eq",
        "the adapter's selector is the big-endian value of the first four calldata bytes",
    ),
    (
        "EnvProof.argOk_eq",
        "adapters revert exactly where solc's decoder does: argument past calldata, uintN at or above 2^N, address at or above 2^160",
    ),
    (
        "EnvProof.alias_of_mode_eq",
        "the codec's `alias_of_mode` maps an address exactly as the contract's own `alias_of_at` does, in all four address modes, and the type descriptor carries the mode intact",
    ),
    (
        "EnvProof.aliasOfAt_eq",
        "with a registry, `alias_of_at` is Registry.lean's `aliasWith` in every mode, so the resolve-back theorems apply to it",
    ),
    (
        "EnvProof.caller_lookup_eq",
        "`caller()` is the alias of the caller, or of the transaction's account behind a Universal Deployer; the registry-free shortcut agrees under A-TX-ACCOUNT",
    ),
    (
        "EnvProof.origin_eq",
        "`origin()`'s shortcut for the transaction's account agrees with `alias_of_at` under A-TX-ACCOUNT",
    ),
    (
        "EnvProof.caller_cache",
        "the per-frame caller cache returns what a fresh lookup does; its empty marker is never an alias",
    ),
    (
        "EnvProof.blockhash_eq",
        "blockhash is the EVM's BLOCKHASH except that the 9 most recent blocks read 0 (HD0153)",
    ),
    (
        "EnvProof.tload_eq",
        "tload after any sequence of tstores across transactions is EIP-1153's value (0 at each transaction's start), given distinct per-transaction namespaces",
    ),
    (
        "EnvProof.loadimmutable_eq",
        "loadimmutable reads the immutables of the running code, the code owner's in a delegatecall frame",
    ),
    (
        "EnvProof.log_keys",
        "logN's keys are 2N felts from which the N topics are recovered in order",
    ),
    ("EnvProof.keys_u128", "every log key felt is a u128"),
    ("EnvProof.target_eq", "the call target is the low 160 bits of the address word"),
    (
        "EnvProof.callee_static",
        "the callee's static flag is the EVM's: STATICCALL sets it, CALL and DELEGATECALL inherit it",
    ),
    (
        "EnvProof.delegatecall_ok",
        "delegated code sees the delegating frame's value, static flag and code owner, and the entry flag is cleared afterwards whether it returned or failed",
    ),
    (
        "EnvProof.entry_unarmed",
        "a direct external call of `__evm_delegatecall` without the armed flag panics, so msg.value cannot be forged",
    ),
    (
        "AbiProof.fast_calldata_eq",
        "the static fast path (`__hd_fast`): `fast_calldata`, with the head and packed ops the Rust generator emits (`fast_ops`, `fast_desc`), writes the selector and the Solidity ABI encoding of the arguments, for every static signature it accepts",
    ),
    (
        "AbiProof.fast_decode_eq",
        "the static fast path's `fast_decode` reads solc's encoding of static results back into exactly their Serde felts",
    ),
    (
        "AbiProof.fast_eq_codec",
        "on a static signature the fast path's calldata is the codec's (`typed_calldata`)",
    ),
    (
        "AbiProof.unpack_pack",
        "HdAbi's `unpack` recovers exactly the descriptor `tuple_desc` packed (LEB128, 31 bytes per felt)",
    ),
    (
        "PrecompileProof.Modexp.modexp_eq",
        "precompile 0x05 modexp is EIP-198: B^E mod M (0 when M = 0) as len(M) bytes, for length words below 2^32, moduli of at most 32 bytes and offsets below 2^32 (otherwise the runtime panics)",
    ),
    (
        "PrecompileProof.Modexp.addmod_eq",
        "modexp's u256 `addmod` (overflowing add, then wrapping subtract) is (a + b) mod m",
    ),
    (
        "PrecompileProof.Blake2f.blake2f_eq",
        "precompile 0x09 blake2f is EIP-152: it fails exactly when the input is not 213 bytes or the final flag is above 1, and otherwise returns RFC 7693's F(h, m, t, f) with the input's round count",
    ),
    ("PrecompileProof.Blake2f.rotr_eq", "blake2f's rotation is the 64-bit right rotation"),
    ("PrecompileProof.Blake2f.G_eq", "blake2f's G is RFC 7693's mixing function G"),
    (
        "PrecompileProof.Blake2f.loop_eq",
        "blake2f's rounds loop is the RFC's loop with schedule SIGMA[i mod 10]",
    ),
    (
        "PrecompileProof.Ripemd.ripemd160_eq",
        "precompile 0x03 ripemd160 is RIPEMD-160 (padding, little-endian words, both 80-step lines, final combination), output as 12 zero bytes then the digest",
    ),
    ("PrecompileProof.Ripemd.rol_eq", "ripemd160's rotation is the 32-bit left rotation"),
    (
        "PrecompileProof.Ripemd.padded_eq",
        "ripemd160's padding is MD-style: 0x80, zeros to 56 mod 64, the bit length as a little-endian u64",
    ),
    (
        "PrecompileProof.Bn254.ecAdd_eq",
        "precompile 0x06 ecAdd fails exactly on invalid points and otherwise returns the affine group law (identity, inverse, tangent and chord rules)",
    ),
    (
        "PrecompileProof.Prime.pocklington",
        "Pocklington's criterion: a^(n-1) = 1 mod n and gcd(a^((n-1)/q) - 1, n) = 1 for the prime factors q of a factor F of n - 1 with F^2 > n make n prime",
    ),
    (
        "PrecompileProof.Prime.bn254_p_prime",
        "the bn254 base field modulus p is prime (Pocklington certificate, checked by the kernel)",
    ),
    (
        "PrecompileProof.Prime.bn254_r_prime",
        "the bn254 group order r is prime (Pocklington certificate, checked by the kernel)",
    ),
    (
        "PrecompileProof.Prime.bls12_p_prime",
        "the bls12-381 base field modulus p is prime (Pocklington certificate, checked by the kernel)",
    ),
    (
        "PrecompileProof.Prime.secp256k1_p_prime",
        "the secp256k1 base field modulus p is prime (Pocklington certificate, checked by the kernel)",
    ),
    (
        "PrecompileProof.Prime.secp256r1_p_prime",
        "the secp256r1 base field modulus p is prime (Pocklington certificate, checked by the kernel)",
    ),
    (
        "PrecompileProof.BnTower.mul12_eq",
        "bn254 pairing circuit `mul12` (transcribed from rt/pairing.cairo) is the product of Fp12 = Fp2[w]/(w^6 - (9 + u)), Fp2 = Fp[u]/(u^2 + 1)",
    ),
    ("PrecompileProof.BnTower.conj12_eq", "bn254 `conj12` is w -> -w on Fp12"),
    (
        "PrecompileProof.BnTower.frob12_eq",
        "bn254 `frob12` maps c_i w^i to conj(c_i) gamma_i w^i",
    ),
    (
        "PrecompileProof.BnTower.gamma_eq",
        "bn254 Frobenius constants: gamma_i = (9 + u)^(i (p - 1)/6) for i = 1..5",
    ),
    ("PrecompileProof.BnTower.b2_eq", "bn254 twist constant: b2 (9 + u) = 3"),
    (
        "PrecompileProof.BnTower.g2_curve_eq",
        "bn254 `g2_curve` computes y^2 - x^3 - b2 over Fp2",
    ),
    (
        "PrecompileProof.BnTower.miller_prep_eq",
        "bn254 `miller_prep` returns 1/y and -x/y when y is nonzero",
    ),
    (
        "PrecompileProof.BnTower.g1_dbl_eq",
        "bn254 `g1_dbl` is the affine tangent rule (slope l with l 2y = 3x^2) when it does not panic",
    ),
    (
        "PrecompileProof.BnTower.g1_add_eq",
        "bn254 `g1_add` is the affine chord rule (slope l with l (x2 - x1) = y2 - y1) when it does not panic",
    ),
    (
        "PrecompileProof.BnTower.g1_dbl4_comp",
        "bn254 `g1_dbl4` is four `g1_dbl` steps and succeeds exactly when each does",
    ),
    (
        "PrecompileProof.BnTower.miller_dbl_eq",
        "bn254 Miller doubling step: T doubles by the tangent rule over Fp2 and f becomes f times the tangent line at P (1 + l pb w + (l x_T - y_T) pa w^3)",
    ),
    (
        "PrecompileProof.BnTower.miller_dbl_sq_eq",
        "bn254 Miller doubling step with squaring: f becomes f^2 times the tangent line",
    ),
    (
        "PrecompileProof.BnTower.miller_add_eq",
        "bn254 Miller addition step: T + Q by the chord rule over Fp2 and f times the chord line",
    ),
    (
        "PrecompileProof.BnTower.g1_dbl_on_curve",
        "bn254 `g1_dbl` maps points of y^2 = x^3 + 3 to points of the curve",
    ),
    (
        "PrecompileProof.BnTower.g1_add_on_curve",
        "bn254 `g1_add` maps two points of y^2 = x^3 + 3 to a point of the curve",
    ),
    (
        "PrecompileProof.BlsTower.mul12_eq",
        "bls12-381 `mul12` (transcribed from rt/bls.cairo) is the product of Fp12 = Fp2[w]/(w^6 - (1 + u))",
    ),
    ("PrecompileProof.BlsTower.conj12_eq", "bls12-381 `conj12` is w -> -w on Fp12"),
    (
        "PrecompileProof.BlsTower.frob12_eq",
        "bls12-381 `frob12` maps c_i w^i to conj(c_i) gamma_i w^i",
    ),
    (
        "PrecompileProof.BlsTower.gamma_eq",
        "bls12-381 Frobenius constants: gamma_i = (1 + u)^(i (p - 1)/6) for i = 1..5",
    ),
    ("PrecompileProof.BlsTower.b2_eq", "bls12-381 twist constant: b2 = 4 (1 + u)"),
    (
        "PrecompileProof.BlsTower.g2_curve_eq",
        "bls12-381 `g2_curve` computes y^2 - x^3 - b2 over Fp2",
    ),
    (
        "PrecompileProof.BlsTower.miller_prep_eq",
        "bls12-381 `miller_prep` returns 1/y and -x/y when y is nonzero",
    ),
    (
        "PrecompileProof.BlsTower.g1_d1_eq",
        "bls12-381 `g1_d1` is the affine tangent rule on y^2 = x^3 + 4 when it succeeds",
    ),
    (
        "PrecompileProof.BlsTower.g1_d0a_eq",
        "bls12-381 `g1_d0a` is the affine chord rule when it succeeds",
    ),
    (
        "PrecompileProof.BlsTower.g1_d1_on_curve",
        "bls12-381 `g1_d1` maps points of y^2 = x^3 + 4 to points of the curve",
    ),
    (
        "PrecompileProof.BlsTower.g1_d0a_on_curve",
        "bls12-381 `g1_d0a` maps two points of y^2 = x^3 + 4 to a point of the curve",
    ),
    (
        "PrecompileProof.BlsTower.miller_dbl_eq",
        "bls12-381 Miller doubling step: T doubles by the tangent rule over Fp2 and f becomes f times the M-type tangent line at P",
    ),
    (
        "PrecompileProof.BlsTower.miller_dbl_sq_eq",
        "bls12-381 Miller doubling step with squaring: f becomes f^2 times the tangent line",
    ),
    (
        "PrecompileProof.BlsTower.miller_add_eq",
        "bls12-381 Miller addition step: T + Q by the chord rule over Fp2 and f times the chord line",
    ),
    (
        "PrecompileProof.EcdsaCurve.k1_dbl4_add2_comp",
        "secp256k1 Straus step `k1_dbl4_add2` is four tangent steps and two chord steps, and succeeds exactly when each step does (likewise `k1_dbl`, `k1_add`, `k1_dbl4`, `k1_dbl4_add`)",
    ),
    (
        "PrecompileProof.EcdsaCurve.r1_dbl4_add2_comp",
        "secp256r1 Straus step `r1_dbl4_add2` is four tangent steps (a = -3) and two chord steps, and succeeds exactly when each step does (likewise the other r1 circuits)",
    ),
    (
        "PrecompileProof.EcdsaCurve.r1_a_eq",
        "the secp256r1 circuits' curve coefficient is a = -3",
    ),
    (
        "PrecompileProof.EcdsaCurve.dbl_spec",
        "an ecdsa tangent step that succeeds has slope l with l 2y = 3x^2 + a and returns (l^2 - 2x, l (x - x3) - y)",
    ),
    (
        "PrecompileProof.EcdsaCurve.add_spec",
        "an ecdsa chord step that succeeds has slope l with l (x2 - x1) = y2 - y1 and returns (l^2 - x1 - x2, l (x1 - x3) - y1)",
    ),
    (
        "PrecompileProof.EcdsaCurve.dbl_on_curve",
        "an ecdsa tangent step maps points of y^2 = x^3 + a x + b to points of the curve",
    ),
    (
        "PrecompileProof.EcdsaCurve.add_on_curve",
        "an ecdsa chord step maps two points of y^2 = x^3 + a x + b to a point of the curve",
    ),
    (
        "PrecompileProof.Twist.tangent_closure_ring",
        "in every commutative ring the affine tangent rule maps a point of y^2 = x^3 + b to a point of the curve (ideal-membership certificate checked by a reflective ring normalizer)",
    ),
    (
        "PrecompileProof.Twist.chord_closure_ring",
        "in every commutative ring the affine chord rule maps two points of y^2 = x^3 + b with x2 - x1 invertible to a point of the curve",
    ),
    (
        "PrecompileProof.BnTwist.miller_dbl_on_twist",
        "a bn254 Miller doubling step keeps T on the twist y^2 = x^3 + 3/(9 + u)",
    ),
    (
        "PrecompileProof.BnTwist.miller_add_on_twist",
        "a bn254 Miller addition step keeps T on the twist (T and Q on the twist)",
    ),
    (
        "PrecompileProof.BlsTwist.miller_dbl_on_twist",
        "a bls12-381 Miller doubling step keeps T on the twist y^2 = x^3 + 4 (1 + u)",
    ),
    (
        "PrecompileProof.BlsTwist.miller_add_on_twist",
        "a bls12-381 Miller addition step keeps T on the twist (T and Q on the twist)",
    ),
    (
        "PrecompileProof.F12Ring.commRing",
        "F12 (Fin n) with F12.mul xi is a commutative ring (Lean.Grind.CommRing)",
    ),
    (
        "PrecompileProof.F12Ring.mul12_eq",
        "the generator's mul12 is the ring product, for any Xi whose mulxi is multiplication by X",
    ),
    (
        "PrecompileProof.F12Ring.cycSq_eq",
        "the Granger-Scott cyclotomic squaring is f^2 when sig(sig f) f = sig f",
    ),
    (
        "PrecompileProof.F12Ring.ksq_iter",
        "k Karabina compressed squarings of a cyclotomic f are the compression of f^(2^k)",
    ),
    (
        "PrecompileProof.F12Ring.kdec_compress",
        "Karabina decompression recovers a cyclotomic f when its inverse gate's argument is nonzero (n prime)",
    ),
    (
        "PrecompileProof.F12Ring.inv12_mul",
        "inv12 f times f is 1 when its inverse gate's argument is nonzero (n prime)",
    ),
    (
        "PrecompileProof.F12Ring.eq_one_of_bezout",
        "a^r = 1, a^m = 1 and m m' = 1 + b r give a = 1",
    ),
    (
        "PrecompileProof.FinalFrob.frobenius_add",
        "(a + b)^p = a^p + b^p in any commutative ring of characteristic p, p prime",
    ),
    ("PrecompileProof.FinalFrob.fermat", "a^p = a in Fin p, p prime"),
    (
        "PrecompileProof.FinalFrob.f2_pow_p",
        "x^p = conj(x) in Fp2 = Fp[u]/(u^2 + 1) when p = 3 mod 4",
    ),
    (
        "PrecompileProof.FinalFrob.frob_pow",
        "F12.frob Gamma f = f^p when Gamma_i = xi^(i (p - 1)/6) and p = 1 mod 6",
    ),
    ("PrecompileProof.FinalFrob.FrobData.pow_p6", "f^(p^6) = conj f (w -> -w) in Fp12"),
    (
        "PrecompileProof.FinalFrob.FrobData.pow_sub_one",
        "an invertible f in Fp12 has f^(p^12 - 1) = 1",
    ),
    (
        "PrecompileProof.FinalFrob.FrobData.cyc_of_pow",
        "f^(p^4 - p^2 + 1) = 1 gives the cyclotomic-subgroup equations Cyc z f",
    ),
    (
        "PrecompileProof.BnFinal.easy_ok",
        "bn254 easy fails exactly when the argument of inv12's inverse gate is zero",
    ),
    (
        "PrecompileProof.BnFinal.easy_eq",
        "bn254 easy f = f^((p^6 - 1)(p^2 + 1)) when easy is ok",
    ),
    (
        "PrecompileProof.BnFinal.P_expX",
        "on the cyclotomic subgroup, bn254 exp_x (sliding windows, transcribed 1:1) is the x-th power, x = 4965661367192848881",
    ),
    (
        "PrecompileProof.BnFinal.finalExp_eq",
        "bn254 final_exp f = f^((p^12 - 1)/r) when easy is ok",
    ),
    (
        "PrecompileProof.BnFinal.finalExp_one_iff",
        "bn254 final_exp f = 1 iff f^((p^12 - 1)/r) = 1, when easy is ok",
    ),
    (
        "PrecompileProof.BlsFinal.kdec_ok",
        "bls12-381 kdec returns None exactly when 4 g3 has norm zero",
    ),
    (
        "PrecompileProof.BlsFinal.P_cycPow",
        "on the cyclotomic subgroup, bls12-381 cyc_pow r k = r^(2^k) on both the Karabina and the fallback path",
    ),
    (
        "PrecompileProof.BlsFinal.P_expX",
        "on the cyclotomic subgroup, bls12-381 exp_x f = f^(|x| p^6), |x| = 0xd201000000010000",
    ),
    (
        "PrecompileProof.BlsFinal.easy_eq",
        "bls12-381 easy f = f^((p^6 - 1)(p^2 + 1)) when easy is ok",
    ),
    (
        "PrecompileProof.BlsFinal.finalExp_eq",
        "bls12-381 final_exp f = f^(3 (p^12 - 1)/r) when easy is ok",
    ),
    (
        "PrecompileProof.BlsFinal.finalExp_one_iff",
        "bls12-381 final_exp f = 1 iff f^((p^12 - 1)/r) = 1, when easy is ok (gcd(3, r) = 1)",
    ),
    (
        "PrecompileProof.BlsMapRef.iso1_ref",
        "iso1 is RFC 9380 E.2's rational map, as a Horner composition of the RFC constants",
    ),
    ("PrecompileProof.BlsMapRef.iso2_ref", "iso2 is RFC 9380 E.3's rational map over Fp2"),
    (
        "PrecompileProof.BlsMapRef.fp_sqrt_ref",
        "fp_sqrt is a fixed square-and-multiply chain plus its check r^2 - v",
    ),
    ("PrecompileProof.BlsMapRef.g2_psis_ref", "g2_psis is (-psi q, psi^2 q, -psi^3 q)"),
    ("PrecompileProof.BlsMapRef.psi_ref", "psi is (conj x * c1, conj y * c2)"),
    ("PrecompileProof.Fermat.fermat", "a^(p-1) = 1 for a != 0 in Fin p, p prime"),
    (
        "PrecompileProof.BlsPoly.g1_iso_poly",
        "g'(x) y_num^2 x_den^3 = (x_num^3 + 4 x_den^3) y_den^2 as polynomials over Fp (11-isogeny)",
    ),
    (
        "PrecompileProof.BlsPoly.g2_iso_poly",
        "the same identity over Fp2 with b = 4(1+I) (3-isogeny)",
    ),
    (
        "PrecompileProof.BlsPoly.rfcPoly_eq",
        "the circuit's Horner evaluation is RFC's sum k_i x^i",
    ),
    ("PrecompileProof.BlsMap.fp_sqrt_pow", "fp_sqrt computes v^((p+1)/4)"),
    ("PrecompileProof.BlsMap.fp_sqrt_iff", "fp_sqrt's check is 0 iff v is a square (Euler)"),
    ("PrecompileProof.BlsMap.chi_z1", "Z = 11 is a non-square in Fp"),
    ("PrecompileProof.BlsMap.chi_n5", "5 = N(-(2+I)) is a non-square in Fp"),
    (
        "PrecompileProof.BlsMap.swu1_x1_eq",
        "for d != 0, swu1_x1 does not panic and is (-B/A)(1 + 1/d)",
    ),
    ("PrecompileProof.BlsMap.swu1_gx2", "g'(x2) = (Z u^2)^3 g'(x1) when tv1 != 0"),
    ("PrecompileProof.BlsMap.chi_gx0_1", "g'(B/(Z A)) is a square (RFC 9380 Z criterion 4)"),
    (
        "PrecompileProof.BlsMap.iso1_ok_iff",
        "iso1 does not panic iff both denominators are nonzero",
    ),
    ("PrecompileProof.BlsMap.iso1_on_curve", "iso1 maps E1' to E: y^2 = x^3 + 4"),
    (
        "PrecompileProof.BlsMap.swu2_x1_eq",
        "for N(d) != 0, swu2_x1 does not panic and is (-B/A)(1 + 1/d)",
    ),
    ("PrecompileProof.BlsMap.swu2_gx2", "g'(x2) = (Z u^2)^3 g'(x1) over Fp2"),
    ("PrecompileProof.BlsMap.chi_gx0_2", "N(g'(B/(Z A))) is a square"),
    (
        "PrecompileProof.BlsMap.iso2_ok_iff",
        "iso2 does not panic iff both denominators are nonzero",
    ),
    (
        "PrecompileProof.BlsMap.iso2_on_curve",
        "iso2 maps E2' to the twist y^2 = x^3 + 4(1+I)",
    ),
    (
        "PrecompileProof.BlsMap.psi_psi",
        "psi(psi(x, y)) = (c x, -y), c = 1/2^((p-1)/3) (RFC 9380 psi2)",
    ),
    ("PrecompileProof.BlsMap.psi_on_twist", "psi maps the twist to itself"),
    ("PrecompileProof.BlsMap.beta_cube", "BETA^2 + BETA + 1 = 0 and BETA != 1"),
    ("PrecompileProof.BlsMap.phi_on_curve", "phi(x, y) = (BETA x, y) maps E to E"),
    (
        "PrecompileProof.BlsMap.g1_endo_zero",
        "the G1 endomorphism check is 0 iff phi(p) = -t",
    ),
    (
        "PrecompileProof.BlsMap.g2_endo_zero",
        "the G2 endomorphism check is 0 iff psi(q) = -t",
    ),
    ("PrecompileProof.BlsMapDriver.f2Sqrt_sound", "a root returned by f2_sqrt squares to v"),
    (
        "PrecompileProof.BlsMapDriver.f2Sqrt_some_iff",
        "f2_sqrt returns Some iff v is a square in Fp2",
    ),
    (
        "PrecompileProof.BlsMapDriver.mapSwu1_spec",
        "for every u, map_g1 up to the isogeny is RFC 9380 map_to_curve_simple_swu(u), lies on E1', and swu1_x1 does not panic",
    ),
    (
        "PrecompileProof.BlsMapDriver.mapIso1_spec",
        "a Some from map_g1's isogeny step is RFC 9380 iso_map of the SWU point, on E",
    ),
    (
        "PrecompileProof.BlsMapDriver.mapIso1_none",
        "map_g1's isogeny step returns None iff a denominator vanishes",
    ),
    (
        "PrecompileProof.BlsMapDriver.mapSwu2_spec",
        "for every u, map_g2 up to the isogeny is RFC 9380 map_to_curve_simple_swu(u), lies on E2', and never unwraps None",
    ),
    (
        "PrecompileProof.BlsMapDriver.mapIso2_spec",
        "a Some from map_g2's isogeny step is RFC 9380 iso_map, on the twist",
    ),
    (
        "PrecompileProof.BlsMapDriver.mapIso2_none",
        "map_g2's isogeny step returns None iff a denominator vanishes",
    ),
    (
        "PrecompileProof.BlsMapDriver.clearG2_rfc",
        "map_g2's tail, with group operations as parameters, is RFC 9380 G.3 clear_cofactor step for step",
    ),
    (
        "PrecompileProof.BlsMapDriver.sgn0_rep",
        "on reduced u384 limbs the Cairo sgn0 (low word of from_u384, mod 2) equals the model's sgn0 on Fp",
    ),
    (
        "PrecompileProof.BlsMapDriver.sgn0F2_rep",
        "on reduced u384 limbs the Cairo sgn0_f2 equals the model's sgn0F2 (RFC 9380 4.1, m = 2)",
    ),
    (
        "PrecompileProof.BlsMapDriver.zero_rep",
        "on reduced u384 limbs the limbwise test v == zero() holds exactly when the Fp value is 0",
    ),
    (
        "PrecompileProof.BlsMapDriver.fromU384_ok",
        "from_u384 on reduced limbs does not panic: hi fits u128 and lo fits u256",
    ),
    (
        "PrecompileProof.BlsMapDriver.read_fp_rep",
        "an input accepted by read_fp is handed to the drivers as the reduced u384 of its value",
    ),
    (
        "PrecompileProof.BlsMapDriver.rep_zero",
        "zero() is the reduced u384 of 0",
    ),
    (
        "PrecompileProof.BlsMapDriver.sign1_rep",
        "map_g1's sign choice sgn0(u) != sgn0(y) on reduced limbs is the model's",
    ),
    (
        "PrecompileProof.BlsMapDriver.sign2_rep",
        "map_g2's sign choice sgn0_f2(u) != sgn0_f2(y) on reduced limbs is the model's",
    ),
    (
        "PrecompileProof.BlsMapDriver.sgn0_unreduced",
        "a u384 holding v + p would give the opposite sgn0, so reducedness is needed",
    ),
    (
        "PrecompileProof.BlsG2.g2Add_eq",
        "bls12-381 g2_add (1:1 over the circuits) is the group law of the twist E2 for every pair of points",
    ),
    (
        "PrecompileProof.BlsG2.g2Neg_eq",
        "bls12-381 g2_neg is negation on E2",
    ),
    (
        "PrecompileProof.BlsG2.assocT",
        "the group law of the twist E2 over Fp2 is associative (E2 is nonsingular)",
    ),
    (
        "PrecompileProof.BlsG2.g2Xmul_spec",
        "bls12-381 g2_xmul returns [|x|] q when its circuits succeed",
    ),
    (
        "PrecompileProof.BlsG2.g2Mul_eq",
        "bls12-381 g2_mul q s is [s] q for s < 2^256",
    ),
    (
        "PrecompileProof.BlsG2.g2XmulAny_eq",
        "bls12-381 g2_xmul_any is [|x|] q on every point of E2",
    ),
    (
        "PrecompileProof.BlsG2.psiOpt_eq",
        "bls12-381 psi_opt is psi (x, y) -> (conj(x) c1, conj(y) c2) on E2",
    ),
    (
        "PrecompileProof.BlsG2.psiE_add",
        "psi is a group endomorphism of E2",
    ),
    (
        "PrecompileProof.BlsG2.psi4",
        "psi^4 - psi^2 + 1 = 0 on E2",
    ),
    (
        "PrecompileProof.BlsG2.clearG2_poly",
        "map_g2's cofactor clearing is RFC 9380's h(psi): [x^2 - x - 1] Q + [x - 1] psi(Q) + [2] psi^2(Q)",
    ),
    (
        "PrecompileProof.EcCount.gen2",
        "two independent points of orders n1 and n2 with 2 n1 n2 above the number of point codes generate the whole curve group",
    ),
    (
        "PrecompileProof.BlsG2.orderE2",
        "n = h2 r kills every point of E2(Fp2): E2 has at most 2 p^2 + 1 points and is spanned by P1 (order N / 299) and P2 (order 299), all checked by the kernel",
    ),
    (
        "PrecompileProof.BlsG2.psiFrob",
        "psi^2 + (|x| - 1) psi + p = 0 on E2: additive in R and zero at the two generators",
    ),
    (
        "PrecompileProof.BlsG2.clearG2_heff",
        "map_g2's cofactor clearing is [h_eff] Q",
    ),
    (
        "PrecompileProof.BlsG2.mapG2_some",
        "map_g2(u) is [h_eff] of the isogeny's point, RFC 9380's clear_cofactor",
    ),
    (
        "PrecompileProof.ProvedMode.mul_eq",
        "the double-and-add loop of g1_mul and g2_mul is [s] q (s < 2^256) over any encoding whose addition is the group law",
    ),
    (
        "PrecompileProof.ProvedMode.mulWide_eq",
        "g2_mul_wide's loop over 256-bit limbs is [n] q, n the limbs' value in base 2^256",
    ),
    (
        "PrecompileProof.BlsG2.mapG2Heff_some",
        "proved mode: map_g2_heff(u) is [h_eff] of the isogeny's point, RFC 9380's clear_cofactor, with no hypothesis",
    ),
    (
        "PrecompileProof.BlsG2.mapG2Heff_eq_mapG2",
        "map_g2_heff and map_g2 return the same point on every input",
    ),
    (
        "PrecompileProof.G1Bls.g1Add_eq",
        "bls12-381 g1_add (1:1 over the circuits) is the group law of y^2 = x^3 + 4 over Fp for every pair of points",
    ),
    (
        "PrecompileProof.G1Bls.g1Mul_eq",
        "bls12-381 g1_mul p s is [s] p for s < 2^256",
    ),
    (
        "PrecompileProof.G1Bls.inG1R_iff",
        "proved mode: bls12-381 in_g1_r(p) is true exactly when [r] p = O, the definition of G1",
    ),
    (
        "PrecompileProof.G2SubBls.inG2R_iff",
        "proved mode: bls12-381 in_g2_r(q) is true exactly when [r] q = O, the definition of G2",
    ),
    (
        "PrecompileProof.G2SubBn.g2Add_eq",
        "bn254 g2_add (1:1 over the circuits) is the group law of the twist for every pair of points",
    ),
    (
        "PrecompileProof.G2SubBn.g2Mul_eq",
        "bn254 g2_mul q s is [s] q for s < 2^256",
    ),
    (
        "PrecompileProof.G2SubBn.inSubgroupR_iff",
        "proved mode: bn254 in_subgroup_r(q) is true exactly when [r] q = O, the definition of G2",
    ),
    (
        "PrecompileProof.G2SubBls.inG2_spec",
        "bls12-381 in_g2(q), when g2_xmul succeeds, is true exactly when psi(q) = [x] q (Scott 2021)",
    ),
    (
        "PrecompileProof.G2SubBls.inG2_xmul_none",
        "bls12-381 in_g2 is false when g2_xmul fails",
    ),
    (
        "PrecompileProof.G2SubBn.assocT",
        "the group law of the bn254 twist over Fp2 is associative (the twist is nonsingular)",
    ),
    (
        "PrecompileProof.G2SubBn.g2Xmul_spec",
        "bn254 g2_xmul returns [x] q (x = 0x44e992b44a6909f1) when its circuits succeed",
    ),
    (
        "PrecompileProof.G2SubBn.psiE_add",
        "bn254 frobG2 is a group endomorphism of the twist",
    ),
    (
        "PrecompileProof.G2SubBn.inSubgroup_spec",
        "bn254 in_subgroup(q), when its circuits succeed, is true exactly when [x+1] q + psi([x] q) + psi^2([x] q) = psi^3([2x] q) (El Housni-Guillevic-Piellard 2022)",
    ),
    (
        "PrecompileProof.G2SubBn.inSubgroup_xmul_none",
        "bn254 in_subgroup is false when g2_xmul fails",
    ),
    (
        "PrecompileProof.G2SubBn.inSubgroup_check_fail",
        "bn254 in_subgroup is false when g2_check's circuit fails",
    ),
    (
        "PrecompileProof.BlsG2.psi_eig",
        "on the bls12-381 twist, psi(q) = [x] q exactly when [r] q = O: integer certificates over psiFrob, psi4 and the order of E2",
    ),
    (
        "PrecompileProof.G2SubBls.inG2_iff",
        "default mode: bls12-381 in_g2(q) is true exactly when [r] q = O, the definition of G2 (g2_xmul never fails on such q)",
    ),
    (
        "PrecompileProof.G2SubBn.inSubgroup_iff",
        "default mode: bn254 in_subgroup(q) is true exactly when [r] q = O, the definition of G2 (E2 is cyclic of order r (2p - r), checked by the kernel)",
    ),
    (
        "PrecompileProof.G1Bls.inG1_iff",
        "default mode: bls12-381 in_g1(p) is true exactly when [r] p = O, the definition of G1 (the order-r points are the multiples of the generator)",
    ),
    (
        "PrecompileProof.BlsG2.g2Smul_eq",
        "G2MSM's g2_smul(q, s) (GLS over base |x| digits, with the g2_mul fallback) is [s] q for every q with [r] q = O and every s",
    ),
    (
        "PrecompileProof.G1Bls.nibbles_spec",
        "bls12-381 nibbles(s) (both Cairo loops over the u128 halves, transcribed 1:1) is the base-16 expansion of s, most significant first, no leading zero",
    ),
    (
        "PrecompileProof.G1Bls.g1Smul_mod",
        "G1MSM's and KZG's g1_smul(p, s) (4-bit windows over the table j p, with the g1_mul fallback) is [s mod r] p for every point p of y^2 = x^3 + 4 and every s",
    ),
    (
        "PrecompileProof.G1Bls.g1Smul_eq",
        "g1_smul(p, s) is [s] p for every p with [r] p = O and every s",
    ),
    (
        "PrecompileProof.G1Bls.msm_fold",
        "G1MSM's loop body acc = g1_add(acc, g1_smul(p, s)) over records with [r] p = O (what g1_member accepts) accumulates the sum of s_i p_i",
    ),
    (
        "PrecompileProof.BlsG2.msm_fold",
        "G2MSM's loop body acc = g2_add(acc, g2_smul(q, s)) over records with [r] q = O accumulates the sum of s_i q_i",
    ),
    (
        "PrecompileProof.G1Bls.mapG1_some",
        "MAP_FP_TO_G1: map_g1(u) is [h_eff] of the isogeny's point (h_eff = 1 - x; g1_xmul plus the point, or the g1_mul fallback), RFC 9380's clear_cofactor",
    ),
    (
        "PrecompileProof.KzgProof.gG2_r",
        "KZG: the Cairo g2_gen() (from its u384 limbs) is on the twist and [r] G2 = O (kernel computation in Jacobian coordinates)",
    ),
    (
        "PrecompileProof.KzgProof.gTau_r",
        "KZG: the ceremony's [tau]G2 constant is on the twist and [r] [tau]G2 = O",
    ),
    (
        "PrecompileProof.KzgProof.g1Gen_eq",
        "KZG: the Cairo g1_gen() is the bls12-381 G1 generator",
    ),
    (
        "PrecompileProof.KzgProof.pmy_eq",
        "KZG: pmy = g1_add(C, g1_neg(g1_smul(G1, y))) is C - [y] G1",
    ),
    (
        "PrecompileProof.KzgProof.xmz_eq",
        "KZG: xmz = g2_add([tau]G2, g2_neg(g2_smul(G2, z))) is [tau]G2 - [z] G2",
    ),
    (
        "PrecompileProof.KzgProof.accepts_iff",
        "KZG point evaluation accepts exactly when the product of f_{|x|,Q}(P) over (C - [y] G1, -G2) and (W, [tau - z] G2), points at infinity dropped, to (p^12-1)/r is 1: EIP-4844's pairing equation (when miller and easy succeed)",
    ),
    (
        "PrecompileProof.KzgProof.big_rep",
        "KZG decompression: read_compressed's comparison of from_u384(y) with HALF_HI, HALF_LO is y > (p - 1)/2 on reduced limbs",
    ),
    (
        "PrecompileProof.KzgProof.decompress_none",
        "KZG decompression rejects a finite compressed point exactly when x^3 + 4 is not a square in Fp",
    ),
    (
        "PrecompileProof.KzgProof.decompress_some",
        "KZG decompression returns (x, y) on y^2 = x^3 + 4 with y > (p - 1)/2 exactly when the sign flag is set (y != 0)",
    ),
    (
        "PrecompileProof.BlsMillerOk.miller_spec",
        "the Miller driver (any curve's ops) succeeds and keeps an invariant on f when the squaring, doubling and addition steps do, for the multiples k of Q the loop reaches",
    ),
    (
        "PrecompileProof.BlsMillerOk.cairoMillerOf_ok",
        "the bls12-381 Miller loop's circuits succeed on every list of pairs with y_P != 0 and Q on the twist with [r] Q = O (no tangent is vertical and no chord meets [k] Q = Q or -Q for 1 < k < |x|)",
    ),
    (
        "PrecompileProof.F12Norm.inv12Arg_ne",
        "the argument of the Fp12 inverse gate (the norm to Fp) is nonzero for every nonzero f, when N(xi) is neither a square nor a cube and p = 1 mod 3",
    ),
    (
        "PrecompileProof.BlsEasyOk.cairoMillerOf_easy",
        "on valid pairs the bls12-381 Miller loop succeeds with a unit of Fp12, so the Fp12 inverse in easy succeeds",
    ),
    (
        "PrecompileProof.BlsEasyOk.bls_check_valid",
        "PAIRING_CHECK: for pairs with y_P != 0 and Q of order r on the twist, final_exp(miller) == 1 exactly when the product of the textbook Miller values to (p^12-1)/r is 1; no hypothesis on the circuits",
    ),
    (
        "PrecompileProof.BlsEasyOk.accepts_valid",
        "KZG point evaluation for C and W in G1 accepts exactly when EIP-4844's pairing equation holds; no hypothesis on the circuits",
    ),
    (
        "PrecompileProof.BnMillerOk.miller_spec",
        "the bn254 Miller driver (any ops) succeeds and keeps an invariant on f when the doubling, addition (digit 1), subtraction (digit -1) and Frobenius-line steps do, for the multiples k of Q the NAF of 6u+2 reaches",
    ),
    (
        "PrecompileProof.BnMillerOk.frob_step",
        "bn254: the two Frobenius lines through [6u+2] Q and pi(Q) = [p mod r] Q, then -pi^2(Q), are defined for Q of order r on the twist",
    ),
    (
        "PrecompileProof.BnMillerOk.cairoMiller_spec",
        "the bn254 Miller loop's circuits succeed on every list of pairs (q, -q, pa, pb) with q on the twist and [r] q = O (no tangent is vertical and no chord meets T = +-Q, +-pi(Q) or -pi^2(Q))",
    ),
    (
        "PrecompileProof.BnMillerOk.cairoMillerOf_easy",
        "on pairs with y_P != 0 and Q of order r the bn254 Miller loop succeeds with a unit of Fp12, so the Fp12 inverse in easy succeeds (N(9+u) = 82 is neither a square nor a cube mod p)",
    ),
    (
        "PrecompileProof.BnMillerOk.y_ne",
        "bn254: every point of y^2 = x^3 + 3 over Fp has y != 0 (-3 is not a cube mod p)",
    ),
    (
        "PrecompileProof.BnMillerOk.bn_check_valid",
        "ECPAIRING: for pairs with y_P != 0 and Q of order r on the twist, final_exp(miller) == 1 exactly when the product of the textbook Miller values (Aranha et al. Algorithm 1) to (p^12-1)/r is 1; no hypothesis on the circuits",
    ),
    (
        "PrecompileProof.BnMillerOk.bn_check_curve",
        "ECPAIRING for the pairs pairing keeps (P on y^2 = x^3 + 3, Q of order r on the twist): EIP-197's pairing equation; no hypothesis on the circuits",
    ),
    (
        "PrecompileProof.BnMiller.miller_rel",
        "the bn254 Miller driver, transcribed 1:1, maps related steps to related runs (one text, three monads)",
    ),
    (
        "PrecompileProof.BnMiller.comp_sound",
        "a computable bn254 Miller run that returns f certifies the Cairo miller: it succeeds with value f",
    ),
    (
        "PrecompileProof.BlsMiller.miller_rel",
        "the bls12-381 Miller driver maps related steps to related runs",
    ),
    (
        "PrecompileProof.BlsMiller.comp_sound",
        "a computable bls12-381 Miller run that returns f certifies the Cairo miller",
    ),
    (
        "PrecompileProof.MillerAlg.loopS_scale",
        "scaling every Miller line by c scales f by c^lineExp and leaves T unchanged",
    ),
    (
        "PrecompileProof.MillerTwist.tan_bridge",
        "untwisting maps the twist tangent step to the textbook tangent step on E",
    ),
    (
        "PrecompileProof.MillerTwist.chord_bridge",
        "untwisting maps the twist chord step to the textbook chord step on E",
    ),
    (
        "PrecompileProof.MillerBnRef.ateNaf_digits",
        "the Cairo ate_naf table is the NAF of 6u+2 after its leading one",
    ),
    (
        "PrecompileProof.MillerBnRef.miller_eq_ref",
        "bn254 Cairo miller times prod y_P^(E+2) is the product of Aranha et al. Algorithm 1 values",
    ),
    (
        "PrecompileProof.MillerBnRef.fp_killed",
        "bn254: r divides p^12-1 and p-1 divides (p^12-1)/r",
    ),
    (
        "PrecompileProof.MillerBlsRef.xBits_digits",
        "the Cairo x_bits table is the binary expansion of |x| after its leading one",
    ),
    (
        "PrecompileProof.MillerBlsRef.miller_eq_ref",
        "bls12-381 Cairo miller times prod y_P^E is the product of f_{|x|,Q}(P) w^(3E)",
    ),
    (
        "PrecompileProof.MillerBlsRef.fp4_killed",
        "bls12-381: r divides p^12-1 and p^4-1 divides (p^12-1)/r",
    ),
    (
        "PrecompileProof.MillerFp12.bn_final",
        "bn254: after ^((p^12-1)/r) the Cairo Miller value equals the product of the textbook Miller values",
    ),
    (
        "PrecompileProof.MillerFp12.bls_final",
        "bls12-381: after ^((p^12-1)/r) the Cairo Miller value equals the product of f_{|x|,Q}(P)",
    ),
    (
        "PrecompileProof.BnFinal.comp_sound",
        "a computable run of the bn254 final exponentiation (proved equal to the transcription) that returns r certifies final_exp f = r; differentially tested against the Cairo by `cargo test -p hd-cairo --test final_diff`",
    ),
    (
        "PrecompileProof.BlsFinal.comp_sound",
        "the same for the bls12-381 final exponentiation (cyc_pow's decompression and fallback paths included: `cycPowC_eq`)",
    ),
    (
        "PrecompileProof.MillerFinal.bn_check",
        "EIP-197: the Cairo final_exp(miller(pairs)) is 1 iff the product of the textbook Miller values to (p^12-1)/r is 1 (miller and easy succeed)",
    ),
    (
        "PrecompileProof.MillerFinal.bls_check",
        "EIP-2537 / KZG: the same for bls12-381 with f_{|x|,Q}(P)",
    ),
    (
        "PrecompileProof.EcGroup.add_on",
        "the affine chord-tangent law over a field maps points of y^2 = x^3 + a x + b (O included) to points of the curve",
    ),
    ("PrecompileProof.EcGroup.add_comm", "the affine chord-tangent law is commutative"),
    ("PrecompileProof.EcGroup.add_neg", "P + (-P) = O"),
    (
        "PrecompileProof.EcGroup.add_chord_of",
        "the chord by any slope l with l (x2 - x1) = y2 - y1, x1 != x2, is the group law's sum",
    ),
    (
        "PrecompileProof.EcGroup.add_dbl_of",
        "the tangent by any slope l with l 2y = 3x^2 + a, 2y != 0, is the group law's doubling",
    ),
    (
        "PrecompileProof.EcGroup.line_of_add",
        "a sum P + Q = R of affine points lies on a line y = l x + c meeting the curve at P, Q and -R (Vieta's three coefficient equations)",
    ),
    (
        "PrecompileProof.EcGroup.add_of_line",
        "conversely, on a nonsingular curve two points of such a line add to the reflection of the third",
    ),
    (
        "PrecompileProof.EcGroup.cancel",
        "on a nonsingular curve (P + Q) + (-Q) = P",
    ),
    (
        "PrecompileProof.EcGroup.neg_add",
        "on a nonsingular curve -(P + Q) = (-P) + (-Q)",
    ),
    (
        "PrecompileProof.EcGroup.assoc",
        "the affine chord-tangent law is associative on every nonsingular curve y^2 = x^3 + a x + b over a field with 2 != 0, O included",
    ),
    (
        "PrecompileProof.EcGroup.ell_of_disc",
        "2 != 0 and 4 a^3 + 27 b^2 != 0 make the curve nonsingular",
    ),
    ("PrecompileProof.EcGroup.smul_add", "on a nonsingular curve, (m + n) P = m P + n P"),
    (
        "PrecompileProof.EcScalar.Bn.g1_dbl_add",
        "the bn254 g1_dbl circuit, when it succeeds, is the group law's doubling",
    ),
    (
        "PrecompileProof.EcScalar.Bn.g1_add_add",
        "the bn254 g1_add circuit, when it succeeds, is the group law's sum",
    ),
    (
        "PrecompileProof.EcScalar.Bn.g1smul_eq",
        "ecMul's window loop g1_smul (transcribed 1:1) returns (s mod r) P when its circuits succeed",
    ),
    (
        "PrecompileProof.EcStraus.lin_add",
        "on a nonsingular curve, (u G + v Q) + (u' G + v' Q) = (u + u') G + (v + v') Q",
    ),
    (
        "PrecompileProof.EcStraus.run_eq",
        "on a nonsingular curve, the ecdsa Straus loop (transcribed 1:1) returns u1 G + u2 Q when no circuit fails, and None exactly when u1 = u2 = 0",
    ),
    (
        "PrecompileProof.EcStraus.k1_G",
        "the secp256k1 table of the Cairo runtime starts at the SEC 2 generator",
    ),
    (
        "PrecompileProof.EcStraus.k1_gt_eq",
        "the secp256k1 table of the Cairo runtime holds j G at index j - 1 (kernel-checked slope certificates)",
    ),
    (
        "PrecompileProof.EcStraus.k1_mul2_eq",
        "k1_mul2 (ecrecover) returns u1 G + u2 Q on secp256k1 when no circuit fails",
    ),
    (
        "PrecompileProof.EcStraus.r1_G",
        "the secp256r1 table of the Cairo runtime starts at the SEC 2 generator",
    ),
    (
        "PrecompileProof.EcStraus.r1_gt_eq",
        "the secp256r1 table of the Cairo runtime holds j G at index j - 1",
    ),
    (
        "PrecompileProof.EcStraus.r1_mul2_eq",
        "r1_mul2 (P256VERIFY) returns u1 G + u2 Q on secp256r1 when no circuit fails",
    ),
    (
        "PrecompileProof.EcGroup.ord_dvd",
        "for P != O with r P = O, r prime, k P = O exactly when r divides k",
    ),
    (
        "PrecompileProof.EcScalar.Bn.g1smul_ok",
        "ecMul's window loop never meets an exceptional step: for P on bn254 with r P = O every circuit of g1_smul succeeds (no inverse of zero)",
    ),
    (
        "PrecompileProof.EcScalar.Bn.g1smul_total",
        "g1_smul returns (s mod r) P for every P on bn254 with r P = O and s mod r != 0, with no condition on its circuits",
    ),
    (
        "PrecompileProof.EcStraus.k1_sel",
        "ecrecover's key is u1 G + u2 Q for every input: the Straus loop's result, or on an exceptional step (reachable, e.g. Q = G, u1 = u2 = 1) the secp256k1 syscalls' (trusted)",
    ),
    (
        "PrecompileProof.EcStraus.r1_sel",
        "P256VERIFY's sum is u1 G + u2 Q for every input, the Straus loop's or the secp256r1 syscalls'",
    ),
    (
        "PrecompileProof.Guards.ecMul_eq",
        "precompile 0x07 ecMul fails exactly on EIP-196's invalid points, returns infinity for infinity or a scalar 0 mod r, and otherwise gives the scalar circuit the point and s mod r",
    ),
    (
        "PrecompileProof.Guards.nibbles_eq",
        "ecMul's 64 windows are the base-16 digits of the scalar",
    ),
    (
        "PrecompileProof.Guards.schedule_eq",
        "ecMul's window loop computes the multiple s mod r of the point",
    ),
    (
        "PrecompileProof.Guards.schedule_steps",
        "every addition of ecMul's window loop adds d P to 16 k P with 0 < d < 16, 0 < k and 16 k + d <= s mod r < r",
    ),
    (
        "PrecompileProof.Guards.Pairing.pairing_eq",
        "precompile 0x08 ecPairing fails exactly on EIP-197's invalid inputs (length not a multiple of 192, a coordinate not below p, a G1 point off the curve, a G2 point failing the twist and subgroup test) and passes the pairs without a point at infinity, in order, to the pairing check, 1 if none",
    ),
    (
        "PrecompileProof.Guards.Kzg.kzg_pre_eq",
        "precompile 0x0a accepts exactly EIP-4844's inputs: 192 bytes, versioned hash 0x01 followed by bytes 1..31 of sha256(commitment), z and y below BLS_MODULUS",
    ),
    (
        "PrecompileProof.Guards.Kzg.compressed_eq",
        "precompile 0x0a reads the 48-byte points in the ZCash compressed format (compression flag set; infinity only with sign flag and x zero; x below p)",
    ),
    (
        "PrecompileProof.Guards.Kzg.kzg_out",
        "precompile 0x0a returns FIELD_ELEMENTS_PER_BLOB = 4096 and BLS_MODULUS",
    ),
    (
        "PrecompileProof.Guards.Bls.read_fp_eq",
        "EIP-2537 field elements: a 64-byte element is accepted exactly when its value is below p",
    ),
    (
        "PrecompileProof.Guards.Bls.to_u384_eq",
        "the conversion of a field element to the circuits' four 96-bit limbs never panics and keeps the value",
    ),
    (
        "PrecompileProof.Guards.Bls.from_u384_eq",
        "the conversion back from 96-bit limbs inverts it",
    ),
    (
        "PrecompileProof.Guards.Bls.push_fp_eq",
        "EIP-2537 outputs write a field element as 64 bytes big-endian, top 16 bytes zero",
    ),
    (
        "PrecompileProof.Guards.Bls.lengths_eq",
        "precompiles 0x0b..0x11 accept exactly EIP-2537's input lengths (MSM and pairing: k >= 1 records)",
    ),
    (
        "PrecompileProof.Guards.Bls.records_eq",
        "the EIP-2537 MSM and pairing loops fail exactly when a record is rejected and otherwise fold the records in input order",
    ),
    (
        "PrecompileProof.Bn254.point_eq",
        "bn254 `point` accepts exactly EIP-196's valid points",
    ),
    ("PrecompileProof.Bn254.sub_eq", "bn254 field subtraction is subtraction mod p"),
    (
        "PrecompileProof.Wrappers.route_eq",
        "the runtime's precompile set is the Osaka EVM's (0x01..0x11, 0x100), and `run` reaches each address's own routine",
    ),
    (
        "PrecompileProof.Wrappers.sha256_out",
        "sha256 writes the digest words as FIPS 180-4's 32 big-endian bytes (the compression is Starknet's sha256 syscall, trusted)",
    ),
    (
        "PrecompileProof.Wrappers.ecrecover_guard",
        "ecrecover returns empty output exactly when the Yellow Paper says: v not in {27, 28}, or r or s outside [1, n)",
    ),
    (
        "PrecompileProof.Wrappers.eth_address_eq",
        "ecrecover's output word is the low 160 bits of the keccak digest",
    ),
    ("PrecompileProof.Wrappers.p256_guard", "P256VERIFY's input checks are EIP-7951's"),
    (
        "Surface.print_ok",
        "the Cairo the printer emits for a Cairo-Core statement (mangled names, right-to-left temporaries, `?` on Result calls, loops, switch chains) runs as the Cairo-Core statement does, halts included",
    ),
    (
        "Surface.printed_correct",
        "every Yul execution is matched by its printed Cairo: same world, same outcome, Yul variables held in their mangled names",
    ),
    (
        "Surface.printFun_correct",
        "a printed function returns what its Cairo-Core function returns, or halts the same way (Err for a success halt, panic for a revert)",
    ),
    (
        "Surface.program_printed_correct",
        "Yul to printed Cairo for whole programs, at every call depth: functions printed without Result never see an Err",
    ),
    (
        "Surface.text_injective",
        "the name mangling is injective: distinct Yul variables and temporaries get distinct Cairo names",
    ),
    ("Surface.fnText_injective", "distinct Yul functions get distinct Cairo function names"),
    (
        "Surface.text_not_reserved",
        "no mangled variable is a Cairo keyword or a name the emitted module binds",
    ),
    (
        "Surface.fn_not_reserved",
        "no mangled function is a Cairo keyword or a name the emitted module binds",
    ),
    ("Surface.text_ne_fn", "variables and functions never share a Cairo name"),
    (
        "LibCallProof.takeBytes_to",
        "rt::bytes `to_felts` then `from_felts_prefix` (byte strings across a library call) give back every canonical byte string, whatever follows",
    ),
    (
        "SplitProof.prune_iff",
        "replacing the dispatcher cases a class does not serve by `invalid()` changes no execution whose selector the class serves, in either direction",
    ),
    (
        "SplitProof.sel_correct",
        "every switch expression split.rs `Defs::is_selector` accepts (through variables, constants and one-line functions) evaluates, wherever the top-level code's execution reaches it, to shr(224, calldataload(0)) (pure folded builtins, well-scoped code)",
    ),
    (
        "SplitProof.isSelector_sc",
        "the Lean transcription of split.rs `Defs` (collect_defs, resolve, konst, word0, selector_at) accepts only selector forms",
    ),
    (
        "SplitProof.dispatch_sel",
        "every dispatcher form split.rs recognises (shr, div, and of calldataload(0)) evaluates to rt::entry's `dispatch_value(calldata)`",
    ),
    (
        "SplitProof.routes_eq_route",
        "the main class's router (first part listing the selector) agrees with split.rs's selector map when no selector is in two parts",
    ),
    (
        "SplitProof.Plan.classNames_part",
        "`part_index(k)` names part class k in the plan's class list",
    ),
    (
        "SplitProof.Plan.classNames_ctor",
        "`ctor_index()` names the class that hosts the constructor (its own class, or part `ctor_part`)",
    ),
    (
        "SplitProof.Plan.classNames_nodup",
        "no two class indices of a plan name the same class",
    ),
    (
        "SplitProof.merge_wf",
        "every compaction merge keeps the plan well formed (no selector in two parts, `ctor_part` in range) and routes no new selector",
    ),
    (
        "SplitProof.split_correct",
        "a split contract's `__hd_exec` (router, library call, pruned part) has the unsplit contract's outcomes on every input: the same result and world, or a panic with the same data (LC-*, A-SPLIT-HASH; the dispatcher switches by `sel_correct`)",
    ),
    (
        "SplitProof.ctor_correct",
        "a constructor moved to its own class or to part `ctor_part` has the unsplit constructor's outcomes",
    ),
    (
        "OutlineProof.frameIn_out",
        "rt::outline `frame_in` decodes exactly the frame `frame_out` sent: calldata, returndata, constructor arguments, static flag, value, datacopy child, code owner, caller cache and memory bytes",
    ),
    (
        "OutlineProof.memB_copy",
        "memory below msize, read by `memory::read` and written back by `copy_from_bytes` over memory that is zero from msize on, is the same memory and msize",
    ),
    (
        "OutlineProof.builtin_sim",
        "frames that differ only in sound keccak caches behave the same under the builtins, so the cache need not travel to an outline class",
    ),
    (
        "OutlineProof.outline_correct",
        "replacing calls of outlined Yul functions by the stub and a library call to the outline class gives the same results, frame, world and halts, failing halts as panics with the same data (A-OUTLINE-RT, LC-*, A-SPLIT-HASH)",
    ),
    (
        "OutlineRtProof.table_good",
        "the 20 transcribed memory, calldata, code, returndata, keccak256 and halt builtins keep the frame invariants A-OUTLINE-RT asks for: memory chunked and zero from msize on, msize a multiple of 32 that only grows, frame fields unchanged, 256-bit results, the keccak cache touched by keccak256 alone",
    ),
    (
        "OutlineRtProof.outline_correct_rt",
        "outlining is correct with A-OUTLINE-RT narrowed to the builtins without a transcription (calls, creates, logs, storage, environment queries)",
    ),
    (
        "OutlineEnvProof.fromFeltsPrefix_canon",
        "`bytes::from_felts_prefix` builds canonical bytes: u128 chunks, as many as the length needs, the last one masked past the length",
    ),
    (
        "OutlineEnvProof.full_good",
        "every builtin the lowering accepts (the 20 frame builtins, 26 word builtins and pop, constants, environment queries, storage, immutables, logs, calls, creates, selfdestruct, datacopy, datasize and the slot hashes), transcribed from runtime/rt with Starknet as an arbitrary world step, keeps the frame invariants, returns 256-bit words and behaves the same from frames that differ only in sound keccak caches",
    ),
    (
        "OutlineEnvProof.outline_correct_env",
        "outlining is correct with A-OUTLINE-RT proved: every builtin the lowering accepts is its runtime transcription, for any Starknet behaviour",
    ),
    (
        "LinkProof.link_correct",
        "the link pass (link.rs `apply`: `linkersymbol(name)` of a linked library becomes its address literal) gives a program with exactly the original's executions at every call depth, when `linkersymbol(name)` evaluates to that address (what solc's linker writes into EVM code)",
    ),
    (
        "LinkProof.link_simulates",
        "the link pass as a `Simulates` pass in both directions, so it composes with the other passes and the lowering",
    ),
    (
        "LinkProof.aliasOf_eq",
        "link.rs `alias_of` (bytes 12..32 of the class hash) is the low 160 bits of the library's class hash",
    ),
    (
        "LinkProof.classOf_lookup",
        "the generated `crate::libs::class_of` returns each linked library's class hash for its alias, given the table check every build runs (distinct, nonzero, non-precompile aliases; nonzero class hashes)",
    ),
    (
        "LinkProof.classOf_ne_zero",
        "`class_of(a)` is nonzero exactly for the linked libraries' aliases, so every other address takes the registry path in delegatecall and extcodesize",
    ),
    (
        "LinkProof.lib_delegatecall",
        "delegatecall to a linked library's alias runs the library's code in the caller's context (address, caller, value, static flag; input as calldata) from a world EVM code cannot tell from the caller's, and gives the EVM DELEGATECALL outcome: success, return data and the library's world, or failure, revert data or none, and the caller's world (LC-*, H-TAG, A-LIBRARY)",
    ),
    (
        "LinkProof.immutable_lib",
        "in a library frame, `library_deploy_address` reads the library's alias, the address the caller delegatecalled",
    ),
    (
        "LinkProof.storage_laws",
        "the delegatecall bookkeeping slots read back what was written and leave every other storage namespace unchanged (given injective slot addressing)",
    ),
    (
        "PipelineProof.eval_spec",
        "constant folding's evaluator (fold::eval, transcribed) equals the Yellow Paper on every word for each of the 17 builtins it folds",
    ),
    (
        "PipelineProof.fold_correct",
        "constant folding as a whole pass (F1-F4: pure builtins on literals, never-assigned constants, iszero(iszero(c)) as a condition, literal if/switch) yields a program that simulates the original at every call depth, on well-scoped Yul with pure folded builtins",
    ),
    (
        "PipelineProof.ev_cond",
        "a folded condition (Folder::cond) is zero exactly when the original is, in the same state, or halts the same way",
    ),
    (
        "PipelineProof.halts_sound",
        "halts.rs: a call ending in a successful halt is return/stop/selfdestruct or a function of the Result set (any set closed under the analysis' rule)",
    ),
    (
        "PipelineProof.no_success_halt",
        "a function the halts analysis lowers without Result never ends in a successful halt, so dropping `?` at its call sites changes no execution",
    ),
    (
        "PipelineProof.Fix.stable_after",
        "fixed-point bounds: a round that is not stable raises a potential bounded by `bound`, and stability persists, so every iterate from `bound` on is stable (used for halts, memfwd summaries, scratch summaries)",
    ),
    (
        "PipelineProof.resultIter_closed",
        "halts: the analysis' rounds reach a closed set within |fns| rounds (each round that is not closed adds a function), so resultFns' fallback never runs",
    ),
    (
        "PipelineProof.result_functions_eq",
        "halts.rs `result_functions` as written (BTreeMap order, in-place rounds, early exit, bounded by |fns| + 1 rounds) has exactly the members of resultFns: both are the least closed set",
    ),
    (
        "PipelineProof.cond_correct",
        "Lowerer::cond (lt/gt/eq as native comparisons, iszero as is_zero or a negated comparison) computes exactly `c != 0` of the Yul condition, or its halt",
    ),
    (
        "simulates_trans",
        "pass simulations compose: if each pass's output simulates its input, the last output simulates the first",
    ),
    (
        "compile_correct",
        "a program transformed by simulating passes and then lowered matches every run of the original top-level code: same outcome kind and halting reason, related final states",
    ),
    (
        "ScratchProof.scratch_correct",
        "dead scratch store elimination (scratch.rs transcribed: S1-S5 liveness, summaries, loop heads, free pointer gate) yields a program whose runs match the original's, final states equal except on scratch bytes 0..63",
    ),
    (
        "ScratchProof.sim_stmt",
        "scratch: from states agreeing on a statement's live bytes, the rewritten statement ends the same way with states agreeing on what is live after it (and at break, continue and leave targets)",
    ),
    (
        "ScratchProof.sim_call",
        "scratch: a rewritten function body simulates the original from entry states agreeing on gen | (live & thru)",
    ),
    (
        "ScratchProof.loopHead_rust",
        "scratch: Rust's early-exit loop_head computes the loop head fixed point the proof uses",
    ),
    (
        "ScratchProof.scratchProg_eq",
        "scratch: the bounded summary rounds always pass the convB check (tabsOf_conv), so the pass is exactly scratch.rs eliminate_object: rewrite when the code starts with the free pointer setup",
    ),
    (
        "ScratchProof.genRust_eq",
        "scratch.rs gen/thru loop as written (in-place rounds until no u64 mask changes, bounded by 128 * |fns| + 1) returns tabsOf's gen and thru on the 64 scratch bytes",
    ),
    (
        "ScratchProof.exitRust_eq",
        "scratch.rs exit loop as written (bounded by 64 * |fns| + 1) returns tabsOf's exit sets on the 64 scratch bytes",
    ),
    (
        "ScratchProof.drop_sim",
        "scratch: dropping a dead mstore(p <= 32, v), keeping pop(v) for a call, changes no live byte or outcome",
    ),
    (
        "ScratchProof.mload_reads",
        "scratch S1 in the byte model: mload(p) reads only bytes [p, p + 32)",
    ),
    (
        "ScratchProof.mstore_kills",
        "scratch S2 in the byte model: mstore(p, v) writes exactly bytes [p, p + 32)",
    ),
    (
        "PipelineProof.memfwd_correct",
        "memory forwarding (memfwd.rs transcribed: facts along control flow, joins, loops, write summaries, call-site entry facts M5, slot hashes M6, fresh stores M7) yields a program whose runs match the original's with equal final states, given the builtins' memory laws",
    ),
    (
        "PipelineProof.MemFwd.stmt_sim",
        "memfwd: a statement rewritten under facts that hold simulates the original, and the facts after it hold",
    ),
    (
        "PipelineProof.MemFwd.exec_frame",
        "memfwd: code that does not halt keeps every fact at an offset outside its analysed writes (block_writes, summaries, surely-halting blocks)",
    ),
    (
        "PipelineProof.MemFwd.summaries_sound",
        "memfwd: a user call writes only inside its write summary, at every call depth",
    ),
    (
        "PipelineProof.MemFwd.summaries_eq",
        "memfwd: the summary rounds reach a post-fixed point within 33 * |fns| + 1 rounds (a summary grows at most 33 times), so the summOK check always passes and its fallback never runs",
    ),
    (
        "PipelineProof.MemFwd.summaries_rust",
        "memfwd.rs `summaries` as written (in-place rounds until none changes, bounded by 34 * (|fns| + 1)) returns exactly `summaries`",
    ),
    (
        "PipelineProof.MemFwd.entryOK_of_fix",
        "memfwd M5: at a fixed point of the entry fact iteration the entryOK check passes, so entries is that fixed point whenever the |fns| + 1 rounds reach one (entries_fix); memfwd.rs runs the same iteration and check",
    ),
    (
        "PipelineProof.MemFwd.freshOK_freshName",
        "memfwd M7: the introduced names _hd_w<k> are distinct and not already used by the program",
    ),
    (
        "PipelineProof.MemFwd.concrete_mload",
        "memfwd laws in the byte model: mload after a covering store returns the stored word and leaves the state alone",
    ),
    (
        "PipelineProof.MemFwd.concrete_mstore",
        "memfwd laws in the byte model: after mstore(o, v) the word at o is v",
    ),
    (
        "PipelineProof.scS_sound",
        "wf.rs scoping check (transcribed) implies Yul scoping as both folding and forwarding state it: reads and assignments in scope, no shadowing",
    ),
    (
        "PipelineProof.wfB_foldOK",
        "wf.rs check implies what folding needs: well-scoped code and bodies, no function named like a folded builtin",
    ),
    (
        "PipelineProof.wfB_memfwd",
        "wf.rs check implies what forwarding needs (MemFwd.WF): scoping and no function named like a reserved builtin",
    ),
    (
        "PipelineProof.scratchB_wf",
        "wf.rs scratch check implies what scratch elimination needs (ScratchProof.WF): mstore and pop not user functions, free pointer setup calling no user function",
    ),
    (
        "PipelineProof.passes_correct",
        "passes::run (fold and forward k rounds, fold, dead scratch stores, each run when wf.rs's check of its input passes) yields a program whose runs match the input's, final states equal except on scratch bytes, for every input program",
    ),
    (
        "PipelineProof.pipeline_correct",
        "passes::run followed by the lowering: every run of the input Yul is matched by the lowered Cairo-Core program, same outcome and halting reason, with no well-formedness hypothesis",
    ),
    (
        "PipelineProof.DataProp.dataprop_correct",
        "child-offset propagation (dataprop.rs transcribed: a never-assigned `let x := dataoffset(l)` puts `dataoffset(l)` back at every read of x) gives a program with every execution of the original, same outcomes and final states, at every call depth, on well-scoped Yul with no function named dataoffset, when dataoffset(l) is a constant that leaves the state alone",
    ),
    (
        "PipelineProof.DataProp.dataG_sim",
        "child-offset propagation with its check (dataprop.rs `propagate_object`: skipped when the input is not well scoped or defines dataoffset) simulates its input for every program",
    ),
    (
        "PipelineProof.DataProp.pipeline_data_correct",
        "child-offset propagation, passes::run, then the lowering: every run of the input Yul is matched by the lowered Cairo-Core program, same outcome and halting reason, final states equal except on scratch bytes",
    ),
    (
        "PipelineProof.Builtins.foldPure_of_rt",
        "FoldPure (the 17 folded builtins are pure and fold to fold.rs's values) holds when each is its rt/word.cairo transcription on 256-bit arguments",
    ),
    (
        "PipelineProof.Builtins.successHalts_of_lift",
        "SuccessHalts (halts.rs's successHalts list is complete) holds when the 20 transcribed builtins are their transcriptions and no untranscribed builtin but selfdestruct halts successfully",
    ),
    (
        "PipelineProof.Builtins.laws_of_lift",
        "MemFwd.Laws (mload, mstore and the frame laws memfwd.rs relies on) holds on byte states when the transcribed builtins are their transcriptions (mload's out-of-gas halt at offsets of 2^31 or more left out)",
    ),
    (
        "PipelineProof.Builtins.table_ni",
        "every transcribed builtin reads only the bytes scratch.rs counts as read, and writes the bytes it counts as killed the same way in any two runs (keccak256 given that its input is the bytes it reads)",
    ),
    (
        "PipelineProof.Builtins.scratchHyp_of_lift",
        "ScratchProof.ScratchHyp (noninterference of the builtins, as scratch.rs's read and kill sets say) holds on byte states when the transcribed builtins are their transcriptions",
    ),
    (
        "PipelineProof.Builtins.pipeline_correct_rt",
        "pipeline_correct on the runtime frame with FoldPure, Laws and ScratchHyp derived from the transcriptions: only untranscribed builtins, keccak256's input model and mload's out-of-gas halt remain assumed",
    ),
];

/// Axioms a theorem may use: Lean's standard ones. `sorryAx` (an unfinished
/// proof) or any user axiom fails the check.
const ALLOWED_AXIOMS: &[&str] = &["propext", "Quot.sound", "Classical.choice"];

pub struct Checked {
    /// theorem -> axioms it depends on
    pub axioms: Vec<(String, Vec<String>)>,
    pub hash: String,
    pub lean: String,
}

fn source_hash() -> String {
    let mut h = Sha256::new();
    for (path, text) in SOURCES {
        h.update(path.as_bytes());
        h.update([0]);
        h.update(text.as_bytes());
        h.update([0]);
    }
    h.finalize().iter().take(8).map(|b| format!("{b:02x}")).collect()
}

fn lake() -> Result<()> {
    match Command::new("lake").arg("--version").output() {
        Ok(o) if o.status.success() => Ok(()),
        _ => bail!(
            "`lake` not found; install Lean with elan (https://github.com/leanprover/elan), then rerun `hyperdrive prove`"
        ),
    }
}

/// Build the embedded proof and check its axioms.
pub fn check() -> Result<Checked> {
    lake()?;
    let hash = source_hash();
    let dir = hd_solc::home()?.join("proofs").join(&hash);
    for (path, text) in SOURCES {
        let p = dir.join(path);
        std::fs::create_dir_all(p.parent().unwrap())?;
        std::fs::write(&p, text)?;
    }

    let t = Instant::now();
    ui::step("Checking", &format!("Lean proof ({} files) in {}", SOURCES.len() - 2, ui::tilde(&dir)));
    let out = Command::new("lake").arg("build").current_dir(&dir).output().context("running lake build")?;
    if !out.status.success() {
        let log = String::from_utf8_lossy(&out.stdout);
        let errors: Vec<_> = log.lines().filter(|l| l.contains("error")).take(10).collect();
        bail!("the Lean proof does not check:\n{}", errors.join("\n"));
    }
    let log = String::from_utf8_lossy(&out.stdout);
    if log.contains("declaration uses 'sorry'") || log.contains("declaration uses `sorry`") {
        bail!("the Lean proof contains `sorry`");
    }

    let mut probe = String::from("import Hyperdrive\n");
    for (name, _) in THEOREMS {
        let _ = writeln!(probe, "#print axioms Hyperdrive.{name}");
    }
    std::fs::write(dir.join("Axioms.lean"), probe)?;
    let out = Command::new("lake").args(["env", "lean", "Axioms.lean"]).current_dir(&dir).output()?;
    let text = String::from_utf8_lossy(&out.stdout).to_string() + &String::from_utf8_lossy(&out.stderr);
    if !out.status.success() {
        bail!("checking axioms failed:\n{text}");
    }
    let axioms = parse_axioms(&text)?;
    for (thm, used) in &axioms {
        if let Some(bad) = used.iter().find(|a| !ALLOWED_AXIOMS.contains(&a.as_str())) {
            bail!("theorem {thm} depends on `{bad}`; only Lean's standard axioms are allowed");
        }
    }
    let lean = SOURCES[0].1.trim().rsplit(':').next().unwrap_or("?").to_string();
    ui::step("Checked", &format!("{} theorems with Lean {lean} in {:.1}s", axioms.len(), t.elapsed().as_secs_f64()));
    Ok(Checked { axioms, hash, lean })
}

/// Parse `'X' depends on axioms: [a, b]` / `'X' does not depend on any axioms`.
fn parse_axioms(text: &str) -> Result<Vec<(String, Vec<String>)>> {
    let mut out = Vec::new();
    for line in text.lines() {
        let Some(rest) = line.strip_prefix('\'') else { continue };
        let Some((name, tail)) = rest.split_once('\'') else { continue };
        let name = name.trim_start_matches("Hyperdrive.").to_string();
        let used = match tail.split_once('[') {
            Some((_, list)) => list.trim_end_matches(']').split(',').map(|s| s.trim().to_string()).filter(|s| !s.is_empty()).collect(),
            None => Vec::new(),
        };
        out.push((name, used));
    }
    for (name, _) in THEOREMS {
        if !out.iter().any(|(n, _)| n == name) {
            bail!("theorem {name} missing from the proof");
        }
    }
    Ok(out)
}

pub fn run(file: Option<&Path>, opts: &Options) -> Result<()> {
    let checked = check()?;
    eprintln!();
    for (name, reading) in THEOREMS {
        let used = &checked.axioms.iter().find(|(n, _)| n == name).unwrap().1;
        let axioms = if used.is_empty() { "no axioms".into() } else { format!("axioms: {}", used.join(", ")) };
        ui::row("theorem", &format!("{name:<16}"), &axioms);
        ui::row("", "", reading);
    }
    eprintln!();

    let Some(file) = file else {
        ui::ok("All Lean 4 proofs verified (no sorry, standard axioms only).");
        eprintln!("   Covers: lowering, Cairo printer, class splitting, library linking, runtime, and all Ethereum precompiles.");
        eprintln!("   Run `hyperdrive prove <file.sol>` to generate a contract certificate, or see docs/proofs.md for the full theorem list.");
        return Ok(());
    };

    let b = pipeline::lower(file, opts, false, false)?;
    let path = b.out_dir.join("CERTIFICATE.md");
    std::fs::write(&path, certificate(&b, &checked, opts))?;
    ui::row("certificate", "", &ui::tilde(&path));
    eprintln!();
    ui::ok(&format!(
        "{}: lowering and runtime arithmetic, memory, keccak and storage proved; behaviour holds under the hypotheses listed in the certificate",
        b.unit.contract.name
    ));
    Ok(())
}

fn yul_digest(b: &pipeline::Built) -> String {
    Sha256::digest(b.unit.yul_text.as_bytes()).iter().map(|x| format!("{x:02x}")).collect()
}

fn certificate(b: &pipeline::Built, c: &Checked, opts: &Options) -> String {
    let mut s = String::new();
    let name = &b.unit.contract.name;
    let _ = writeln!(s, "# {name}: correctness certificate\n");
    let _ = writeln!(s, "- hyperdrive {}, proof {} (Lean {})", env!("CARGO_PKG_VERSION"), c.hash, c.lean);
    let _ = writeln!(
        s,
        "- input: solc {} {} Yul, sha256 {}",
        opts.solc,
        if b.unit.unoptimized { "unoptimized" } else { "optimized" },
        yul_digest(b)
    );
    let _ = writeln!(s, "\n## Proved (machine-checked by Lean)\n");
    for (thm, reading) in THEOREMS {
        let used = &c.axioms.iter().find(|(n, _)| n == thm).unwrap().1;
        let _ = writeln!(s, "- `Hyperdrive.{thm}`: {reading}. Axioms: {}.", if used.is_empty() { "none".into() } else { used.join(", ") });
    }
    let _ = writeln!(
        s,
        "\nThese theorems cover every Yul statement form (blocks, let, assignment, if, switch, for with break/continue, leave, functions). \
         Builtins (sstore, call, keccak256, ...) are parameters of the semantics, so the lowering is proved correct for any meaning \
         they have, provided both sides give them the same one."
    );
    let _ = writeln!(s, "\n## Hypotheses (environment)\n");
    // Reuse the build's assumption list, without its title lines.
    let body = super::build::assumptions_md(b);
    for line in body.lines().filter(|l| l.starts_with("- ")) {
        let _ = writeln!(s, "{line}");
    }
    let _ = writeln!(s, "\n## Tested, not proved\n");
    let _ = writeln!(
        s,
        "- Runtime builtins other than those proved above (call frames and their state rollback, create, the registry, the typed ABI, \
         value transfers, the environment builtins, the precompile routing, modexp, blake2f, ripemd160, ecAdd, the precompile input guards and the single circuit steps of the curve precompiles) \
         agree with the EVM: \
         differential tests against revm (`hyperdrive test`, `hyperdrive diff`). The runtime proofs are over line-by-line \
         transcriptions of rt/word.cairo, rt/memory.cairo and the keccak and storage parts of rt/ctx.cairo and rt/env.cairo \
         (proofs/Hyperdrive/Word.lean, Memory.lean, Keccak.lean, Storage.lean, Boundary.lean)."
    );
    let mode = if b.unit.config.precompiles.proved_g2 {
        "proved mode (`[precompiles] proved_g2 = true`): the bls12-381 and bn254 subgroup checks are true exactly when \
         [r] q = O and MAP_FP2_TO_G2 is [h_eff] of the isogeny's point, with no hypothesis (ProvedMode.lean); G2MSM's GLS \
         scalar multiplication is [s] q (G2Smul.lean) and G1MSM's and KZG's g1_smul is [s] p (G1Smul.lean); the default \
         mode is proved to the same statements. ecPairing, PAIRING_CHECK and KZG are their pairing \
         equations with no hypothesis (BnMillerOk.lean, BlsMillerOk.lean, BlsEasyOk.lean)"
    } else {
        "default mode: the subgroup checks of bls12-381 G1 and G2 and bn254 G2 (the endomorphism tests of Scott and \
         El Housni-Guillevic-Piellard) are true exactly when [r] q = O, and MAP_FP2_TO_G2 is [h_eff] of the isogeny's \
         point, and G2MSM's GLS scalar multiplication is [s] q, and G1MSM's and KZG's g1_smul is [s] p, with no \
         hypothesis (SubgroupOrder.lean, BnE2Order.lean, G1Order.lean, BlsE2Order.lean, G2Smul.lean, G1Smul.lean); \
         `[precompiles] proved_g2 = true` selects the proved mode, which the proofs do not need. ecPairing, PAIRING_CHECK \
         and KZG are their pairing equations with no hypothesis (BnMillerOk.lean, BlsMillerOk.lean, BlsEasyOk.lean)"
    };
    let _ = writeln!(s, "- Precompiles, {mode}.");
    let _ = writeln!(
        s,
        "- The Rust lowering and printer (crates/hd-lower) implement `Hyperdrive.lowerS` and `Surface.printS`: written 1:1 \
         with them, and differentially checked: random Yul programs print to the same Cairo text in Lean (Render.lean) and \
         Rust (crates/hd-lower/tests/lean_diff.rs). The Word, Memory, Keccak, Storage, Boundary, Registry and Create \
         transcriptions are differentially checked against \
         the Cairo runtime and a deployed HdRegistry on the Cairo VM (crates/hd-cairo/tests/lean_diff.rs)."
    );
    let _ = writeln!(s, "\n## Trusted\n");
    let _ = writeln!(
        s,
        "solc (Solidity to Yul), the Yul parser, the Cairo compiler (that it runs the printed surface fragment as \
         proofs/Hyperdrive/Surface.lean models it: flat variables, tuple lets, `?`, loops with values; and the printed text \
         as Render.lean renders it) and Sierra to CASM, the Starknet OS, and the Lean kernel. Cryptographic: the Keccak-f permutation \
         (Starknet's keccak syscall) and corelib's `u128_byte_reverse`, and Poseidon collision resistance (distinct storage \
         slots never share a Starknet address: `StorageProof.Injective`; with Poseidon mapping slots, A-SLOT-HASH: \
         `SlotsProof.Separated` for keccak256 and for rt::ctx::slot_hash). Platform: Starknet v0.13.4+ rolls back a failed \
         inner call and returns Err to the caller (`FramesProof.rollback`), and only the runtime's revert starts panic \
         data with 'hd_revert'. Aliases: an unregistered account's number is not a registered alias \
         (`RegistryProof.resolve_unregistered`), which for the transaction's account above 2^160 is what \
         `RegistryProof.resolve_tx_account` assumes; with claims ignored, the transaction's account is not a registered contract \
         (A-TX-ACCOUNT); with contract_aliases = \"starknet\", distinct addresses have distinct low 160 bits (A-LOW160)."
    );
    let _ = writeln!(
        s,
        "\nLibrary calls (class splitting, outlining; proofs/Hyperdrive/LibCall.lean): the Starknet OS runs the callee class in the \
         caller's context and on its storage (LC-CONTEXT), returns its serialized result unchanged (LC-RESULT), and returns a panic's \
         data, possibly followed by appended felts, after discarding its changes (LC-PANIC)."
    );
    s
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn axioms() {
        let mut text = String::from(
            "'Hyperdrive.lower_correct' depends on axioms: [propext, Quot.sound]\n\
             'Hyperdrive.call_correct' does not depend on any axioms\n\
             'Hyperdrive.program_correct' depends on axioms: [propext, sorryAx]\n",
        );
        for (name, _) in &THEOREMS[3..] {
            text.push_str(&format!("'Hyperdrive.{name}' depends on axioms: [propext]\n"));
        }
        let a = parse_axioms(&text).unwrap();
        assert_eq!(a[0].1, vec!["propext", "Quot.sound"]);
        assert!(a[1].1.is_empty());
        assert!(a[2].1.iter().any(|x| !ALLOWED_AXIOMS.contains(&x.as_str())));
        assert!(parse_axioms("'Hyperdrive.lower_correct' does not depend on any axioms").is_err());
    }
}
