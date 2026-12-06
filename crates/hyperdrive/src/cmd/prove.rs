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
    ("Hyperdrive/Frames.lean", include_str!("../../../../proofs/Hyperdrive/Frames.lean")),
    ("Hyperdrive/Passes.lean", include_str!("../../../../proofs/Hyperdrive/Passes.lean")),
    ("Hyperdrive/Slots.lean", include_str!("../../../../proofs/Hyperdrive/Slots.lean")),
];

/// The theorems the certificate rests on, with a one-line reading.
pub const THEOREMS: &[(&str, &str)] = &[
    (
        "lower_correct",
        "every Yul statement execution is matched by its Cairo-Core lowering: same final state, corresponding outcome (normal, break, continue, leave, halt)",
    ),
    ("call_correct", "a lowered function returns what the Yul function returns, or halts the same way"),
    (
        "program_correct",
        "for a whole program of user functions over any builtin semantics, Yul executions are simulated by the lowered program at every call depth",
    ),
    ("WordProof.sub_eq", "runtime `sub` is the EVM's subtraction mod 2^256"),
    ("WordProof.not_eq", "runtime `not` (complementing both 128-bit halves) is the EVM's bitwise not"),
    ("WordProof.slt_eq", "runtime `slt` (sign bits from the high half) is the EVM's signed less-than"),
    ("WordProof.sdiv_eq", "runtime `sdiv` is the EVM's signed division, truncating, with -2^255 / -1 = -2^255"),
    ("WordProof.smod_eq", "runtime `smod` is the EVM's signed remainder (sign of the dividend)"),
    ("WordProof.exp_eq", "runtime `exp` (square and multiply) is x^y mod 2^256"),
    ("WordProof.addmod_eq", "runtime `addmod` (without overflow) is (x + y) mod n"),
    ("WordProof.shl_eq", "runtime `shl` (on the 128-bit halves) is the EVM's shift left"),
    ("WordProof.shr_eq", "runtime `shr` (on the 128-bit halves) is the EVM's logical shift right"),
    ("WordProof.sar_eq", "runtime `sar` (via complements) is the EVM's arithmetic shift right (floor division)"),
    ("WordProof.byte_eq", "runtime `byte` is the EVM's byte extraction"),
    ("WordProof.signextend_eq", "runtime `signextend` (bit masks) reads the low 8(i+1) bits as a signed number"),
    ("MemoryProof.load_eq", "runtime `mload` over 16-byte chunks reads the EVM's 32 bytes, at aligned and unaligned offsets"),
    ("MemoryProof.store_eq", "after runtime `mstore`, every memory byte is the EVM's: the 32 written, all others unchanged"),
    ("MemoryProof.storeByte_eq", "runtime `mstore8` / single-byte stores change exactly the addressed byte"),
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
    ("KeccakProof.input_u64", "every packed keccak input word fits in a u64, and the last partial word in its byte count"),
    ("KeccakProof.digest_eq", "the digest's byte reversal yields the EVM's big-endian word"),
    ("PassesProof.fold_call", "constant folding: a pure builtin applied to literals evaluates exactly like the literal of its value"),
    ("PassesProof.mload_mstore", "memory forwarding: mload(o) right after mstore(o, v) returns v"),
    ("PassesProof.mload_frame", "memory forwarding: a write that leaves bytes [o, o + 32) alone does not change mload(o)"),
    (
        "KeccakProof.cache_eq",
        "runtime `keccak256`'s per-frame digest cache returns the digest of the current input and stays sound, given an injective cache key",
    ),
    (
        "StorageProof.write_eq",
        "runtime `sstore`/`tstore` (one felt per word below 2^251, a tag and two felts above) update exactly one EVM word, given injective slot addresses",
    ),
    ("StorageProof.decode_encode", "`read_slot` decodes what `write_slot` encoded, for every 256-bit word"),
    ("StorageProof.fresh", "fresh Starknet storage reads as the EVM's all-zero storage"),
    ("StorageProof.fresh_wf", "fresh Starknet storage is well formed (felts below P, every tag followed by a u128)"),
    (
        "StorageProof.write_wf",
        "every stored felt is below P and `write_slot` keeps storage well formed, so `sload`'s u128 conversion never fails",
    ),
    (
        "BoundaryProof.decode_eq",
        "calldata, return data, revert data and event data decode to exactly the sender's bytes, zero past their length",
    ),
    ("BoundaryProof.topic_eq", "event topics split into (high, low) felts recombine exactly"),
    ("MemoryProof.pow2_128_eq", "the runtime's `pow2_128` (a constant table) is 2^s for every s < 128"),
    ("RegistryProof.register_ok", "`register` and `claim` keep the alias registry consistent: every alias resolves back to its address"),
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
    ("CreateProof.create_rlp", "the CREATE preimage is the Yellow Paper's RLP([sender, nonce]) for every 64-bit nonce"),
    ("CreateProof.create2_layout", "the CREATE2 preimage is EIP-1014's 0xff ++ sender ++ salt ++ inithash"),
    ("CreateProof.BE_minimal", "nonces are encoded big-endian without leading zeros, as RLP requires"),
    (
        "CreateProof.create_nonce",
        "a CREATE advances the creator's EVM nonce by one whether the constructor succeeds or reverts, with the EVM's address and return data",
    ),
    ("CreateProof.init_twice", "the deferred Solidity constructor (`__hd_init`) runs at most once"),
    (
        "FramesProof.call_outcome",
        "a callee's return, revert or halt reaches the caller as the EVM's success flag and return data, byte for byte",
    ),
    ("FramesProof.rollback", "a failed call leaves the world as the EVM does, under Starknet's inner-call revert"),
    ("FramesProof.value_call", "a call with value moves exactly the EVM's balances and leaves no token approval behind"),
    (
        "SlotsProof.slot_hashing_preserves_storage",
        "the slot hashing pass (keccak256 mapping slots renamed to Poseidon slots) reads and leaves the same storage words, given separated hash regions on both sides (A-SLOT-HASH)",
    ),
    ("SlotsProof.poseidon_small_consts", "Poseidon slots (at or above 2^255) never meet a constant slot below 2^255"),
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
        ui::ok("the lowering and the runtime word arithmetic, memory, keccak layout, storage, call boundaries, call frames, create and the alias registry are proved correct (no sorry, standard axioms only)");
        ui::hint("pass a contract to get its certificate: hyperdrive prove <file.sol>");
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
        "- Runtime builtins other than those proved above (call frames and their state rollback, create, the registry) agree with the EVM: \
         differential tests against revm (`hyperdrive test`, `hyperdrive diff`). The runtime proofs are over line-by-line \
         transcriptions of rt/word.cairo, rt/memory.cairo and the keccak and storage parts of rt/ctx.cairo and rt/env.cairo \
         (proofs/Hyperdrive/Word.lean, Memory.lean, Keccak.lean, Storage.lean, Boundary.lean)."
    );
    let _ = writeln!(
        s,
        "- The Rust lowering (crates/hd-lower) implements `Hyperdrive.lowerS`: written 1:1 with it, rule by rule."
    );
    let _ = writeln!(s, "\n## Trusted\n");
    let _ = writeln!(
        s,
        "solc (Solidity to Yul), the Yul parser, the Cairo printer (name mangling, ANF temporaries, `?` propagation), \
         the Cairo compiler and Sierra to CASM, the Starknet OS, and the Lean kernel. Cryptographic: the Keccak-f permutation \
         (Starknet's keccak syscall) and corelib's `u128_byte_reverse`, and Poseidon collision resistance (distinct storage \
         slots never share a Starknet address: `StorageProof.Injective`; with Poseidon mapping slots, A-SLOT-HASH: \
         `SlotsProof.Separated` for keccak256 and for rt::ctx::slot_hash). Platform: Starknet v0.13.4+ rolls back a failed \
         inner call and returns Err to the caller (`FramesProof.rollback`), and only the runtime's revert starts panic \
         data with 'hd_revert'. Aliases: an unregistered account's number is not a registered alias \
         (`RegistryProof.resolve_unregistered`); with claims ignored, the transaction's account is not a registered contract \
         (A-TX-ACCOUNT); with contract_aliases = \"starknet\", distinct addresses have distinct low 160 bits (A-LOW160)."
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
