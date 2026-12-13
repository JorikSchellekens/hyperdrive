//! The Cairo runtime library, embedded into every generated project.

pub const FILES: &[(&str, &str)] = &[
    ("rt.cairo", include_str!("../../../runtime/rt.cairo")),
    ("rt/word.cairo", include_str!("../../../runtime/rt/word.cairo")),
    ("rt/bytes.cairo", include_str!("../../../runtime/rt/bytes.cairo")),
    ("rt/memory.cairo", include_str!("../../../runtime/rt/memory.cairo")),
    ("rt/ctx.cairo", include_str!("../../../runtime/rt/ctx.cairo")),
    ("rt/env.cairo", include_str!("../../../runtime/rt/env.cairo")),
    ("rt/entry.cairo", include_str!("../../../runtime/rt/entry.cairo")),
    ("rt/outline.cairo", include_str!("../../../runtime/rt/outline.cairo")),
    ("rt/alias.cairo", include_str!("../../../runtime/rt/alias.cairo")),
    ("rt/call.cairo", include_str!("../../../runtime/rt/call.cairo")),
    ("rt/blake2f.cairo", include_str!("../../../runtime/rt/blake2f.cairo")),
    ("rt/bn254.cairo", include_str!("../../../runtime/rt/bn254.cairo")),
    ("rt/pairing.cairo", include_str!("../../../runtime/rt/pairing.cairo")),
    ("rt/bls.cairo", include_str!("../../../runtime/rt/bls.cairo")),
    ("rt/ripemd.cairo", include_str!("../../../runtime/rt/ripemd.cairo")),
    ("rt/precompile.cairo", include_str!("../../../runtime/rt/precompile.cairo")),
    ("rt/adapter.cairo", include_str!("../../../runtime/rt/adapter.cairo")),
    ("rt/create.cairo", include_str!("../../../runtime/rt/create.cairo")),
    ("rt/value.cairo", include_str!("../../../runtime/rt/value.cairo")),
    ("rt/abi.cairo", include_str!("../../../runtime/rt/abi.cairo")),
    ("registry.cairo", include_str!("../../../runtime/registry.cairo")),
    ("value_token.cairo", include_str!("../../../runtime/value_token.cairo")),
    ("precompiles.cairo", include_str!("../../../runtime/precompiles.cairo")),
];

/// The embedded runtime files whose text differs from the files under
/// `dir` (the repository's runtime/ directory) on disk. Nonempty means this
/// build of hd-lower is stale: cargo decides rebuilds by modification time,
/// so a runtime file that changed while a build was compiling hd-lower can
/// leave the old text compiled in, and later builds keep it. Seen
/// 2026-12-09: main's lean_diff compiled the runtime from before a merge
/// and failed against the merged Lean model. Tests that compare the
/// runtime with a model check this first.
pub fn stale_files(dir: &std::path::Path) -> Vec<&'static str> {
    FILES
        .iter()
        .chain(std::iter::once(&("forge.cairo", FORGE)))
        .filter(|(p, t)| std::fs::read_to_string(dir.join(p)).map_or(true, |d| d != *t))
        .map(|(p, _)| *p)
        .collect()
}

/// Panics with the fix if this build of hd-lower embeds runtime sources
/// other than `dir`'s (see [`stale_files`]).
pub fn assert_current(dir: &std::path::Path) {
    let stale = stale_files(dir);
    assert!(
        stale.is_empty(),
        "this build of hd-lower embeds older runtime sources than {} has ({}): a runtime file changed during a build. \
         Rebuild it with `cargo clean -p hd-lower`, then rerun",
        dir.display(),
        stale.join(", ")
    );
}

#[cfg(test)]
mod tests {
    /// The embedded runtime is the one on disk (a stale build fails here
    /// instead of in the differential tests).
    #[test]
    fn embedded_runtime_is_current() {
        super::assert_current(&std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../runtime"));
    }
}

/// The shared classes of runtime/precompiles.cairo: (contract, registry
/// name, what it serves). Each is declared once per network and registered
/// with the HdRegistry as `declare(name, class_hash)`; contracts run them
/// by library call. The precompiles (rt::precompile::class_of routes by
/// address) are split so that every class fits Starknet's class size
/// limit; HdAbi is the typed-ABI codec (rt::abi); HdTloadProbe is what
/// `create` deploys for Seaport's raw TLOAD-probe init code
/// (rt::create::known_init); HdClone is what it deploys for EIP-1167
/// minimal proxy init code (rt::create::clone_of).
pub const PRECOMPILE_CLASSES: &[(&str, &str, &str)] = &[
    ("HdPrecompiles", "hd.precompiles", "0x01..0x09, 0x100"),
    ("HdPrecompilesBls", "hd.precompiles.bls", "0x0a..0x11"),
    ("HdAbi", "hd.abi", "typed ABI codec"),
    ("HdTloadProbe", "hd.probe.tload", "Seaport's TLOAD probe, raw init code 0x6002601e613d5c3d52f3"),
    ("HdClone", "hd.clone", "minimal proxy clones (EIP-1167 and the forms of rt::create::clone_of) and CodeDeployer code-data contracts"),
];

/// Foundry cheatcodes for test contracts (`hyperdrive test` on `*.t.sol`):
/// added as `forge.cairo` only to projects that run Foundry tests.
pub const FORGE: &str = include_str!("../../../runtime/forge.cairo");

/// Make a lowered test contract call through the cheatcode layer: its code
/// imports `forge::shim` (the runtime with `call` and `staticcall`
/// wrapped) in place of `rt`. The lowering itself is unchanged.
pub fn use_forge_shim(source: &str) -> String {
    source.replace("use super::super::rt;", "use super::super::forge::shim as rt;")
}
