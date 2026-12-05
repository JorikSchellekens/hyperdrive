//! The Cairo runtime library, embedded into every generated project.

pub const FILES: &[(&str, &str)] = &[
    ("rt.cairo", include_str!("../../../runtime/rt.cairo")),
    ("rt/word.cairo", include_str!("../../../runtime/rt/word.cairo")),
    ("rt/bytes.cairo", include_str!("../../../runtime/rt/bytes.cairo")),
    ("rt/memory.cairo", include_str!("../../../runtime/rt/memory.cairo")),
    ("rt/ctx.cairo", include_str!("../../../runtime/rt/ctx.cairo")),
    ("rt/env.cairo", include_str!("../../../runtime/rt/env.cairo")),
    ("rt/entry.cairo", include_str!("../../../runtime/rt/entry.cairo")),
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
    ("registry.cairo", include_str!("../../../runtime/registry.cairo")),
    ("value_token.cairo", include_str!("../../../runtime/value_token.cairo")),
];
