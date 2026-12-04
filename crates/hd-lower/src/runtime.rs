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
    ("registry.cairo", include_str!("../../../runtime/registry.cairo")),
];
