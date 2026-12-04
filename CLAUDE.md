# hyperdrive - working notes

Read SPEC.md first. It holds goals, design decisions and milestone status.

## Conventions
- Rust workspace under `crates/`. Edition 2024. `cargo test --workspace` must pass before a commit.
- Every milestone ends with a command a human can run to see it work. Update SPEC.md milestones when one lands.
- Diagnostics point at Solidity source (via solc `@src` comments), never only at Yul.
- No emojis. No em dashes in prose or output; use hyphens or colons.
- Do not guess performance numbers. Measure (`hyperdrive diff` prints step counts) or say it needs measuring.
- The lowering must stay syntax-directed and 1:1 with Cairo-Core so the Lean proof (M6) stays tractable. Put cleverness in separate, individually justified passes.
- Runtime library functions (runtime/) each get a spec comment and tests against revm behaviour.
