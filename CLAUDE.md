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
- Cargo.lock pins `salsa-macro-rules = 0.28.6` (cairo-lang 2.22 breaks with 0.28.7). Do not `cargo update` it blindly.
- The build profile strips debug info from dependencies to keep `target/` under ~1GB; the disk on this machine is tight.
- Tests that compile Solidity need `hyperdrive doctor` to have run once (solc + Cairo corelib in ~/.hyperdrive).
- The runtime is embedded with `include_str!` and cargo rebuilds by mtime: a build that races a merge of runtime/ can embed the old runtime. After merging runtime changes, run `cargo clean -p hd-lower` before tests and before any deploy (`embedded_runtime_is_current` catches it in tests only).
- Licenses are not enforced in protocol, but every port must show its license clearly (core contract's SPDX, and for BUSL/LZBL the licensor, change date and grant route). Respect them: business-licensed code is non-production only until its change date or a licensor grant.
- Model: AI ports, deployments are owned by the STRK GovTimelock from day one, anyone proposes free-form plans (0xSplits, TokenStreams, fee recipients) and STRK holders vote. No stewards registry, claim flow or on-chain team verification.
- Copy (README, docs, site, announcements) follows "Copy and docs style" in
  AGENTS.md: engineer-grade, literal headings, numbers and commands first,
  no "Not X, not Y", no rhetorical headings, no 0 in a hero metric.
