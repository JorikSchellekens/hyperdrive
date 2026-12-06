## What and why

<!-- One or two sentences. Link the issue if there is one. -->

## Checks

- [ ] `cargo test --workspace`
- [ ] `hyperdrive test` on the affected scenarios (the full suite for lowering or runtime changes)
- [ ] `hyperdrive prove` (if `runtime/`, `crates/hd-lower` or `proofs/` changed)
- [ ] `SPEC.md` updated (if a design decision or milestone changed)

## Measurements

<!-- For performance or class-size changes: `hyperdrive bench` before and after. -->
