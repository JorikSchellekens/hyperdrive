# AGENTS.md

Guide for AI coding agents working on hyperdrive. Humans: see
[CONTRIBUTING.md](CONTRIBUTING.md); it says the same things at more length.

## Orientation

hyperdrive compiles Solidity to Starknet: solc produces Yul, `hd-check`
classifies every EVM dependency, `hd-lower` lowers Yul to Cairo against the
runtime library in `runtime/`, and `hd-cairo` compiles and runs the result.
Read `SPEC.md` before changing behaviour: it records the design decisions,
the environment mapping and the milestone status.

## Commands

```sh
cargo build -p hyperdrive                          # build the CLI
./target/debug/hyperdrive doctor                   # once: solc and the Cairo corelib
./target/debug/hyperdrive test examples/Token.scenario   # one scenario, Cairo vs revm
./target/debug/hyperdrive bench examples/Token.scenario  # L2 gas per call
cargo test --workspace                             # must pass before a commit
./target/debug/hyperdrive test examples tests/oz bench tests/rt   # full suite (slow)
./target/debug/hyperdrive prove                    # Lean proofs (after runtime or lowering changes)
```

The CLI embeds `runtime/` at build time: rebuild after editing it.

## Rules

1. Never weaken a test to make it pass. A scenario mismatch against revm is
   a bug in hyperdrive.
2. The lowering in `crates/hd-lower/src/lower.rs` stays one-to-one with
   Yul. Put optimizations in separate passes with a written justification.
3. A runtime function that is transcribed in `proofs/` changes together with
   its transcription; `hyperdrive prove` must pass.
4. Measure performance with `hyperdrive bench`. Do not write estimated
   numbers in code, docs or commit messages.
5. Diagnostics carry a code (`crates/hd-check/src/codes.rs`), an explanation
   for `hyperdrive explain`, and a Solidity source location.
6. Plain text: no emojis, no em dashes.
7. Do not `cargo update` the `salsa-macro-rules` pin.
8. The disk may be tight: do not create extra `target/` directories.

## Done means

- `cargo test --workspace` passes.
- The affected scenarios pass, and the full suite before a merge.
- `hyperdrive prove` passes if `runtime/`, `crates/hd-lower` or `proofs/` changed.
- `SPEC.md` is updated if a design decision or milestone changed.

## Copy and docs style

Applies to the README, docs/, the registry site and announcement text.

- Write like a compiler engineer, not a product marketer.
- No "Not X, not Y" contrasts ("Not a port, not a rewrite", "Nothing is
  silently different").
- No rhetorical question headings ("Bringing a protocol to Starknet?") and
  no abstract headings ("The promise", "Proved where it matters"). Use
  literal nouns: Verification, Benchmarks, Diagnostics, CLI, Trust model.
- State the pitch (same code, differences listed, checked against revm,
  proved in Lean) once per page at most.
- Lead with measured numbers (gas, pass rates, felt limits) and exact
  commands. Name the tools: revm, Lean 4, Sourcify.
- Never show a 0 metric in a hero section; hide a counter until it is
  above 0.
