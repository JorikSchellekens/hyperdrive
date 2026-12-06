# Contributing

Thanks for helping. This page covers the setup, the checks a change must
pass, and the conventions the code follows.

## Setup

```sh
git clone https://github.com/JorikSchellekens/hyperdrive
cd hyperdrive
cargo build -p hyperdrive
./target/debug/hyperdrive doctor      # solc and the Cairo corelib, once
scripts/fetch-oz.sh                   # OpenZeppelin, for tests/oz
```

`hyperdrive prove` also needs Lean 4; `hyperdrive doctor` shows whether it
is found.

## Before you open a pull request

```sh
cargo test --workspace
./target/debug/hyperdrive test examples tests/oz bench tests/rt
./target/debug/hyperdrive prove       # if you touched the lowering, runtime or proofs/
```

`hyperdrive test` compares every scenario against revm and takes a while;
while iterating, run a single scenario: `hyperdrive test examples/Token.scenario`.

## Where things live

| Path | |
|---|---|
| `crates/hyperdrive` | The CLI |
| `crates/hd-check` | Diagnostics: EVM dependencies and their codes |
| `crates/hd-lower` | Yul to Cairo lowering, class splitting |
| `crates/hd-cairo` | Cairo compilation and the local Starknet runner |
| `runtime/` | The Cairo runtime library (EVM words, memory, storage, calls) |
| `proofs/` | Lean proofs of the lowering and the runtime |
| `examples/`, `tests/` | Contracts with `.scenario` files, run against revm |
| `SPEC.md` | Design decisions and milestones |

## Conventions

- **Diagnostics point at Solidity**, never only at Yul.
- **The lowering stays syntax-directed**, one Yul construct to one Cairo
  construct, so the Lean proof stays tractable. Optimizations are separate
  passes, each with its own justification.
- **Runtime functions** in `runtime/` get a spec comment and a scenario that
  exercises them against revm. If a function is transcribed in `proofs/`,
  update the proof with it.
- **Performance claims are measured** with `hyperdrive bench`, never
  estimated. Put the numbers in the pull request.
- **Plain text:** no emojis, no em dashes, in code, output or docs.
- **Dependencies:** `Cargo.lock` pins `salsa-macro-rules = 0.28.6`; do not
  `cargo update` it.

## Reporting issues

Use the issue templates. For a contract that fails to compile or behaves
differently from the EVM, the smallest Solidity file that shows it and the
output of `hyperdrive check --json` are the most useful things to include.

## AI-assisted contributions

Welcome. [AGENTS.md](AGENTS.md) gives coding agents the same context a
human contributor needs. You are responsible for what you submit: run the
checks above and read the diff before opening the pull request.
