<p align="center">
  <img src="assets/logo.svg" width="120" alt="hyperdrive logo">
</p>

<h1 align="center">hyperdrive</h1>

<p align="center">
  Compile Solidity to Starknet. Checked against the EVM, proved in Lean.
</p>

<p align="center">
  <a href="https://hyperdrive.mempoolsurfer.com"><b>Registry and explorer: hyperdrive.mempoolsurfer.com</b></a>
  <br>Starknet builds of popular Ethereum contracts: what builds, what differs from the EVM, and what is deployed.
</p>

<p align="center">
  <a href="LICENSE-MIT"><img src="https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-0C0C4F" alt="license"></a>
  <img src="https://img.shields.io/badge/solc-0.8.38-EC796B" alt="solc">
  <img src="https://img.shields.io/badge/Cairo-2.22-0C0C4F" alt="Cairo">
</p>

---

hyperdrive compiles unmodified Solidity (solc's Yul output) to a Starknet
contract class. It reports every EVM dependency at its Solidity line, diffs
calls against revm, splits contracts past Starknet's 81,920-felt class
limit, and proves the core lowering in Lean 4.

Compatibility: 43 of 50 widely used mainnet contracts (Uniswap v4, Permit2,
Morpho Blue, Seaport, Balancer V3, EigenLayer, LayerZero, ...) build and fit
from their Sourcify-verified sources; see the
[registry](https://hyperdrive.mempoolsurfer.com) and
[scripts/survey/results](scripts/survey/results/README.md).

## Quick start

```sh
git clone https://github.com/JorikSchellekens/hyperdrive && cd hyperdrive
cargo install --path crates/hyperdrive
hyperdrive doctor                          # fetches solc and the Cairo corelib once

hyperdrive check examples/Token.sol        # what the contract depends on
hyperdrive run   examples/Token.sol --args '"Hyper", "HYP", 1000' "transfer(bob, 10)"
hyperdrive test  examples                  # scenarios on Cairo and the EVM, Foundry tests on Cairo
hyperdrive build examples/Token.sol        # deployable classes in examples/out/Token/
```

In a Foundry project, `hyperdrive init` adds a `hyperdrive.toml` and
`hyperdrive test` runs your existing `*.t.sol` tests against the compiled
Cairo. Deploying is one command:

```sh
hyperdrive deploy examples/Token.sol --network devnet --account devnet --args '"Hyper", "HYP", 1000'
hyperdrive invoke examples/Token.sol "transfer(0x49d3..., 5)" --network devnet --account devnet
```

Every class has typed entry points (`transfer(to: ContractAddress, amount: u256)`),
so starknet.js, sncast and explorers can call it from its ABI.

## How it works

```
Solidity -> solc -> Yul -> check -> Cairo -> Sierra / CASM -> Starknet
                            |
                            +-> revm, for differential testing
```

- **Diagnostics (`hyperdrive check`):** lists each EVM
  dependency (addresses, `msg.value`, block data, precompiles, ...) with a
  diagnostic code and the Solidity line. Differences you accept go in
  `hyperdrive.toml`; anything unsupported stops the build.
- **Differential testing (revm):** `hyperdrive diff` and `hyperdrive test`
  run the same calls on revm and compare return data, reverts, events, every
  storage slot and every balance.
- **Formal verification (Lean 4):** the Yul-to-Cairo lowering and the runtime's
  word arithmetic, memory, keccak layout and storage are proved in Lean
  (`hyperdrive prove`). Each build writes the assumptions it relies on to
  `ASSUMPTIONS.md`.
- **OpenZeppelin:** unmodified OpenZeppelin ERC20, ERC721, ERC1155,
  ERC4626, Governor and Timelock compile, and OpenZeppelin ERC20 and ERC721
  scenarios match the EVM call by call
  (`scripts/fetch-oz.sh && hyperdrive test tests/oz`).
- **Class splitting and precompiles:** contracts over the 81,920-felt class limit are split by
  function selector automatically. Precompiles (ecrecover, bn254 pairing,
  bls12-381, KZG, P256, ...) live in shared classes declared once per network.

## Performance

Measured with `hyperdrive bench` on Starknet v0.14.5 pricing (L2 gas,
excluding account validation and fees; native is OpenZeppelin Contracts
for Cairo 4.0.1 on the same runner):

| Call | Typed entry point | Raw `__evm_call` | Native Cairo |
|---|---:|---:|---:|
| ERC20 `transfer` | 1.01M | 0.76M | 0.58M |
| ERC20 `approve` | 0.84M | 0.60M | 0.33M |
| ERC20 `balanceOf` | 0.59M | 0.35M | 0.19M |
| ERC20 `transferFrom` | 1.43M | 0.97M | 0.84M |
| ERC721 `transferFrom` | 2.13M | 1.67M | 1.98M |
| ERC721 `safeTransferFrom` | 2.28M | 1.82M | 1.84M |

Through the raw entry point, ERC721 `transferFrom` and `safeTransferFrom`
cost less than native OpenZeppelin Cairo; ERC20 `transfer` is 1.3x native.
The typed entry points (what starknet.js and wallets call) add ABI
re-encoding: 0.24M to 0.46M per call above raw. Reproduce with
`hyperdrive bench tests/oz/src/HyperToken.scenario tests/oz/src/HyperNFT.scenario`
(needs `scripts/fetch-oz.sh`).

Run `hyperdrive bench examples` to price every call in your own scenarios.
Ongoing work on cost and class size is tracked in [SPEC.md](SPEC.md) (M10).

## Commands

| Command | |
|---|---|
| `check` | EVM dependencies, with source-mapped diagnostics |
| `explain HD0101` | What a diagnostic means and how to resolve it |
| `build` | Starknet classes, ASSUMPTIONS.md and deployment hints |
| `run` / `diff` | Call a contract locally; `diff` also runs it on revm |
| `init` | Start a project, or add hyperdrive to a Foundry project |
| `test` | Scenarios on Cairo and the EVM; Foundry tests on Cairo |
| `bench` | Price calls in L2 gas, check class sizes |
| `prove` | Check the Lean proof; with a contract, write its certificate |
| `deploy` | Declare and deploy to a network; `--dry-run` estimates fees |
| `call` / `invoke` | Read or send with Solidity call syntax; decodes returns, events, reverts |

The full guide is in [docs/guide.md](docs/guide.md).

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md). [SPEC.md](SPEC.md) holds the design
and milestones; [AGENTS.md](AGENTS.md) is the guide for AI coding agents.

## License

MIT or Apache-2.0, at your option.
