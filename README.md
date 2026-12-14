<p align="center">
  <img src="assets/logo.svg" width="120" alt="hyperdrive logo">
</p>

<h1 align="center">hyperdrive</h1>

<p align="center">
  <b>Ethereum's ecosystem, native on Starknet.</b>
</p>

<p align="center">
  <a href="https://hyperdrive.mempoolsurfer.com/apps/"><b>Live apps</b></a> ·
  <a href="https://hyperdrive.mempoolsurfer.com/contracts/"><b>Registry</b></a> ·
  <a href="https://hyperdrive.mempoolsurfer.com/governance/"><b>Governance</b></a> ·
  <a href="docs/guide.md"><b>Developer guide</b></a>
</p>

<p align="center">
  <a href="LICENSE-MIT"><img src="https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-0C0C4F" alt="license"></a>
  <img src="https://img.shields.io/badge/solc-0.8.38-EC796B" alt="solc">
  <img src="https://img.shields.io/badge/Cairo-2.22-0C0C4F" alt="Cairo">
</p>

---

hyperdrive compiles unmodified Ethereum Solidity (solc's Yul output) to
native Starknet contract classes, proved in Lean 4 and diff-tested against
revm. Live deployments run on native STRK with typed Starknet ABIs and
belong to STRK holders.

- **Compatibility:** 44 of 50 surveyed Ethereum mainnet contracts (Uniswap
  v4, Aave v3, Morpho Blue, Permit2, Seaport, EigenLayer, ...) build and
  fit unmodified from their Sourcify-verified sources
  ([survey](scripts/survey/results/README.md)). 32 contracts across 11
  protocols are live and attested on Starknet Sepolia.
- **Gas:** through the raw `__evm_call` entry point, ERC721 transfers cost
  less than native OpenZeppelin Cairo and an ERC20 transfer is 1.3x native
  ([Performance](#performance)).
- **Verification:** every EVM difference is reported at its Solidity line,
  every call can be diffed against revm, and 486 Lean 4 theorems cover the
  lowering, the Cairo printer, class splitting, library linking, the
  runtime and the precompiles ([docs/proofs.md](docs/proofs.md)).

## Live on Starknet Sepolia

Compiled from Sourcify-verified Ethereum sources, running with native STRK
as `msg.value`, Starknet wallets (Ready, Braavos, Cartridge Controller) and
a test stablecoin faucet (tUSD):

| Protocol | What is live | App |
|---|---|---|
| Uniswap v4 | PoolManager, PositionManager, UniversalRouter, Permit2 | [Swap and LP](https://hyperdrive.mempoolsurfer.com/apps/uniswap/) |
| Morpho | Morpho Blue, MetaMorpho vault, Vault V2 factories | [Lend, borrow, curate](https://hyperdrive.mempoolsurfer.com/apps/morpho/) |
| ENS | Registry, BaseRegistrar, NameWrapper, ETHRegistrarController | [Register .eth names](https://hyperdrive.mempoolsurfer.com/apps/ens/) |
| Seaport 1.6 | NFT marketplace over ENS names and Uniswap v4 positions | [Marketplace](https://hyperdrive.mempoolsurfer.com/apps/seaport/) |
| EAS | Ethereum Attestation Service and SchemaRegistry | [Attest](https://hyperdrive.mempoolsurfer.com/apps/eas/) |
| Governance | OpenZeppelin Governor, TimelockController, vSTRK voting | [Vote and propose](https://hyperdrive.mempoolsurfer.com/governance/) |

Governable deployments belong to the vSTRK timelock from day one and their
protocol fees go to it. A protocol does not need a single operator: STRK
holders govern each deployment together and can delegate any piece it needs
(frontends, liquidity, risk, ops) through proposals until it runs itself
([hyperdrive.mempoolsurfer.com/teams/](https://hyperdrive.mempoolsurfer.com/teams/)).
Tokens other projects issue (USDe, USDS, PEPE, ...) build and are tested
against revm in the registry, and are left to their issuers to launch.

## Quick start

```sh
curl -fsSL https://hyperdrive.mempoolsurfer.com/install.sh | sh
```

The [installer](registry/site/static/install.sh) puts `hyperdrive` in
`~/.hyperdrive/bin` and runs `hyperdrive doctor`, which fetches solc and the
Cairo corelib once (prebuilt for macOS and Linux on x86_64 and arm64,
verified against `SHA256SUMS`; otherwise builds from source with cargo).

Start a project, or run `hyperdrive init` in an existing Foundry repo:

```sh
hyperdrive init my-token && cd my-token
hyperdrive check src/Counter.sol        # EVM dependencies at their Solidity lines
hyperdrive test                         # Foundry tests (*.t.sol) and scenarios on Cairo
hyperdrive deploy src/Counter.sol --network devnet --account devnet --args 5
```

Every compiled class has typed entry points (`transfer(to: ContractAddress, amount: u256)`),
so starknet.js, sncast, wallets and Cairo contracts can call it from its ABI.

<details>
<summary>Build from source or run the repository examples</summary>

From source (Rust 1.85 or later):

```sh
cargo install --locked --git https://github.com/JorikSchellekens/hyperdrive hyperdrive
hyperdrive doctor
```

Run the examples in a clone of this repository:

```sh
git clone https://github.com/JorikSchellekens/hyperdrive && cd hyperdrive
hyperdrive check examples/Token.sol
hyperdrive run   examples/Token.sol --args '"Hyper", "HYP", 1000' "transfer(bob, 10)"
hyperdrive test  examples
hyperdrive build examples/Token.sol
```

</details>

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
- **Formal verification (Lean 4):** the Yul-to-Cairo lowering, the Cairo
  printer, class splitting, library linking, the runtime and the
  precompiles are proved in Lean (`hyperdrive prove`, theorem list in
  [docs/proofs.md](docs/proofs.md)). Each build writes the assumptions it
  relies on to `ASSUMPTIONS.md`.
- **OpenZeppelin:** unmodified OpenZeppelin ERC20, ERC721, ERC1155,
  ERC4626, Governor and Timelock compile, and OpenZeppelin ERC20 and ERC721
  scenarios match the EVM call by call
  (`scripts/fetch-oz.sh && hyperdrive test tests/oz`).
- **Class splitting and precompiles:** contracts over Starknet's declare limits (81,920 CASM or Sierra felts, 4,089,446 bytes of class JSON) are split by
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
