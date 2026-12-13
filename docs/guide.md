# hyperdrive guide

hyperdrive compiles Solidity to Starknet. solc turns your contract into
Yul; hyperdrive lowers the Yul to Cairo, one statement at a time, and
reports every place where Starknet behaves differently from the EVM.

- [Quickstart](#quickstart)
- [Foundry tests on Cairo](#foundry-tests-on-cairo)
- [Scenarios](#scenarios)
- [From the EVM to Starknet](#from-the-evm-to-starknet)
- [What is proved, tested and trusted](#what-is-proved-tested-and-trusted)
- [Limitations](#limitations)
- [The command line](#the-command-line)
- [Costs](costs.md), [diagnostics](diagnostics.md) and [proofs](proofs.md)

## Quickstart

Install the CLI and fetch the toolchain:

```sh
curl -fsSL https://hyperdrive.mempoolsurfer.com/install.sh | sh
```

The installer puts `hyperdrive` in `~/.hyperdrive/bin` (or
`$HYPERDRIVE_INSTALL_DIR`) and runs `hyperdrive doctor`. On macOS and Linux
(x86_64 and arm64) it downloads the prebuilt binary from the GitHub release
and checks it against the release's `SHA256SUMS`; elsewhere, or with
`--from-source`, it runs `cargo install`, installing Rust through rustup
first if cargo is missing (it asks before doing so). It does not edit shell
profiles unless given `--modify-path`; it prints the line to add to PATH.
Options: `--version <tag>`, `--from-source`, `-y`, `--no-doctor`,
`--modify-path`, `--help` (pass them as `| sh -s -- --from-source`).
Rerunning it upgrades in place.

From source, with Rust 1.85 or later:

```sh
cargo install --locked --git https://github.com/JorikSchellekens/hyperdrive hyperdrive
hyperdrive doctor
```

`--locked` is required: `Cargo.lock` pins dependency versions the Cairo
compiler needs. In a checkout, `cargo install --locked --path crates/hyperdrive`.

`doctor` downloads solc and the Cairo corelib into `~/.hyperdrive`, once.
The Cairo compiler and a reference EVM (revm) are built in. On a fresh
machine the fetch took 9.1 s (31 MB). Foundry is optional: hyperdrive
brings its own minimal forge-std.

Create a project:

```sh
hyperdrive init my-token
cd my-token
```

```
src/Counter.sol         the contract
src/Counter.scenario    calls to run on Cairo and on the EVM, and compare
test/Counter.t.sol      Foundry tests
foundry.toml            layout and remappings, as forge reads them
hyperdrive.toml         your decisions about EVM differences
```

See what changes on Starknet:

```sh
hyperdrive check src/Counter.sol
```

Run the Foundry tests and the scenario on the compiled Cairo:

```sh
hyperdrive test
```

Call the contract on a local Starknet:

```sh
hyperdrive run src/Counter.sol "increment()" "number()" "bob: setNumber(5)"
```

Price each call in Starknet L2 gas:

```sh
hyperdrive bench src/Counter.scenario
```

Build the deployable class (Sierra and CASM in `out/Counter/`):

```sh
hyperdrive build src/Counter.sol
```

Deploying to a network: `hyperdrive deploy src/Counter.sol --network
sepolia --account <sncast account> --args 5` declares what the network
lacks and deploys; `--dry-run` prints the fee estimates and sends nothing.
See [Deploying](#deploying).

In an existing Foundry project, run `hyperdrive init` in its root. It adds
`hyperdrive.toml` and keeps `foundry.toml`, `src/`, `test/`, `lib/` and the
remappings as they are. `evm_version` in foundry.toml is passed to solc.
`--solc 0.8.x` compiles with another solc release than the pinned one.

## Foundry tests on Cairo

`hyperdrive test` runs every `*.t.sol` file under `test/` (or the paths
you give). Each contract with `test*` functions is compiled by hyperdrive,
together with every contract it creates, and runs on the Cairo VM. The
contracts under test are compiled exactly as for deployment.

```
Ran 4 tests for test/Counter.t.sol:CounterTest on Cairo
[PASS] testFuzz_SetNumber(uint256) (runs: 4, mean steps: 12,569, mean L2 gas: 3.11M)
[PASS] test_EmitsNumberSet() (steps: 12,717, L2 gas: 3.45M)
[PASS] test_Increment() (steps: 10,207, L2 gas: 2.41M)
[PASS] test_RevertWhen_CallerIsNotOwner() (steps: 49,917, L2 gas: 8.31M)
Suite result: ok. 4 passed; 0 failed; 0 skipped; finished in 103.25s
```

The report has the shape of `forge test`. Cairo steps and Starknet L2 gas
take the place of EVM gas. Failures show the decoded revert, and fuzz
failures the input:

```
[FAIL: assertion failed: 115792089237316195423570985008687907853269984665640564039457584007913129639935 >= 1000] testFuzz_Small(uint256) (runs: 2, mean steps: 113,117, mean L2 gas: 14.93M)
        counterexample: testFuzz_Small(115792089237316195423570985008687907853269984665640564039457584007913129639935)
[FAIL: call did not revert as expected] test_ExpectRevertButSucceeds() (steps: 225,996, L2 gas: 27.68M)
[FAIL: NotOwner(0x000000000000000000000000000000000000bEEF)] test_NotOwner() (steps: 13,414, L2 gas: 3.43M)
[FAIL: number after setNumber: 3 != 4] test_WrongNumber() (steps: 199,384, L2 gas: 25.51M)
```

As in Foundry:

- The test contract is deployed by `0x1804c8AB1F12E6bbf3894d4083f33e07309d1f38`
  at `0x7FA9385bE102ac3EAc297483Dd6233D62b3e1496`, and both start with the
  same balance as in forge.
- `setUp()` runs once; every test starts from the state it left.
- `testFail*` passes when it reverts.
- Fuzz tests (`testFuzz_*(uint256 x)` and other functions with arguments)
  run `--fuzz-runs` inputs (default 32): edge values first (0, max, 1),
  then random ones, for every ABI type (`string`, `bytes`, arrays and
  structs included). `vm.assume(false)` discards an input.
- `console.log` output is printed under the test.
- `--match-test` and `--match-contract` select tests.

Cheatcodes:

| Supported | |
|---|---|
| Callers | `prank`, `startPrank`, `stopPrank` (with or without origin) |
| Expectations | `expectRevert()` / `(bytes4)` / `(bytes)`, `expectEmit` (all four forms) |
| Environment | `warp`, `roll`, `chainId`, `deal`, `load`, `store` |
| Keys | `addr`, `sign` (valid low-s signatures; the nonce is derived differently, so the bytes differ from forge's) |
| Assertions | `assertEq`, `assertNotEq`, `assertGt/Ge/Lt/Le`, `assertTrue/False`, `assertApproxEqAbs/Rel`, the `Decimal` variants; for `bool`, `uint256`, `int256`, `address`, `bytes32`, `string`, `bytes` and arrays of the first five. Messages match forge's |
| Other | `label`, `toString`, `assume`, `getBlockTimestamp`, `getBlockNumber`, `computeCreateAddress`, `computeCreate2Address`, `pauseGasMetering`, `resumeGasMetering` |
| forge-std helpers | `makeAddr`, `makeAddrAndKey`, `deal`, `hoax`, `startHoax`, `skip`, `rewind`, `bound` |

Another cheatcode fails the test that reaches it and names it, with the
line that calls it:

```
  hint: vm.etch at test/Fails.t.sol:32:9 is not supported on Cairo yet; tests that reach it fail and name it
...
[FAIL: unsupported cheatcode vm.etch(address,bytes) at test/Fails.t.sol:32:9] test_Etch() (steps: 76,955, L2 gas: 9.35M)
```

Projects with `lib/forge-std` use it. Projects without it use hyperdrive's
minimal forge-std, which has the cheatcodes above and `Test`, `console` and
`console2`. Run `forge install foundry-rs/forge-std` to use the real one,
so that forge can run the same tests.

`hyperdrive test --compare` also runs the test file with `forge test` and
shows forge's verdict and EVM gas next to each test:

```
[PASS] test_Increment() (steps: 10,207, L2 gas: 2.41M)  forge: PASS, EVM gas 11405
...
forge disagrees on 1 of 9 tests: FailsTest:test_Etch()
```

OpenZeppelin v5.1.0's own Foundry tests, with forge-std 1.17.0, 3 fuzz
runs each: 144 of 156 tests pass on Cairo. Packing (90), SlotDerivation
(13), Math (15 of 18), SignedMath (7), ShortStrings (5), Checkpoints (6),
Heap (2), Governor (2), ERC2771Forwarder (2), Arrays (1) and Create2 (1)
pass. The rest:

- Math: 3 tests expect a revert from an internal library call
  (`vm.expectRevert` followed by no external call). Current forge rejects
  this by default too.
- ERC721Consecutive (5): batch minting is allowed only during construction,
  detected with `address(this).code.length == 0`. On Starknet a contract
  has code while its constructor runs (HD0140), so the mint reverts with
  `ERC721ForbiddenBatchMint()`.
- Base64 (2) and P256 (2): `vm.toBase64` and `vm.signP256` are not
  supported yet; the tests fail and name them.
- Clones: its test reads a clone's bytecode with `extcodecopy`. This
  result was recorded before clones were supported: since 2026-12-11 a
  clone is an HdClone whose code reads as its EVM runtime code (HD0175), so
  this test needs a rerun. The ERC4626 property tests compile but take too long on the
  debug build to finish here.

## Scenarios

A scenario is a list of calls next to the contract (`src/Counter.scenario`
for `src/Counter.sol`). `hyperdrive test` runs each call on the compiled
Cairo and on the EVM (revm), on solc's optimized and unoptimized Yul, and
compares returns, reverts, events, every storage slot and every balance.

```
deploy Token("Hyper", "HYP", 1000) as token   # constructor args, instance name
deploy PriceFeed(5) as feed at FEED           # place at a [links] address
transfer(bob, 100)                            # call the last deployed instance
bob: token.approve(alice, 5)                  # sender and instance
deposit{value: 1 ether}()                     # attach value
from erin                                     # erin signs with an Ethereum key
erin signs token.permit(bob, 300, 1800000000) # an EIP-2612 permit, signed by erin
roll 5000                                     # set the block number on both chains
warp 1700000600                               # set the block timestamp on both chains
attach Impl at proxy as p                     # call `proxy` with Impl's ABI (a proxy)
```

Both chains start at block 1, timestamp 1,700,000,000.

Accounts `alice`, `bob`, `carol`, `dave` and `erin` each start with 100
ether. `hyperdrive run` and `hyperdrive diff` take the same steps on the
command line. A contract a call creates gets a name of its own (`pool`,
`pool2`, ...); a code-data contract (HD0176) is `codedata`, `codedata2`,
...

## Deploying

```sh
# once: a network and an account (sncast's accounts file, or --keystore)
cat >> ~/.hyperdrive/networks.toml <<'TOML'
[networks.sepolia]
rpc = "https://starknet-sepolia.drpc.org"
TOML

hyperdrive deploy src/Counter.sol --network sepolia --account me --args 5 --dry-run
hyperdrive deploy src/Counter.sol --network sepolia --account me --args 5
hyperdrive call src/Counter.sol "count()" --network sepolia
hyperdrive invoke src/Counter.sol "add(10)" --network sepolia --account me --dry-run
hyperdrive invoke src/Counter.sol "add(10)" --network sepolia --account me
```

The first deploy on a network also deploys the alias registry (HdRegistry)
and declares the shared classes (precompiles, the typed ABI codec); later
deploys reuse them, and networks.toml records where they are. Each deploy is
recorded in `out/<Name>/deployments.json`, which `call` and `invoke` read.
A native link with an adapter (`[links]`, below) is set up by the deploy
itself: the adapter class is declared and, from the registry admin's
account, the alias is linked in the deployment's transaction.
`invoke --dry-run` simulates the call and prints its fee estimate.
`--network devnet` talks to a local `starknet-devnet --seed 0`, with
`--account devnet`.

Fees: declaring a class costs STRK in proportion to its size, about 0.72
to 0.88 STRK per 1,000 CASM felts on Sepolia and mainnet
([costs](costs.md#declaring-classes)); run `--dry-run` first. Calls cost
far less (an ERC20 transfer, PEPE's: 0.028 STRK).

Public RPC endpoints balance requests over nodes that can lag one another
by a block; `deploy` and `invoke` wait for each transaction to settle and
resend on a stale nonce. An RPC without `starknet_simulateTransactions`
still works: `invoke` checks for a revert with a fee estimate instead.

## From the EVM to Starknet

| EVM | On Starknet with hyperdrive |
|---|---|
| 160-bit addresses | Kept. A registry gives every contract its EVM CREATE address as an alias. An account is the low 160 bits of its Starknet address; with `ethereum_accounts = true`, accounts with an Ethereum key are seen at the address they claimed ([addresses](#addresses)) |
| Hard-coded addresses | `[links]` in `hyperdrive.toml`: deploy a translated contract at the alias, or point it at an existing Starknet contract |
| `msg.value`, balances | The network's value token (STRK by default; set once per registry), moved by approve and pull. Paid only to contracts and known accounts ([limitations](#limitations)) |
| Storage | One felt per EVM word below 2^251 at a Poseidon-derived key; larger words take two |
| Events | Starknet events: topics in the keys, data in the data |
| `call`, `staticcall` | Calls between hyperdrive contracts, with EVM return and revert data |
| `delegatecall` | The target's class runs on the caller's storage (library call); proxies work |
| Linked libraries | Each library is its own class; calls to it run that class by library call on the caller's storage. `deploy` declares it, nothing is deployed |
| `a.code`, `extcodehash` | An address without a hyperdrive contract has no code (empty, keccak256("")); a contract's code is not EVM bytecode (HD0141, HD0142) |
| `block.prevrandao` | The Starknet block hash 10 blocks back: not randomness (HD0155) |
| `new`, `create2` | Deploys the child's declared class at the address CREATE or CREATE2 would give it |
| Native Cairo contracts | A link with `adapter = "IFace"` calls them through a generated adapter |
| Precompiles | Every Osaka precompile, with the EVM's results: ecrecover, sha256, ripemd160, identity, modexp, bn254, blake2f, KZG point evaluation, bls12-381, P256VERIFY |
| `selfdestruct` | Cancun semantics: the balance goes to the beneficiary |
| Large contracts | Starknet limits a class to 81,920 CASM felts, 81,920 Sierra felts and 4,089,446 bytes of class JSON. `build` splits a larger contract by function selector into classes that call each other by library call |
| `block.*`, `gasleft`, ... | Reported by `check`. Divergent ones need an acknowledgement, blocked ones a source change ([diagnostics](diagnostics.md)) |

`hyperdrive build` writes `ASSUMPTIONS.md` next to the class: the mapped
behaviours and your acknowledgements that the build relies on.

## Addresses

Solidity sees 160-bit addresses; Starknet addresses have 251 bits. The
`HdRegistry` (one per network) gives every compiled contract a 160-bit
alias: the address the EVM's CREATE or CREATE2 would give it, so
`address(this)`, `new` and CREATE2 predictions match Ethereum. Accounts
are mapped by the `[addresses]` section of `hyperdrive.toml`:

| Setting | msg.sender, tx.origin, address arguments of an account | Cost |
|---|---|---|
| default | the low 160 bits of its Starknet address | no registry call for the transaction's account |
| `ethereum_accounts = true` | the Ethereum address it claimed in the registry, else its low 160 bits | one registry call per lookup |

An account controlled by an Ethereum key can `claim` its Ethereum address
in the registry (an EIP-191 signature over its Starknet address). With
`ethereum_accounts = true` the contract sees it there everywhere, so
allowlists, balances and signatures made on Ethereum keep working for it.
By default claims are ignored: signatures still recover Ethereum addresses
(permits and meta-transactions work), but the signer's account is not its
Ethereum address as `msg.sender`, so tokens held by the Ethereum address
move only by signature. `hyperdrive check` notes this (HD0104) where a
contract both recovers signers and reads `msg.sender`.

Contracts can also be seen at the low 160 bits of their Starknet address
instead of their CREATE address: `contract_aliases = "starknet"`. Then no
`msg.sender` or address argument needs the registry, but `new` and CREATE2
return those bits, not the EVM's addresses: code that computes a CREATE2
address the EVM way gets HD0169 (divergent), and assumption A-LOW160
(distinct Starknet addresses have distinct low 160 bits) is recorded.

| Setting | Contracts are | Registry calls to map a Starknet address |
|---|---|---|
| default | their CREATE or CREATE2 address | one per contract caller and per address argument |
| `contract_aliases = "starknet"` | the low 160 bits of their Starknet address | none (claims off) |

Contracts on one network built with different settings disagree about a
claimed account: a default contract sees it at its low 160 bits, an
`ethereum_accounts` contract at its Ethereum address. Tokens sent to one of
those addresses are not visible under the other.

In scenarios, `erin` has an Ethereum key and claims her address. By
default `erin` in arguments is her Ethereum address and `erin: ...` sends
from her account's low 160 bits; with `ethereum_accounts = true` both are
her Ethereum address.

## Native tokens (STRK, ETH, USDC)

Solidity contracts use Starknet's own STRK, ETH and USDC as ordinary
ERC20s. `registry/native/sepolia.toml` holds the links (EVM alias = the
token's low 160 bits, a generated adapter for `INativeERC20`):

| Token | EVM address in Solidity | Starknet address | Decimals |
|---|---|---|---|
| STRK | 0xEe98Ffb20C31f5cD61d6AB07201858F4287C938d | 0x04718f5a...4287c938d | 18 |
| ETH | 0xd3fCc84644dDD6b96F7C741B1562B82f9e004DC7 | 0x049d3657...f9e004dc7 | 18 |
| USDC (Circle) | 0xAa2A86c848e9d392bb0E3e237C008674fEeD8343 | 0x0512feac...4feed8343 | 6 |

Include it from your `hyperdrive.toml` (only its `[links]` are merged; an
entry of your own with the same name wins):

```toml
include = ["../path/to/registry/native/sepolia.toml"]
```

Then `IERC20(0xEe98...938d).transferFrom(msg.sender, address(this), amt)`
pulls STRK. The rules:

- Approve the contract's Starknet address on the token itself (the
  site's EIP-1193 provider does this when a dapp calls `approve` on the
  token's EVM address). The contract's adapter calls the token's
  `transfer_from`, so the token sees the contract as the spender.
- An address argument becomes a Starknet address through the registry
  (contracts, claimed accounts), else it is the transaction's account if
  the low 160 bits match, else the number itself if a contract is
  deployed there. Otherwise a transfer or approve reverts with
  `hd: unknown account`: tokens sent to the alias's number would be lost.
  So `msg.sender` (the user) can be paid and charged, a third account that
  never registered cannot be paid. Views read such an address as is.
- `balanceOf`, `allowance`, `totalSupply` and `decimals` read the token.
  `name` and `symbol` return ByteArrays and are read by the provider, not
  through the adapter.
- The site reads the token's Transfer and Approval events as the EVM logs
  of its alias.

Proved in Lean (Registry.lean, `hyperdrive prove`): the adapter passes on
only an address the registry, the transaction or a deployed contract ties
to the alias (`adapter_sound`), and the transaction's account resolves back
from its alias at any size (`resolve_tx_account`), assuming no one
registered its low 160 bits as an alias (A-ALIAS).
Measured cost (`hyperdrive bench`): a call that maps an unregistered
account alias costs 17k to 18k more L2 gas than before (Bank `poke(dave)`
622k -> 640k, Piggy `withdraw` 1574k -> 1591k); other calls change by
under 1k.

Setup on a network, as the registry admin (declares three adapter classes,
links the aliases; no contract is redeployed):

```sh
hyperdrive deploy registry/native/src/NativeTokens.sol --network sepolia --account <admin> --dry-run
```

`crates/hyperdrive/tests/fork_native.rs` runs a Morpho Blue market (STRK
collateral, ETH loan) and a Uniswap v4 ETH/STRK pool with the real tokens
on a devnet fork of Sepolia:

```sh
cargo test -p hyperdrive --test fork_native -- --ignored --nocapture
```

## hyperdrive.toml

`hyperdrive.toml` sits at the project root (it is found from the compiled
file upward) and records the decisions the build relies on. Every section
is optional.

```toml
[acknowledge]            # divergent findings you accept, with a reason
HD0151 = "deadlines are in hours; Starknet block times are fine for that"

[links]                  # hard-coded addresses the code calls
FEED = { evm = "0x5f4e...8419", translate = "PriceFeed" }          # deploy a compiled contract there
STRK = { evm = "0x4718...5cd6", native = "0x04718f...", adapter = "IStarkToken" }  # an existing Cairo contract

[addresses]              # how Starknet addresses become 160-bit addresses
ethereum_accounts = false   # true: accounts are seen at their claimed Ethereum address
contract_aliases = "create"  # "starknet": contracts are the low 160 bits of their Starknet address

[abi]
typed = true             # typed Starknet entry points next to __evm_call

[storage]
slots = "auto"           # "keccak": keep solc's keccak256 mapping slots (no Poseidon slots)

[split]
main = ["transfer(address,uint256)"]   # functions kept in the main class when a contract is split
# max_class_bytes = 3_000_000          # split until each class's Sierra class JSON is at most this many bytes

[create]                 # creation from stored creation code (BaseSplitCodeFactory, HD0177)
stored = ["PendleMarketV7"]   # contracts whose creation code reaches create as raw init code

[precompiles]
proved_g2 = false        # true: subgroup checks by [r] q = O and MAP_FP2_TO_G2 by [h_eff] (dearer; both modes are proved)
```

`[precompiles] proved_g2 = true` makes the bls12-381 and bn254 precompiles
compute the definitions: G1MSM, G2MSM, PAIRING_CHECK, KZG point evaluation
and the bn254 pairing (0x08) test [r] q = O for each point, and
MAP_FP2_TO_G2 multiplies by h_eff. The default uses the endomorphism
checks and the h(psi) cofactor clearing. Both modes are proved in Lean
with no hypothesis to compute the definitions (see below), so the proved
mode is not needed for the proofs. Both modes give the EVM's results on
the test vectors.
Measured L2 gas (`hyperdrive bench`), default -> proved:

| Call | Default | Proved |
|---|---|---|
| MAP_FP2_TO_G2 | 10.35M | 68.4M |
| G1MSM, one pair | 5.23M | 17.4M |
| G2MSM, one pair | 8.62M | 31.3M |
| PAIRING_CHECK, two pairs | 71.2M | 141.0M |
| KZG point evaluation | 79.2M | 103.6M |
| bn254 pairing (0x08), two pairs | 87.3M | 127.4M |

## What is proved, tested and trusted

`hyperdrive prove` checks the Lean 4 proofs (no `sorry`, standard axioms
only). With a contract, it writes `out/<Name>/CERTIFICATE.md`. The full
list of theorems, per component and per precompile, is in
[proofs.md](proofs.md).

Proved in Lean 4:

- The lowering: every execution of a Yul statement, function or program is
  matched by its Cairo lowering, for any meaning of the builtins.
- The passes before the lowering (constant folding, memory forwarding,
  scratch store elimination and the others), as whole-program
  transformations composed with the lowering.
- The Cairo printer: the printed code runs as its Cairo-Core statement.
- Class splitting and outlining: each call reaches the class that serves
  its selector and has the unsplit contract's outcome.
- Library linking, and delegatecall to a linked library.
- The runtime: 256-bit word arithmetic, memory, keccak256 and storage,
  call boundaries, call frames, CREATE and CREATE2, the alias registry,
  the typed ABI codec, value transfers and the environment builtins.
- The precompiles: each one has theorems for its routine; the remaining
  gaps (the sha256 and secp256k1/r1 syscalls, which are trusted) are
  listed per precompile in [proofs.md](proofs.md#precompiles).

Tested against revm, not proved: every example and the OpenZeppelin
tests. The Lean models are also differentially checked against the Rust
compiler and the Cairo runtime
(`cargo test -p hd-lower --test lean_diff`, `cargo test -p hd-cairo --test lean_diff`).

Trusted: solc, the Yul parser, the Cairo compiler (that it runs the printed
Cairo as the proof's model of it says), the Sierra-to-CASM compiler and the
Starknet OS.

Assumed, per contract: the mapped behaviours and acknowledged divergences
listed in its certificate.

## Limitations

- Gas: Starknet charges in L2 gas, not EVM gas. `gasleft()` returns the
  fixed value 2^64 - 1 (HD0150), so code that compares it against a
  threshold always takes the large-gas branch.
- Blocked operations: `callcode` (HD0167), runtime code introspection
  (`codecopy` of the runtime, `codesize`: HD0180), `verbatim` (HD0181),
  precompiles from forks after Osaka (HD0168) and hard-coded addresses
  with no `[links]` entry (HD0172). `check` reports each at its line; the
  source (or, for HD0172, `hyperdrive.toml`) must change.
- Divergent operations, which build once acknowledged in `hyperdrive.toml`:
  `extcodecopy` reads zero bytes, since hyperdrive contracts have no EVM
  bytecode (HD0142); `block.prevrandao` is the Starknet block hash 10
  blocks back, which is not randomness (HD0155).
- Value to accounts (HD0112): a contract pays native value (`call{value:
  v}`, `transfer`, `selfdestruct`) to an address without a contract only
  if it is a known Starknet account: the transaction's sender, an account
  that registered its low 160 bits (one call to the registry,
  `register_account()`), an account that claimed its Ethereum address
  (with `ethereum_accounts = true`), or an account deployed at exactly
  its 160-bit address. A Starknet account
  is seen at the low 160 bits of its address, which do not determine the
  account, so any other recipient makes the payment fail (`call` returns
  false, `transfer` reverts) rather than lose the value. A marketplace
  paying a seller who is not the buyer, or a vault withdrawing native
  value to another receiver, reverts until the receiver has registered.
- `addr.code.length` is non-zero only for hyperdrive contracts: Starknet
  accounts read as EOAs, and so do native Starknet contracts and smart
  wallets, which have code on Ethereum (HD0143).
- `block.number` follows Starknet's block cadence (HD0151).
- Cost: measured with `hyperdrive bench` against OpenZeppelin Contracts for
  Cairo 4.0.1, an ERC20 `transfer` costs 0.76M L2 gas through the raw
  `__evm_call` entry point and 1.01M through the typed one, against 0.58M
  native. Declaring a class costs STRK in proportion to its size
  ([costs](costs.md)).
- Foundry tests: the cheatcodes listed above. No invariant tests, no
  `vm.etch`, `vm.mockCall`, `vm.recordLogs`, `vm.snapshot`, forking or
  `vm.ffi`. Fuzzing is random with edge values, without forge's
  dictionary of values seen during the run, and without shrinking.
- Compile time: the Cairo compiler takes most of it. `test/Token.t.sol`
  (the test contract and Token) compiled in 50 s on the development
  machine, under load.

## The command line

Every subcommand has `--help` with examples.

| Command | What it does |
|---|---|
| `hyperdrive init [dir]` | Create a project, or set up an existing Foundry project |
| `hyperdrive doctor` | Check and fetch the toolchain; say what the current directory needs |
| `hyperdrive check <file.sol>` | Every environment dependency, at the Solidity line |
| `hyperdrive explain [CODE]` | What a diagnostic means and what to do |
| `hyperdrive yul <file.sol>` | The Yul that hyperdrive compiles |
| `hyperdrive build <file.sol>` | The deployable class in `out/<Name>/`, with `ASSUMPTIONS.md` |
| `hyperdrive run <file.sol> <calls...>` | Deploy locally and call |
| `hyperdrive diff <file.sol> <calls...>` | The same, also on the EVM, compared call by call |
| `hyperdrive test [paths]` | Foundry tests and scenarios on Cairo |
| `hyperdrive bench [paths]` | L2 gas per call, class sizes, native baselines |
| `hyperdrive deploy <file.sol>` | Declare what the network lacks and deploy; `--dry-run` estimates fees |
| `hyperdrive call <file.sol> <call>` | Call a view on the deployed contract |
| `hyperdrive invoke <file.sol> <call>` | Send a transaction to it: simulated first, events and reverts decoded |
| `hyperdrive prove [file.sol]` | Check the Lean proof; write a contract's certificate |
| `hyperdrive verify <eth address>` | Rebuild a Sourcify-verified contract; with `--starknet`, compare with a deployment; `--attest` records it |
| `hyperdrive attestations show <address>` | Attestations of an Ethereum or Starknet address on a network |
| `hyperdrive completions <shell>` | Shell completions (bash, zsh, fish, elvish, powershell) |

- `--json` on `check`, `test`, `bench` and `verify` prints machine-readable results
  on stdout. Progress stays on stderr.
- Exit codes: 0 success; 1 the command ran and found a problem (a failing
  test, an EVM mismatch, a blocking finding); 2 bad usage; 3 the command
  could not run (missing file, solc error, toolchain or network problem).
- Colors are on in a terminal and off when piped. `NO_COLOR=1` or
  `--color never` turns them off.
- `HYPERDRIVE_HOME` moves `~/.hyperdrive`.

Completions, for example for zsh:

```sh
hyperdrive completions zsh > ~/.zfunc/_hyperdrive
```
