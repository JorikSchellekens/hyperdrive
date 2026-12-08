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
- [Costs](costs.md) and [diagnostics](diagnostics.md)

## Quickstart

Install the CLI (Rust 1.85 or later) and fetch the toolchain:

```sh
cargo install --path crates/hyperdrive
hyperdrive doctor
```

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
- Clones: its test reads a clone's bytecode with `extcodecopy` (HD0142,
  divergent): a hyperdrive contract's code reads as zero bytes, so those
  checks cannot match the EVM. The ERC4626 property tests compile but take too long on the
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
```

Both chains start at block 1, timestamp 1,700,000,000.

Accounts `alice`, `bob`, `carol`, `dave` and `erin` each start with 100
ether. `hyperdrive run` and `hyperdrive diff` take the same steps on the
command line.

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
far less (a PEPE transfer: 0.028 STRK).

Public RPC endpoints balance requests over nodes that can lag one another
by a block; `deploy` and `invoke` wait for each transaction to settle and
resend on a stale nonce. An RPC without `starknet_simulateTransactions`
still works: `invoke` checks for a revert with a fee estimate instead.

## From the EVM to Starknet

| EVM | On Starknet with hyperdrive |
|---|---|
| 160-bit addresses | Kept. A registry gives every contract its EVM CREATE address as an alias. An account is the low 160 bits of its Starknet address; with `ethereum_accounts = true`, accounts with an Ethereum key are seen at the address they claimed ([addresses](#addresses)) |
| Hard-coded addresses | `[links]` in `hyperdrive.toml`: deploy a translated contract at the alias, or point it at an existing Starknet contract |
| `msg.value`, balances | The network's value token (STRK by default; set once per registry), moved by approve and pull |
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
| Large contracts | Starknet limits a class to 81,920 CASM felts. `build` splits a larger contract by function selector into classes that call each other by library call |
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

`hyperdrive prove` checks the Lean proofs (no `sorry`, standard axioms
only). With a contract, it writes `out/<Name>/CERTIFICATE.md`.

Proved:

- The lowering: every execution of a Yul statement, function or program is
  matched by its Cairo lowering, for any meaning of the builtins.
- The runtime's 256-bit word arithmetic equals the Yellow Paper's
  definitions.
- Memory: `mload`, `mstore`, `mstore8` and the byte copies behind
  `calldatacopy`, `returndatacopy`, `codecopy` and `mcopy` read and write
  exactly the EVM's bytes.
- keccak256 hashes exactly the memory bytes; storage behaves as the EVM's
  word map (assuming Poseidon is collision resistant).
- Calldata, returndata, revert data and event data cross a Starknet call
  unchanged; call frames, rollback, CREATE and CREATE2 addresses and nonces
  behave as on the EVM.
- Splitting a contract into classes and outlining functions keep
  behaviour: each call reaches the class that serves its selector and has
  the unsplit contract's outcome (including that every dispatcher switch
  the build recognises, through variables, constants and one-line
  functions, computes the selector), and an outlined function gets and gives
  back the whole frame (assuming the Starknet OS runs a library call in the
  caller's context and returns its result or panic data unchanged).
- Linked libraries: replacing `linkersymbol` by the library's address
  keeps every execution; the generated table finds each library's class
  (the build fails if two library addresses collide); and a delegatecall
  to a library has the EVM DELEGATECALL outcome of its code run in the
  caller's context (assuming no contract alias equals a library address).
- The passes before the lowering, as whole program transformations:
  constant folding (with its evaluator equal to the Yellow Paper), the
  condition shortcuts of the lowering, the analysis that lets functions
  which cannot halt successfully drop `Result`, memory forwarding and dead
  scratch store elimination, and all of them composed with the lowering.
  Their fixed-point loops (halts, write summaries, scratch summaries) are
  proved to finish within their round bounds and to return what the Rust
  loops return. Each pass runs only when its input passes a
  well-formedness check (Yul scoping, no function named like a builtin,
  the free pointer setup), proved to imply what the pass needs; the build
  fails when solc's Yul does not pass it.
  The builtin properties the passes rely on (folded builtins are pure,
  which builtins halt successfully, memory laws, which bytes a builtin
  reads and writes) are proved from the runtime transcriptions; they stay
  assumed for builtins without a transcription, for keccak256's input
  model, and for mload's out-of-gas halt at offsets of 2^31 or more.

- The typed ABI: the codec (HdAbi) and the static fast path write exactly
  solc's ABI encoding of the arguments and read results back into their
  Serde felts, for every supported type; both paths agree.
- Value transfers (with failure and rollback), the environment and call
  builtins, and the precompile routing; modexp, blake2f, ripemd160 and
  ecAdd equal their EIPs (the bn254 p and r are proved prime), and
  ecrecover, sha256, P256VERIFY, ecMul, ecPairing, KZG point evaluation
  and the BLS12-381 precompiles check and encode their inputs and outputs
  as the EIPs say.
- The modular-arithmetic circuits (transcribed gate by gate from
  rt/pairing.cairo, rt/bls.cairo and rt/precompile.cairo): for bn254 and
  bls12-381, the Fp12 product, conjugation and Frobenius are the tower
  field's operations, the G1 doubling and addition circuits are the
  chord-tangent rules and keep points on the curve, and each Miller
  doubling and addition step is the tangent or chord rule on the twist
  times the line through the point and keeps the point on the twist (a
  ring identity over Fp2, checked by a reflective commutative-ring
  normalizer, proofs/Hyperdrive/Ring.lean); the ecdsa circuits behind ecrecover
  and P256VERIFY are chains of chord and tangent steps that keep points on
  the curve. The base fields of bn254, bls12-381, secp256k1 and secp256r1
  are proved prime.
- The final exponentiations (transcribed 1:1: the Fp12 inverse,
  Granger-Scott and Karabina cyclotomic squarings, the sliding-window
  exp_x; differentially tested against the Cairo on 20 seeded cases,
  each of 7 mutated transcriptions detected:
  `cargo test -p hd-cairo --test final_diff`) compute f^((p^12 - 1)/r)
  for bn254, and its cube for bls12-381,
  so each result is 1 exactly when f^((p^12 - 1)/r) is. The bls12-381
  hash-to-curve maps are RFC 9380's: simplified SWU over Fp and Fp2, the
  11- and 3-isogenies (onto the curve and the twist), the square roots,
  psi and the endomorphism checks. The bls12-381 G2 operations (g2_add,
  g2_neg, the [|x|] chain, g2_mul, psi) are the group law of the twist,
  and map_g2's cofactor clearing is RFC 9380's h(psi)
  (`BlsG2.clearG2_poly`), which is [h_eff] Q (`clearG2_heff`). psi's
  Frobenius relation and the twist's group order, which that step
  needs, are proved by kernel-checked certificates (`BlsG2.psiFrob`,
  `BlsG2.orderE2`): E2(Fp2) is spanned by two points of known order and
  has at most 2 p^2 + 1 points.
- The default subgroup checks are true exactly when [r] q = O, the
  definition: bls12-381 `in_g1` (`G1Bls.inG1_iff`) and `in_g2`
  (`G2SubBls.inG2_iff`), bn254 `in_subgroup` (`G2SubBn.inSubgroup_iff`).
  They are the endomorphism tests of Scott and El
  Housni-Guillevic-Piellard (`G2SubBls.inG2_spec`,
  `G2SubBn.inSubgroup_spec`), proved equivalent to order r here.
  G2MSM's scalar multiplication (GLS, using psi(q) = [x] q) is [s] q on
  G2 (`BlsG2.g2Smul_eq`).
- The proved mode (`[precompiles] proved_g2 = true`) computes the
  definitions directly: its subgroup checks are true exactly when
  [r] q = O (`G1Bls.inG1R_iff`, `G2SubBls.inG2R_iff`,
  `G2SubBn.inSubgroupR_iff`; g1_add and g2_add are the group law and
  the double-and-add loop is [s] q), and its MAP_FP2_TO_G2 is [h_eff]
  of the isogeny's point, RFC 9380's clear_cofactor
  (`BlsG2.mapG2Heff_some`), the same point as the default's
  (`BlsG2.mapG2Heff_eq_mapG2`).
- The Miller loops (transcribed 1:1, and differentially tested against
  the Cairo: `cargo test -p hd-cairo --test pairing_diff`): after the
  final exponentiation the Cairo value equals the product of the
  textbook Miller functions (bn254: Aranha et al. Algorithm 1 over the
  NAF of 6u + 2 with the two Frobenius lines; bls12-381: f_{|x|,Q}(P)),
  so `final_exp(miller(pairs)) = 1` is EIP-197's and EIP-2537's pairing
  check (`MillerFinal.bn_check`, `bls_check`).
- The bls12-381 Miller loop and Fp12 inverse never fail on valid inputs:
  for pairs with y_P != 0 and Q on the twist with [r] Q = O, every
  tangent and chord the loop computes is defined (the loop's point is
  [k] Q for k <= |x| < r, so it is never O, never 2-torsion and never
  +-Q for 1 < k; `BlsMillerOk.cairoMillerOf_ok`), and its value is a
  unit of Fp12 (lines have w^3 coefficient 1). The inverse gate's
  argument is the norm of f to Fp, nonzero for f != 0 because N(xi) = 2
  is neither a square nor a cube mod p (`F12Norm.inv12Arg_ne`). So
  PAIRING_CHECK and KZG are their pairing equations with no hypothesis
  (`BlsEasyOk.bls_check_valid`, `BlsEasyOk.accepts_valid`).
- The bn254 Miller loop and Fp12 inverse never fail on valid inputs: for
  pairs with P on y^2 = x^3 + 3 (so y_P != 0: -3 is not a cube mod p,
  `BnMillerOk.y_ne`) and Q on the twist with [r] Q = O, the loop's point
  over the NAF digits of 6u + 2 is [k] Q with 1 <= k < 2^70 < r, so every
  tangent, chord with Q and chord with -Q is defined; the two Frobenius
  lines meet [6u + 2] Q, pi(Q) = [p mod r] Q and -pi^2(Q), which are never
  equal or opposite (kernel-checked; `BnMillerOk.cairoMiller_spec`). The
  value is a unit of Fp12, and N(xi) = N(9 + u) = 82 is neither a square
  nor a cube mod p, so `easy`'s inverse succeeds. ECPAIRING is its pairing
  equation with no hypothesis (`BnMillerOk.bn_check_valid`,
  `BnMillerOk.bn_check_curve`).
- Scalar multiplication: the affine group law is associative on every
  nonsingular curve (`EcGroup.assoc`), so ecMul's window loop returns
  (s mod r) P, and the ecdsa Straus loop of ecrecover and P256VERIFY
  returns u1 G + u2 Q, whenever their circuits succeed (both transcribed
  1:1; the constant tables j G match the Cairo,
  `cargo test -p hd-cairo --test ecdsa_gtable`, and are checked by the
  kernel). The group law's closure and commutativity are proved.
- Exceptional steps: for a point of prime order r, ecMul's loop never
  doubles a point with y = 0 or adds two points with the same x
  (`EcScalar.Bn.g1smul_total`: (s mod r) P with no condition on the
  circuits). The ecdsa Straus loops can meet such a step (Q = G,
  u1 = u2 = 1); ecrecover and P256VERIFY then use the secp256k1/r1
  syscalls, so their point is u1 G + u2 Q for every input
  (`EcStraus.k1_sel`, `r1_sel`).
- Outlining's frame invariants hold for the memory, calldata, code,
  returndata, keccak256 and halt builtins (the other builtins are
  assumed to keep them: A-OUTLINE-RT).
- Outlining's frame invariants hold for all 91 builtins the lowering
  accepts, transcribed from the runtime with Starknet left arbitrary
  (A-OUTLINE-RT is now only that the transcriptions match the runtime,
  which is differentially checked).

Tested against revm, not proved: every example and the OpenZeppelin
tests. The sha256 and secp256k1/r1 operations are Starknet syscalls
(trusted).

The Cairo printer is proved, not only tested: the printed surface code runs
as its Cairo-Core statement, ending in the same world state with Yul
variables in their mangled names (`Surface.print_ok`), and mangling is
injective and avoids Cairo keywords and runtime names
(`Surface.text_injective`, `text_not_reserved`, `fn_not_reserved`). That
the Cairo compiler runs the printed text as its surface code is trusted
(below).

Transcribed and differentially checked: the Lean lowering and printer print
random Yul programs to the same text as the Rust compiler; the Lean word,
memory, keccak, storage, call boundary, alias registry and create models
agree with the Cairo runtime (and a deployed registry) on random and edge
inputs
(`cargo test -p hd-lower --test lean_diff`, `cargo test -p hd-cairo --test lean_diff`).

Trusted: solc, the Yul parser, the Cairo compiler (that it runs the printed
Cairo as the proof's model of it says), the Sierra-to-CASM compiler and the
Starknet OS.

Assumed, per contract: the mapped behaviours and acknowledged divergences
listed in its certificate.

Per precompile (default mode; the proved mode, `[precompiles] proved_g2
= true`, swaps the subgroup checks for `G1Bls.inG1R_iff`,
`G2SubBls.inG2R_iff`, `G2SubBn.inSubgroupR_iff` and MAP_FP2_TO_G2 for
`BlsG2.mapG2Heff_some`). The routing to each routine is
`Wrappers.route_eq`. The theorems are about the Lean transcriptions of
the Cairo routines (written 1:1; the circuits are generated and checked
fresh by `cargo test -p hd-cairo --test circuits_lean`). Where a row
lists several theorems they cover the routine's steps in order; only
ecAdd, modexp, blake2f and ripemd160 are stated as one theorem from
input bytes to output bytes.

| Address | Precompile | Theorems | Remaining gap |
|---|---|---|---|
| 0x01 | ECRECOVER | `Wrappers.ecrecover_guard`, `Wrappers.u1_eq`, `EcStraus.k1_mul2_eq`, `EcStraus.k1_gt_eq`, `EcStraus.k1_sel`, `Wrappers.eth_address_eq` | trusted: the secp256k1 syscalls (R from r and v; the fallback on an exceptional step), corelib `u256_inv_mod` and `u256_mul_mod_n`, the keccak syscall |
| 0x02 | SHA256 | `Wrappers.sha256_out` | trusted: the sha256 syscall (the compression function) |
| 0x03 | RIPEMD160 | `Ripemd.ripemd160_eq` | none |
| 0x04 | IDENTITY | `Wrappers.identity_eq` | none |
| 0x05 | MODEXP | `Modexp.modexp_eq` | moduli above 32 bytes are not supported (the call fails); length words and offsets must fit 32 bits |
| 0x06 | ECADD | `Bn254.ecAdd_eq`, `Bn254.point_eq` | none |
| 0x07 | ECMUL | `Guards.ecMul_eq`, `Guards.nibbles_eq`, `Guards.schedule_eq`, `EcScalar.Bn.g1smul_total` | none |
| 0x08 | ECPAIRING | `Guards.Pairing.pairing_eq`, `G2SubBn.inSubgroup_iff`, `MillerFinal.bn_check`, `BnMillerOk.cairoMiller_spec`, `BnMillerOk.bn_check_valid`, `BnMillerOk.bn_check_curve` | none |
| 0x09 | BLAKE2F | `Blake2f.blake2f_eq` | none |
| 0x0a | KZG point evaluation | `Guards.Kzg.kzg_pre_eq`, `Guards.Kzg.compressed_eq`, `KzgProof.decompress_none`, `KzgProof.decompress_some`, `KzgProof.big_rep`, `G1Bls.inG1_iff`, `G1Bls.g1Smul_eq`, `BlsG2.g2Smul_eq`, `KzgProof.gG2_r`, `KzgProof.pmy_eq`, `KzgProof.xmz_eq`, `KzgProof.accepts_iff`, `BlsEasyOk.accepts_valid`, `Guards.Kzg.kzg_out` | trusted: the sha256 syscall |
| 0x0b | G1ADD | `Guards.Bls.read_fp_eq`, `BlsTower.g1_curve_eq`, `G1Bls.g1Add_eq`, `Guards.Bls.push_fp_eq` | none |
| 0x0c | G1MSM | `Guards.Bls.records_eq`, `G1Bls.inG1_iff`, `G1Bls.g1Smul_eq`, `G1Bls.msm_fold` | none |
| 0x0d | G2ADD | `Guards.Bls.read_fp_eq`, `BlsTower.g2_curve_eq`, `BlsG2.g2Add_eq` | none |
| 0x0e | G2MSM | `Guards.Bls.records_eq`, `G2SubBls.inG2_iff`, `BlsG2.g2Smul_eq`, `BlsG2.msm_fold` | none |
| 0x0f | PAIRING_CHECK | `Guards.Bls.records_eq`, `G1Bls.inG1_iff`, `G2SubBls.inG2_iff`, `MillerFinal.bls_check`, `BlsMillerOk.cairoMillerOf_ok`, `BlsEasyOk.bls_check_valid` | none |
| 0x10 | MAP_FP_TO_G1 | `BlsMapDriver.mapSwu1_spec`, `BlsMapDriver.mapIso1_spec`, `G1Bls.mapG1_some` | none |
| 0x11 | MAP_FP2_TO_G2 | `BlsMapDriver.mapSwu2_spec`, `BlsMapDriver.mapIso2_spec`, `BlsG2.mapG2_some`, `BlsG2.mapG2Heff_eq_mapG2` | none |
| 0x100 | P256VERIFY | `Wrappers.p256_guard`, `EcStraus.r1_mul2_eq`, `EcStraus.r1_gt_eq`, `EcStraus.r1_sel` | trusted: the secp256r1 syscalls (Q's curve check; the fallback), corelib `u256_inv_mod` and `u256_mul_mod_n` |

Every scalar multiplication the precompiles use is proved: `g1_smul`
of ecMul (`EcScalar.Bn.g1smul_total`), bls12-381 `g1_smul`
(`G1Bls.g1Smul_mod`), `g2_smul` (`BlsG2.g2Smul_eq`), `g1_mul`, `g2_mul`
and `g2_mul_wide` (`ProvedMode.mul_eq`, `mulWide_eq`), the [|x|] chains
`g1_xmul`, `g2_xmul` and `g2_xmul_any` (`G1Bls.g1Xmul_spec`,
`BlsG2.g2Xmul_spec`, `BlsG2.g2XmulAny_eq`), bn254 `g2_xmul` and `g2_mul`
(`G2SubBn.g2Xmul_spec`, `G2SubBn.g2Mul_eq`), and the ecdsa Straus loops
(`EcStraus.k1_mul2_eq`, `r1_mul2_eq`).

## Limitations

- Gas: Starknet charges in L2 gas, not EVM gas. `gasleft()` returns Starknet
  gas, and code that depends on exact gas amounts behaves differently.
- Blocked operations: `extcodecopy`, `block.prevrandao`, `callcode`, runtime
  code introspection (`codecopy` of the runtime, `codesize`) and `verbatim`.
  `check` reports each at its line.
- `addr.code.length` is non-zero only for hyperdrive contracts: Starknet
  accounts read as EOAs, and so do native Starknet contracts and smart
  wallets, which have code on Ethereum (HD0143).
- `block.number` follows Starknet's block cadence (HD0151).
- Cost: compiled contracts cost more than hand-written Cairo. An ERC20
  transfer costs 1,009k L2 gas raw, about 1.9 times a native Cairo transfer
  (528k), and declaring a class costs STRK in proportion to its size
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
