# Costs

`hyperdrive bench` runs a scenario on the local Starknet runner and prices
every call with Starknet v0.14.5 pricing: 100 L2 gas per Cairo step, plus
the Starknet OS work for each syscall, plus calldata and event data.
Account validation and the fee transfer are not included. It also checks
each class against Starknet's declare limits (81,920 CASM felts, 81,920 Sierra felts, 4,089,446 bytes of class JSON) and runs native
Cairo baselines on the same runner.

```sh
hyperdrive bench examples/Token.scenario
hyperdrive bench examples --csv costs.csv
hyperdrive bench examples/Token.scenario --profile 5    # the 5 most expensive functions per call
```

## OpenZeppelin ERC20 and ERC721

Measured with `hyperdrive bench` on Starknet v0.14.5 pricing (L2 gas,
excluding account validation and fees). Native is OpenZeppelin Contracts
for Cairo 4.0.1 on the same runner.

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
Reproduce:

```sh
scripts/fetch-oz.sh
hyperdrive bench tests/oz/src/HyperToken.scenario tests/oz/src/HyperNFT.scenario
```

## Typed entry points

`bench` also runs every call through the class's typed entry point
(`transfer(to: ContractAddress, amount: u256)`, what starknet.js and sncast
call) on a copy of the chain, and prints its L2 gas in the `typed L2`
column; the native comparison uses the typed number. Functions with only
static parameters and results encode and decode inside the class and run
the dispatcher directly; the extra cost over `__evm_call` is the encoding
and, per `address` argument, its alias lookup. Functions with dynamic
types (`string`, `bytes`, `T[]`, `bytesN` with N < 32) make a library call
to the shared codec class HdAbi and back. Measured with `hyperdrive bench`
(examples/Token.scenario, default `[addresses]`: the transaction's account
needs no registry call as `msg.sender`), L2 gas, `__evm_call` / typed:

| Call | `__evm_call` | typed |
|---|---:|---:|
| `transfer(bob, 100)` | 1,009k | 1,254k |
| `approve(dave, 50)` | 545k | 790k |
| `transferFrom(alice, dave, 20)` | 1,184k | 1,648k |
| `balanceOf(alice)` | 325k | 559k |
| `decimals()` | 249k | 259k |
| `name()` (string: HdAbi) | 794k | 1,902k |

## Foundry tests

`hyperdrive test` prints steps and L2 gas per test, priced the same way.
Each number covers the whole test function, cheatcodes and assertions
included, so it is larger than the calls under test. From
`examples/test/Token.t.sol`:

| Test | Cairo steps | L2 gas |
|---|---:|---:|
| `test_Transfer()` (prank, transfer, three reads) | 48,154 | 10.23M |
| `test_TransferEmits()` (expectEmit, prank, transfer) | 28,311 | 6.47M |
| `test_RevertWhen_BalanceTooLow()` (expectRevert of a custom error) | 68,470 | 10.55M |
| `test_SignedMath()` | 19,725 | 3.43M |

## Compile time

Most of the time goes into the Cairo compiler. On the development machine
(Apple Silicon, debug build, shared with other heavy jobs, so treat these
as upper bounds):

| What | Time |
|---|---:|
| `hyperdrive doctor` on a fresh machine (solc and corelib, 31 MB) | 9.1 s |
| `examples/test/Token.t.sol`: solc, lowering, Cairo compile | 50.5 s |
| `test/Counter.t.sol` from `hyperdrive init` | 51.6 s |

## Declaring classes

Declaring a class is a one-time cost per network, and it grows with the
class. Measured on Starknet Sepolia on 2026-12-06 (actual fees from the
receipts; the L2 gas price was 12.9 gfri, mainnet's 13.0 gfri the same day):

| Class | CASM felts | Sierra felts | Declare fee |
|---|---:|---:|---:|
| HdAbi | 16,387 | 6,856 | 12.4 STRK |
| Counter | 20,671 | 9,385 | 16.1 STRK |
| PepeToken | 62,318 | 40,318 | 55.0 STRK |
| HdPrecompilesBls | 71,526 | 25,291 | 51.7 STRK |

That is 0.72 to 0.88 STRK per 1,000 CASM felts. A split contract pays it
for each of its classes (Uniswap v4 PoolManager, 4 classes: 225.6 STRK
estimated by `hdreg deploy --dry-run`). The shared classes (HdRegistry,
the precompiles, HdAbi) are declared once per network. Deploying an
instance of a declared class and calling it cost far less: deploying a
PEPE instance once to measure fees cost 0.28 STRK, a transfer on it 0.028
STRK. (PEPE is not part of the Sepolia demo: hyperdrive does not launch
tokens other projects issue.)
