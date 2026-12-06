# Costs

`hyperdrive bench` runs a scenario on the local Starknet runner and prices
every call with Starknet v0.14.5 pricing: 100 L2 gas per Cairo step, plus
the Starknet OS work for each syscall, plus calldata and event data.
Account validation and the fee transfer are not included. It also checks
each class against Starknet's size limit (81,920 CASM felts) and runs native
Cairo baselines on the same runner.

```sh
hyperdrive bench examples/Token.scenario
hyperdrive bench examples --csv costs.csv
hyperdrive bench examples/Token.scenario --profile 5    # the 5 most expensive functions per call
```

## examples/Token.sol

Measured with `hyperdrive bench examples/Token.scenario` at commit 56db701
(the compiler at that commit; later changes on this branch do not touch the
compiled code). Values are exact for this runner; they do not vary between
runs.

| Call | EVM gas | Cairo steps | L2 gas | code / OS / data |
|---|---:|---:|---:|---|
| `transfer(bob, 100)` | 78,777 | 10,129 | 2,445k | 1,140k / 1,192k / 113k |
| `transfer(carol, 1000)` (reverts) | 24,192 | 5,850 | 1,172k | 660k / 477k / 36k |
| `approve(dave, 50)` | 45,680 | 6,683 | 1,752k | 760k / 879k / 113k |
| `transferFrom(alice, dave, 20)` | 84,226 | 14,855 | 3,622k | 1,687k / 1,813k / 123k |
| `mint(carol, 5)` | 61,570 | 9,165 | 2,333k | 1,031k / 1,190k / 113k |
| `balanceOf(alice)` | 23,865 | 3,848 | 747k | 431k / 291k / 26k |
| `sumBalances()` (loop over storage) | 43,526 | 15,750 | 3,264k | 1,776k / 1,473k / 16k |
| `topHolders(10)` (memory arrays) | 45,725 | 29,107 | 4,829k | 3,242k / 1,562k / 26k |
| `describe(bob)` (string.concat, itoa) | 29,919 | 14,392 | 2,133k | 1,631k / 476k / 26k |
| `digest(0xdeadbeef, 7)` (keccak256) | 22,650 | 6,942 | 1,102k | 780k / 267k / 57k |

Native Cairo baselines on the same runner:

| Call | Cairo steps | L2 gas |
|---|---:|---:|
| native ERC20 `balance_of` | 361 | 188k |
| native ERC20 `transfer` (no event) | 542 | 528k |

At 56db701 a compiled ERC20 transfer cost 2,445k L2 gas, 4.6 times the
native transfer (528k). Since then (M10, M11b) it is 1,009k raw and 1,254k
typed with the default address mode (SPEC.md M11b, `hyperdrive bench`),
about 1.9 times native. About half of it is Starknet OS work for syscalls (storage
reads and writes, the event, the alias registry lookup of `msg.sender`).

Class sizes: Token is split into three classes (55,767, 34,015 and 49,291
CASM felts), all under the limit. The shared infrastructure classes
(precompiles, the alias registry) are declared once per network.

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
instance of a declared class and calling it cost far less: deploying PEPE
cost 0.28 STRK, a PEPE transfer 0.028 STRK.
