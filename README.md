# hyperdrive

Compile Solidity to Starknet through Yul. Every place the contract depends
on the EVM environment is surfaced and decided explicitly, behaviour is
checked against the EVM call by call, and the lowering is proved correct
in Lean.

```
Solidity -> solc (via Yul) -> check -> Cairo -> Sierra/CASM -> Starknet
                                 \-> revm (differential testing)
```

## Quick start

```sh
cargo install --path crates/hyperdrive
hyperdrive doctor                      # fetch solc and the Cairo corelib once
hyperdrive test examples               # every scenario on Cairo and the EVM
```

## Commands

| Command | What it does |
|---|---|
| `hyperdrive check Token.sol` | Every environment dependency, with source-mapped diagnostics (`--json` for tools) |
| `hyperdrive explain HD0170` | What a diagnostic means and how to resolve it |
| `hyperdrive yul Token.sol` | The Yul hyperdrive compiles |
| `hyperdrive build Token.sol` | Deployable classes in `out/Token/`, plus `ASSUMPTIONS.md` |
| `hyperdrive run Counter.sol --args 5 "increment()" "bob: reset()"` | Deploy locally and call |
| `hyperdrive diff Counter.sol --args 5 "increment()"` | The same on the EVM too, compared call by call |
| `hyperdrive test` | Run every `*.scenario` against the EVM, on optimized and unoptimized Yul |
| `hyperdrive prove Token.sol` | Check the Lean proof and write `out/Token/CERTIFICATE.md` |

Steps for `run`, `diff` and scenarios:

```
deploy Token("Hyper", "HYP", 1000) as token   # constructor args, instance name
deploy PriceFeed(5) as feed at FEED           # place at a [links] address
transfer(bob, 100)                            # call the last deployed instance
bob: token.approve(alice, 5)                  # sender and instance
deposit{value: 1 ether}()                     # attach value
from erin                                     # erin signs with an Ethereum key
erin signs token.permit(bob, 300, 1800000000) # an EIP-2612 permit, signed by erin
```

Accounts `alice`, `bob`, `carol` and `dave`, and `erin` (who signs with an
Ethereum key) each start with 100 ether. `diff` compares returns, reverts,
events, every storage slot and every balance.

## The environment, decided

| EVM | Starknet with hyperdrive |
|---|---|
| 160-bit addresses | Kept. A registry gives every contract its EVM CREATE address as alias; Ethereum-key accounts claim their real address |
| Hard-coded addresses | `[links]` in `hyperdrive.toml`: deploy a translated contract at the alias, or point it at an existing Starknet contract |
| `msg.value`, balances | The network's value token (ETH or STRK), moved by approve and pull |
| `call`, `staticcall` | Calls between hyperdrive contracts, with EVM return and revert data |
| `delegatecall` | The target's class runs on the caller's storage (library call); proxies work |
| `new Contract(...)`, `create2` | Deploys the child's declared class at the address CREATE or CREATE2 would give it; init code hashes and predicted addresses match |
| Native Cairo contracts | A link with `adapter = "IFace"` calls them through a generated adapter |
| Precompiles | every Osaka precompile with the EVM's results: ecrecover, sha256, ripemd160, identity, modexp, bn254 add, mul and pairing (zk-SNARK verifiers), blake2f, KZG point evaluation, all of bls12-381 (BLS signatures), P256VERIFY (passkeys) |
| `selfdestruct` | Cancun semantics: the balance goes to the beneficiary; deleting a contract in its creation transaction fails loudly |
| Block number, ... | Reported; divergent ones need an acknowledgement in `hyperdrive.toml`, blocked ones need a source change |

## Real code

Unmodified OpenZeppelin v5.1.0 ERC20 and ERC721 contracts (permit,
enumerable, access control, safe transfers) match the EVM call by call:

```sh
scripts/fetch-oz.sh && hyperdrive test tests/oz
```

## What is guaranteed

`hyperdrive prove` checks the Lean proof (no `sorry`, standard axioms
only): every execution of a Yul statement, function or program is matched
by its Cairo-Core lowering, for any meaning of the builtins, and the
runtime's 256-bit word arithmetic (signed division, shifts, signextend,
exp, ...) and its chunked memory (mload, mstore, mstore8 at any offset,
and the byte copies behind calldatacopy, returndatacopy and mcopy), the
keccak256 input and output layout, and storage (one felt per EVM word below 2^251,
under Poseidon collision resistance) equal the Yellow Paper's definitions. The
certificate lists the environment hypotheses of the contract, what is
tested rather than proved (the runtime builtins, against revm) and what is
trusted (solc, the Cairo printer and compiler). Details: [SPEC.md](SPEC.md).
