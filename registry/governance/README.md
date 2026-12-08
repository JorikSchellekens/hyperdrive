# Governance

An OpenZeppelin Governor, compiled by hyperdrive, that STRK holders vote in
with locked STRK (vSTRK), and a TimelockController that owns the
registry's deployed Morpho Blue and Uniswap v4 PoolManager on Starknet
Sepolia.

```
src/VSTRKVotes.sol     vSTRK as an ERC-5805 votes source (adapter link VSTRK, timestamp clock)
src/HyperGovernor.sol  Governor + GovernorSettings, GovernorCountingSimple, GovernorVotes,
                       GovernorVotesQuorumFraction, GovernorTimelockControl (OZ 5.1.0)
src/GovTimelock.sol    TimelockController (OZ 5.1.0)
src/TokenStreams.sol   cancellable token streams (payer, recipient, token, rate per second)
src/IOwners.sol        ABI stubs of the owner functions of Morpho Blue and the PoolManager (sepolia.sh)
Governance.sol         MockVotes, MockToken, MockMorpho for the scenario
Governance.scenario    the contracts on Cairo and revm
sepolia.sh             the Sepolia setup; dry run by default
lib/                   the OpenZeppelin Contracts v5.1.0 files these import (unmodified)
```

## vSTRK

STRK (`0x04718f5a...938d`) locks into vSTRK
(`0x035c332b...d492`, OpenZeppelin Cairo ERC20Votes) with
`lock_and_delegate(delegatee, amount)` on the STRK token, or `lock` then
`delegate` on vSTRK; `unlock` on vSTRK returns the STRK.

vSTRK keys its checkpoints by block timestamp. Measured on Sepolia
(read-only RPC): account `0x570842c3...c3d6` has 29 checkpoints; checkpoint 2
has key 1707314165, the timestamp of block 31262 that wrote it (block
numbers there are around 31,000); `get_past_total_supply(t)` with `t` a
block number returns 0, with `t` = now - 10 s returns 1443.909 vSTRK, and
with `t` = now + 1000 s reverts with "Votes: future Lookup". vSTRK has no
`clock` or `CLOCK_MODE` entry point.

VSTRKVotes reads vSTRK through a generated adapter and adds the ERC-6372
clock:

| VSTRKVotes | vSTRK |
|---|---|
| `clock()` | `block.timestamp` |
| `CLOCK_MODE()` | `"mode=timestamp"` |
| `getVotes(a)` | `get_votes(a)` |
| `getPastVotes(a, t)` | `get_past_votes(a, t)`; `t >= clock()` reverts `ERC5805FutureLookup` |
| `getPastTotalSupply(t)` | `get_past_total_supply(t)`; same check |
| `delegates(a)` | `delegates(a)` |
| `delegate`, `delegateBySig` | revert `DelegateOnVSTRK` (vSTRK would see VSTRKVotes as the delegator) |

A voter's address is the low 160 bits of its Starknet account; the
adapter maps it back because the voter sends the transaction (`propose`,
`castVote`). A read-only call has no transaction account, so
`getVotes(account)` and `delegates(account)` read the alias as a number
and return 0 there; read an account's votes from vSTRK (`get_votes`)
directly. `getPastTotalSupply`, `clock` and the Governor's quorum are
unaffected. Without VSTRKVotes' clock, GovernorVotes would fall back to
block numbers and read vSTRK at the wrong timepoints.

## Contracts

| Contract | Constructor | Sepolia demo values |
|---|---|---|
| VSTRKVotes | none | |
| GovTimelock | `minDelay, proposers, executors, admin` | `60, [], [address(0)], $deployer` |
| HyperGovernor | `name, token, timelock, votingDelay, votingPeriod, proposalThreshold, quorumPercent` | `"hyperdrive STRK Governor", VSTRKVotes, GovTimelock, 60, 300, 1e18, 4` |
| TokenStreams | none | |

Times are seconds (the token's clock). After deployment the timelock admin
grants `PROPOSER_ROLE` and `CANCELLER_ROLE` to the Governor and renounces
`DEFAULT_ADMIN_ROLE`; executors are open (`address(0)`). The quorum is 4%
of the vSTRK supply at the proposal's snapshot (57.8 vSTRK of the 1443.9
measured above).

Build sizes (`hyperdrive build`): HyperGovernor 71,489 CASM felts in the
main class plus 2 part classes; GovTimelock 65,370; TokenStreams 36,700;
VSTRKVotes 27,696 plus the IVSTRK adapter class.

TokenStreams: `create(recipient, token, ratePerSecond, duration)` pulls
`ratePerSecond * duration` from the caller (the payer, here the timelock)
and streams it linearly from the creation time; `withdraw(id)` by the
recipient pays what has accrued; `cancel(id)` by the payer refunds what
has not accrued and leaves the accrued part for the recipient to withdraw
(cancel never pays the recipient: on Starknet a native-token adapter pays
only the transaction's account or a registered contract). The spec is the
comment on the contract.

## Verification

```sh
cd registry/governance
hyperdrive test Governance.scenario     # Cairo vs revm, optimized and unoptimized
```

Governance.scenario runs the Governor, timelock and streams against
MockVotes (OZ ERC20Votes with the same timestamp clock): three proposals
(Morpho-style `enableLltv`, a stream from the timelock, cancelling it)
through propose, vote, queue and execute, with `warp` moving the block
timestamp on both chains, and the reverts on the way (threshold, voting
early, double vote, queueing early, executing before the eta, a role grant
with no admin left, a withdrawal by someone else).

On a devnet fork of Sepolia, with the real STRK, vSTRK, Morpho Blue and
PoolManager:

```sh
cargo test -p hyperdrive --test fork_governance -- --ignored --nocapture
```

Two accounts lock 300 and 100 STRK and delegate; the registry admin
(impersonated) deploys VSTRKVotes; GovTimelock, HyperGovernor and
TokenStreams are deployed and wired; the owner (impersonated) moves Morpho
Blue and the PoolManager to the timelock; proposal 1 runs Morpho
`enableLltv(915000000000000000)`, proposal 2 has the timelock approve
TokenStreams on STRK and start a stream of 0.001 STRK per second for 3600
s, and the recipient withdraws STRK to its Starknet account.

Measured on the fork (2026-12-08, starknet-devnet 0.12, devnet gas
prices): 27 transactions, 22.13 STRK in fees. 11 of them are the
deployments (7 declarations, 21.76 STRK; 4 deployments, 0.09 STRK); the
other 16 cost 0.28 STRK:

| Transaction | L2 gas | Fee (STRK) |
|---|---:|---:|
| `lock_and_delegate` (STRK token) | 6,181,840 | 0.0062 |
| timelock roles (2 grants, 1 renounce) | 6,234,080 | 0.0062 |
| Morpho `setOwner` + PoolManager `transferOwnership` | 2,009,920 | 0.0020 |
| proposal 1 `propose` | 17,982,800 | 0.0180 |
| `castVote` | 10,327,840 | 0.0103 |
| proposal 1 `queue` | 35,918,080 | 0.0359 |
| proposal 1 `execute` (Morpho `enableLltv`) | 28,980,880 | 0.0290 |
| proposal 2 `propose` | 25,308,560 | 0.0253 |
| proposal 2 `queue` | 53,729,920 | 0.0537 |
| proposal 2 `execute` (STRK `approve` + `create`) | 48,357,280 | 0.0484 |
| TokenStreams `withdraw` | 4,296,080 | 0.0043 |

Quorum at the snapshot was 73.76 vSTRK (4% of Sepolia's vSTRK supply plus
the 400 locked by the test).

## Sepolia setup

```sh
cargo build -p hyperdrive
registry/governance/sepolia.sh <sncast account>           # dry run: fee estimates, sends nothing
registry/governance/sepolia.sh <sncast account> --send    # deploys and sets up
```

The account must be the HdRegistry admin and the owner of Morpho Blue and
the PoolManager. `--send` renounces the timelock admin role and hands both
protocols to the timelock: after that only a passed proposal changes them.

Dry run on Sepolia (2026-12-08, account `test`, the registry admin and
owner; nothing sent):

| Step | Estimated fee (STRK) |
|---|---:|
| declare Adapter_VSTRK, VSTRKVotes; deploy VSTRKVotes (with link + set_adapter) | 42.17 |
| declare GovTimelock; deploy | 76.56 |
| declare HyperGovernor_P1, HyperGovernor_P2, HyperGovernor | 226.94 |
| deploy HyperGovernor | not estimated (the RPC answered "Temporary internal error" twice) |
| declare TokenStreams; deploy | 43.14 |
| Morpho `setOwner`, PoolManager `transferOwnership` (placeholder new owner) | 0.05 |
| timelock roles (3 calls) | not estimated (need the deployed timelock) |
| total of the estimated steps | 388.86 |

The declarations are 99.7% of it. The Sepolia estimates are about 18 times
the devnet fork's charged fees for the same transactions.
