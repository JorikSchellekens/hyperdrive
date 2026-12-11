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
src/IOwners.sol        ABI stubs of the owner, fee and role functions the scripts call (sepolia.sh, handover-sepolia.sh)
Governance.sol         MockVotes, MockToken, MockMorpho for the scenario
Governance.scenario    the contracts on Cairo and revm
sepolia.sh             the Sepolia setup; dry run by default
handover-sepolia.sh    fees and owners to the timelock, live timings; dry run by default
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

| Contract | Constructor | Catalog values (the Sepolia deployment: 60 s, 300 s, 60 s, set to these by proposal) |
|---|---|---|
| VSTRKVotes | none | |
| GovTimelock | `minDelay, proposers, executors, admin` | `172800, [], [address(0)], $deployer` |
| HyperGovernor | `name, token, timelock, votingDelay, votingPeriod, proposalThreshold, quorumPercent` | `"hyperdrive STRK Governor", VSTRKVotes, GovTimelock, 86400, 432000, 1e18, 4` |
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

## Fees and ownership

Every fee the deployed apps can generate goes to GovTimelock, and every
owner role the deployer held moves to it, except the three kept below.
`handover-sepolia.sh` does it on a running network; the catalog's `after`
lines do it from the first deployment on a new one.

Read on Sepolia (registry 0x05864ea7...0f75, 2026-12-11, read-only calls)
before the handover:

| Contract | Fee source | Rate set by | Recipient | Controller | Change |
|---|---|---|---|---|---|
| Morpho Blue | per-market fee, a share of interest (at most 25%), paid as supply shares | owner: `setFee` | `feeRecipient` = 0; tUSD / STRK market fee 0 | owner: timelock | proposal: `setFeeRecipient(timelock)` |
| Uniswap v4 PoolManager | per-pool protocol fee (at most 1000 pips per direction), held until collected | `protocolFeeController`: `setProtocolFee`, `collectProtocolFees` | controller = 0; accrued 0 | owner: timelock | proposal: `setProtocolFeeController(timelock)`; the timelock is the controller itself |
| MetaMorpho hdtUSD | performance fee (at most 50%) as vault shares; skim of other tokens | owner: `setFee` | `feeRecipient`, `skimRecipient` = 0; fee 0 | owner: deployer (Ownable2Step); curator, guardian: none | deployer: both recipients, `setIsAllocator(deployer)`, `transferOwnership`; proposal: `acceptOwnership` |
| VaultV2 (factory) | vaults: performance (at most 50%) and management (at most 5% a year) fees | vault curator, timelocked `submit` | demo vault not created | factory: no owner | when created: curator submits both recipients = timelock, then curator and owner = timelock (script) |
| ENS ETHRegistrarController | rent in STRK; `withdraw()` (anyone) pays it to `owner()` | ExponentialPremiumPriceOracle (no owner) | owner: deployer; balance 0 | owner: deployer | deployer: `transferOwnership`; then `withdraw()` |
| ENS root (ENSRegistry, old ENSRegistry), BaseRegistrar, NameWrapper, ReverseRegistrar | no fee; the root owner can take any node, the registrar owner adds controllers (which register without rent) | - | - | deployer | deployer: `setOwner(root)`, `transferOwnership` |
| Seaport 1.6, ConduitController | no protocol fee | - | - | no owner; no conduits | none (app option below) |
| EAS, SchemaRegistry | no fee | - | - | no owner | none |
| LayerZero EndpointV2 | no fee on the endpoint (message libraries charge; none registered) | - | - | owner: deployer | deployer: `transferOwnership` |
| Stargate pool (tUSD) | treasury fee (through FeeLib, not set), withdrawn by the treasurer | owner: `setAddressConfig` | treasurer = 0 | owner: deployer (not an OApp: no endpoint delegate) | deployer: `transferOwnership`; treasurer = timelock in the proposal that integrates it |
| Chainlink CCIP Router, ETH / USD aggregator | no fee (OnRamps charge; LINK billing 0) | - | - | owner: deployer (ConfirmedOwner, two steps) | deployer: `transferOwnership`; proposal: `acceptOwnership` |
| tUSD, faucet | mint authority, no fee (test token, no value) | - | - | owner: deployer | kept |
| HdRegistry | no fee; admin declares classes, links aliases, sets the value token | - | - | admin: deployer | kept: no transfer function |
| HdAttestations | no fee; owner features and revokes attestations | - | - | owner: deployer | kept: a native Cairo contract, which the timelock cannot call without an adapter |
| Permit2, UniversalRouter, PositionManager, StateView, V4Quoter, AdaptiveCurveIrm, Multicall3, ERC-4337 EntryPoints and factories, NativeTokens, Pragma oracles, VSTRKVotes, TokenStreams | no fee | - | - | no owner | none |

Seaport has no protocol fee. The Seaport app could add a marketplace fee:
`registry/site/js/src/apps/seaport-orders.js` builds a listing's
consideration as one item paid to the offerer; a second item of the same
currency, `startAmount = endAmount = price * bps / 10000`, recipient the
timelock, with the first item reduced by the same amount, makes every
listing pay the fee on fulfilment (`totalOriginalConsiderationItems` 2;
the order checks in the same file expect one item and would need the
same change). For an offer, the fee is a second consideration item in the
offered currency, which the fulfiller pays out of the currency it receives. Not changed: it is the owner's decision.

### Design

The current HyperGovernor and GovTimelock stay; one proposal on them
routes the fees, accepts the two-step owners and sets the timings
(GovernorSettings `setVotingDelay`, `setVotingPeriod`; the timelock's own
`updateDelay`). A new governor and timelock, as first planned, would need
a proposal on the new governor (with its new timings: 8 days) to accept
MetaMorpho's and Chainlink's two-step ownership, a transfer of the
treasury and a cancel and re-create of every stream; the votes source,
proposal history and app stay as they are this way. The timelock already
administers itself (`DEFAULT_ADMIN_ROLE`; the deployer renounced it), the
Governor proposes and cancels, anyone executes.

Fee rates stay 0. Turning them on is a proposal of its own, when the
owner decides (`--rates`); collecting v4 protocol fees is another
(`--collect`):

| Action | Call (from the timelock) |
|---|---|
| Morpho market fee, 10% of interest | `MorphoBlue.setFee((tUSD, STRK, PragmaOracle, IRM, 0.77e18), 100000000000000000)` |
| v4 protocol fee, 1000 pips each direction | `PoolManager.setProtocolFee((address(0), tUSD, 3000, 60, address(0)), 4097000)` (`1000 \| 1000 << 12`) |
| v4 fees to the treasury | `PoolManager.collectProtocolFees(timelock, currency, 0)` (0: all) |
| MetaMorpho performance fee, 10% | `MetaMorpho.setFee(100000000000000000)` |
| VaultV2 fees | curator (timelock): `submit(setPerformanceFee(x))`, then `setPerformanceFee(x)` after the vault's timelock |

Ordering: the deployer sets MetaMorpho's recipients and allocator before
it starts the ownership transfer; the two-step transfers (MetaMorpho,
CCIP Router, aggregator) start before the proposal executes, since
`acceptOwnership` reverts without a pending owner (a reverted execution
leaves the proposal Queued: execute it again once fixed). The timing
changes are the proposal's last actions. Run `seed-sepolia.sh` (whose
governance section waits through the governor's timings) before the
handover; after it a proposal takes 8 days.

### Timings

Voting delay 1 day, voting period 5 days, timelock delay 2 days, quorum
4%, proposal threshold 1 vSTRK. Compared (values read on each project's
documentation, 2026-12-11):

| Governor | Voting delay | Voting period | Timelock | Quorum |
|---|---|---|---|---|
| OpenZeppelin guide (Solidity and Cairo) | 1 day | 1 week | not given | 4% |
| Uniswap | 2 days | 7 days | 2 days | 40M UNI (4%) |
| Compound | 2-day review | 3 days | 2 days | 400,000 COMP |
| ENS | not given | 7 days | 2 days minimum | 1% |
| Arbitrum (core) | 3 days | 14 days | 3 + 3 days and the L2-to-L1 delay | 0.5 x votable |
| Ekubo (Cairo, Starknet) | 1 hour | 4 days | 1 hour | 3,250,000 EKUBO |

The delay and quorum are OpenZeppelin's defaults; the 2-day timelock is
Uniswap's, Compound's and ENS's; 5 days of voting sits between Compound
(3) and Uniswap and ENS (7). A proposal threshold of 1 vSTRK suits
Sepolia's vSTRK supply (1,443.9 measured); a mainnet threshold needs
mainnet's vSTRK supply measured first.

### Running it

```sh
cargo build -p hyperdrive
registry/governance/handover-sepolia.sh                                     # dry run: reads, fee estimates
registry/governance/handover-sepolia.sh --account test --voter v1 --send    # phases 1-3
# later, only when the owner decides on rates (each a proposal: 8 days):
registry/governance/handover-sepolia.sh --account test --rates --morpho-fee 0.10 --v4-fee-pips 1000 --send
registry/governance/handover-sepolia.sh --account test --collect --send
```

Dry run on Sepolia (2026-12-11, account `test`; nothing sent): phase 1,
14 transactions, estimated 0.45 STRK; the deployer's lock of 76 STRK into
vSTRK estimated 0.13 STRK; `propose` is not simulated before the lock.

On a devnet fork of Sepolia (starknet-devnet 0.12, devnet gas prices;
before the handover `seed-sepolia.sh --only ens,morpho` registered four
names and borrowed 1,000 tUSD; the fork's clock was set to Pragma's last
STRK/USD update, 17.8 h old on Sepolia that day, so the oracle reads):

| Run | Transactions | Fees (STRK) | Wall time |
|---|---|---:|---:|
| phase 1 (direct) | 14 | 0.0236 | 90 s |
| phase 2: 3 locks, propose, 3 votes, queue, execute (governor 60 + 300 + 60 s, waited in wall-clock time) | 9 | 0.3308 | 738 s |
| phase 3: ENS `withdraw()` | 1 | 0.0036 | 80 s |
| `--rates` 10% Morpho, 1000 pips v4 (devnet clock moved through 1 + 5 + 2 days) | 5 | 0.1925 | 354 s |
| `--collect` both currencies (devnet clock moved) | 5 | 0.1700 | 136 s |

The whole first run took 26 min 49 s on the fork, most of it reads
through the fork's rate-limited upstream RPC; on Sepolia the waits are
the governor's 420 s plus 3 x 20 s of margin, and the transactions' and
reads' latency there needs measuring.

Read back after the runs: Morpho Blue `feeRecipient`, the PoolManager's
`protocolFeeController`, MetaMorpho's owner, `feeRecipient` and
`skimRecipient`, the ENS controller, registrars and both roots,
EndpointV2, the Stargate pool, the CCIP Router and the aggregator: all the
timelock; voting delay 86400, voting period 432000, timelock delay
172800. Exercised: the 473.35 STRK of rent from the four names reached
the timelock through `withdraw()`; with the 10% fee, 30 days of interest
on the 1,000 tUSD borrow (0.2748 tUSD) gave the timelock
11,854,842,746,450,849,082,561 supply shares (0.0275 tUSD); eight swaps
(80 STRK and 3.75 tUSD in) accrued 0.08 STRK and 0.00375 tUSD of v4
protocol fees (1000 pips), and `--collect` moved both to the timelock
(its STRK 473.3461 to 473.4261, tUSD 0 to 0.00375; accrued 0 after).
