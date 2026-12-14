# Pendle v2

Pendle v2's yield tokenization (SY, PT, YT) and its PT/SY AMM, compiled by
hyperdrive from Pendle's own sources, over an ERC4626 vault of tUSD.

```
Pendle.sol         helpers written for hyperdrive: TestUSD and TestVault (the scenario's
                   tUSD and ERC4626 vault), YieldTokenCode and MarketCode (store the YT and
                   market creation codes in code-data contracts), YieldFactoryProxy and
                   MarketFactoryProxy (the factories behind a TransparentUpgradeableProxy,
                   initialized in the deployment)
Pendle.scenario    the whole flow on Cairo and revm
devnet.sh          deploys and wires the set on a starknet-devnet fork of Sepolia (unfinished, see Status)
facet-selectors.py the router's selector table, as setSelectorToFacets' argument
hyperdrive.toml    acknowledgements, `[create] stored`, `[storage] slots`
remappings.txt
lib/               the files these import, unmodified:
  pendle-core-v2/          pendle-finance/pendle-core-v2-public 82e69f0 (2026-11-16)
  pendle-sy/               pendle-finance/Pendle-SY-Public 557c0dd (the commit before the
                           SY rate limiter, which calls a fixed Pendle address on every mint)
  openzeppelin-contracts/  OpenZeppelin Contracts 4.9.3 (the version Pendle pins)
  openzeppelin-contracts-upgradeable/  4.9.3
```

License: GPL. Pendle's files (core and SY) carry `GPL-3.0-or-later`
headers. The core repository's LICENSE is BUSL-1.1, licensor Pendle Labs,
with a change date of 2023-07-01, after which the code is under
GPL-2.0-or-later. The README and package.json of Pendle-SY-Public, and
core's package.json, still say BUSL-1.1. `lib/` holds only the 119 files the contracts below
import (`hyperdrive check registry/pendle/Pendle.sol` compiles them).

## Contracts

| Contract | Role |
|---|---|
| PendleERC4626SYV2 | SY: wraps the ERC4626 vault; deposit tUSD or vault shares |
| PendleYieldContractFactoryUpg | creates PT (`new`-style child) and YT (from stored creation code) for an SY and expiry; interest and reward fees to its treasury |
| PendlePrincipalToken, PendleYieldToken | PT and YT |
| PendleMarketFactoryV7Upg | creates PT/SY markets from stored creation code; reserve fee to its treasury |
| PendleMarketV7 | the AMM and its LP token |
| PendleGaugeControllerUpg | the markets' gauge controller, with `pendle` = address(0) |
| PendleRouterV4, ActionStorageV4, ActionSimple, ActionMiscV3, ActionAddRemoveLiqV3, ActionSwapPTV3, ActionSwapYTV3, ActionCallbackV3 | the router and its facets |
| PendlePYLpOracle | PT, YT and LP rates from a market's TWAP |
| BaseSplitCodeFactoryContract | stores a creation code in two code-data contracts |

## No PENDLE

hyperdrive does not launch other projects' tokens (registry/README.md), so
there is no PENDLE and no vePENDLE. A market's gauge reads its reward token
from the gauge controller in its constructor; PendleGaugeControllerUpg is
deployed with `pendle` = address(0) and is never initialized, so it has no
owner and no market can be given PENDLE emissions: `redeemMarketReward`
pays nothing. The markets' reward tokens are the SY's (none for an ERC4626
SY) plus address(0), Pendle's code for the native token: the market's
native balance, normally 0, would be shared by LPs like a reward. PT, YT,
SY and LP tokens are protocol-internal tokens over the registry's own
assets.

## Fees

| Fee | Set where | Goes to |
|---|---|---|
| YT interest fee (3%, at most 20%) | yield factory `initialize` / `setInterestFeeRate` | yield factory `treasury` |
| YT reward fee (3%, at most 20%) | `initialize` / `setRewardFeeRate` | yield factory `treasury` |
| YT interest and rewards after expiry | - | yield factory `treasury` (`redeemInterestAndRewardsPostExpiryForTreasury`) |
| Market reserve fee (80% of the swap fee, at most 100%) | market factory `initialize` / `setTreasuryAndFeeReserve` | market factory `treasury` |

The rates are mainnet's (initialInterestFee, initialRewardFee and
initialReserveFeePercent in Pendle's deployment). For the registry both
treasuries and both factory owners are the GovTimelock; the proxies'
ProxyAdmin is owned by the GovTimelock too, and the router's owner (who maps
selectors to facets) is handed to it after the wiring. The scenario's
`carol` stands in for the timelock.

## Stored creation code

PendleYieldContractFactoryUpg creates YT, and PendleMarketFactoryV7Upg
creates markets, with BaseSplitCodeFactory: the creation code is kept in
two code-data contracts (CodeDeployer, HD0176) that BaseSplitCodeFactoryContract
creates, read back with extcodecopy, followed by the constructor arguments,
and created with create2. `[create] stored` names PendleYieldToken and
PendleMarketV7, so each factory's build knows their creation codes and
`create2` deploys their classes (HD0177, rt::create::stored_of; SPEC.md,
Calls, "Stored creation code"). The code-data contracts must hold exactly
the creation code of the same build: deploy them with YieldTokenCode and
MarketCode from this project.

## Run

```sh
hyperdrive test registry/pendle/Pendle.scenario
```

## Status (2026-12-13, unfinished)

Measured:

- `hyperdrive test registry/pendle/Pendle.scenario`: 55 calls, 522 storage
  slots, identical to revm. Optimized Yul: 8,020,887 Cairo steps;
  unoptimized: 8,559,688. This ran with `[storage] slots = "auto"`.
- devnet.sh on a fork of Sepolia, `slots = "auto"`: every contract
  deployed, with SY over the live MetaMorpho tUSD vault and both factories
  owned by the live GovTimelock by constructor argument. The router's
  `setSelectorToFacets` then reverted with "hyperdrive: storage slot mode
  mismatch": built one by one, ActionStorageV4 gets Poseidon slots and the
  router keccak256 slots. hyperdrive.toml now sets `slots = "keccak"`.

Not verified:

- the scenario with `slots = "keccak"`;
- the router's wiring, and any mint, market creation, swap or redemption
  on devnet: the rerun with `slots = "keccak"` stopped at ActionSimple;

Why the local run passed with `slots = "auto"`: it builds all contracts
together, and the market links OracleLib, so pipeline::link_libraries puts
every contract on keccak256 slots. `deploy` builds each contract alone, and
ActionStorageV4 then picks Poseidon. A joint build now names such contracts.
