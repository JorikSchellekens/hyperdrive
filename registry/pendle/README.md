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
devnet.sh          deploys and wires the set on a starknet-devnet fork of Sepolia and runs the flow (see Status)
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

## Sepolia deployment (2026-12-15)

`registry/launch/pendle-sepolia.sh --account test --send`. Over the live
Vault V2 (hdtUSDv2, tUSD). The GovTimelock owns the router, both factory
proxies and their ProxyAdmin, and is the factories' treasury. The router's
facets, the gauge controller and the oracle are built from Ethereum's
Sourcify sources with their solc, and their class equals the rebuild
(`hdreg sync <slug>`). The rest is this directory's build and has no
matching rebuild.

| Contract | Address | Rebuild matches |
|---|---|---|
| PendleRouterV4 | `0x0334275531c6fe25d689cd07e85c12859a20803dae476ba1244ed124b721ed55` | yes |
| ActionStorageV4, six action facets, gauge controller, PendlePYLpOracle | `registry/state/sepolia.json`, `pendle-*` | yes |
| PendleERC4626SYV2 (SY-hdtUSDv2) | `0x0295d720fc6f6c821580ea92b9eaaf5df6cbf12e365cad96bdfd45112aa43722` | no |
| Yield contract factory (proxy) | `0x0087b2379a9c3aadb386ea629d3b51f3e27389dc9a2bc27ddb7b84bd9d9933ee` | no |
| Market factory (proxy) | `0x0228c52a051e8fa83713375b8e3387711aaac387fbd08fdd447d7d4cee28adf3` | no |
| ProxyAdmin | `0x03c96a00caebbb1565ceba78fc7f058f2a2deb28b12452d3a354b329f38ebe25` | no |
| PT, expiry 2027-06-24 | `0x02df150412f83df5bafe2ba3dfa37b6addc11a84b547ab4fbe34abdafeca904a` | no |
| YT | `0x072f00e988a659b31a4b82822a1d4b78d1c4bf235cb427e2df69e91ddf81355a` | no |
| Market | `0x064047411cc4ee2af4f49e6714b2bc55cd293f5d636a9e184fada2ec0f6a480b` | no |

Measured: 3,110 STRK in total (the account's balance before and after).
Run: deposit, PT/YT mint, the market and its first liquidity (20,000 SY and
20,000 PT; 70,431,040 L2 gas). Not run on Sepolia: swaps
(`registry/launch/pendle-swaps-sepolia.sh --account test`), removing
liquidity, redemption.

Sepolia refuses a transaction whose L2 gas bound is over 1,210,000,000.
`MarketCode.save()` needs about 972,000,000, so `hyperdrive` lowers its 1.5
times margin when the network refuses it.

## Status (2026-12-14)

Measured:

- `hyperdrive test registry/pendle/Pendle.scenario`, `slots = "keccak"`:
  55 calls, 522 storage slots, identical to revm. Optimized Yul: 8,020,887
  Cairo steps; unoptimized: 8,559,688.
- `devnet.sh --vault test` on a fork of Sepolia (starknet-devnet 0.12.0):
  every contract deployed, the factories and the router owned by the live
  GovTimelock, PT, YT and a market created, mint, add and remove liquidity,
  PT swaps in both directions, the reserve fee to the GovTimelock, the PT
  oracle, redemption after expiry. Two steps did not run: the YT swaps
  (below). 19 deployments, 158.9 STRK in fees at
  the fork's gas price (1 gfri per L2 gas). At Sepolia's L2 gas price on
  2026-12-14 (21.99 gfri) the same transactions cost 3,551 STRK, 98% of it
  class declarations.
- `devnet.sh` over the live Vault V2: deposit, PT, YT and market creation,
  mint and redemption. addLiquidity did not run (below).

Block capacity: the sequencer counts the code of every class a transaction
runs. devnet 0.12.0 has a fixed capacity of 2,000,000,000 sierra gas and
refused

| Call | Vault | Sierra gas counted |
|---|---|---|
| swapExactSyForYtSimple | test | 2,063,458,220 |
| swapExactYtForSy | test | 2,016,789,488 |
| addLiquidityDualSyAndPt (first) | Vault V2 | 2,442,208,343 |

The sequencer's published configuration (starkware-libs/sequencer, main,
2026-12-14) allows 5,000,000,000 sierra gas and 5,000,000,000 proving gas.
Sepolia accepted the addLiquidityDualSyAndPt over the Vault V2 on 2026-12-15
(block 19686679). The YT swaps over the Vault V2 are not measured.

The MetaMorpho tUSD vault on Sepolia has no supply queue and takes no
deposits (AllCapsReached) until its owner, the GovTimelock, sets one.

Why `slots = "keccak"`: `test` builds all contracts together, and the market
links OracleLib, so every contract is on keccak256 slots. `deploy` builds
each contract alone, and with `auto` ActionStorageV4 picks Poseidon and the
router refuses its storage. A joint build names such contracts.
