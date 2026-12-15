# Registry

Verified Starknet equivalents of Ethereum contracts (SPEC.md, M12).

```
catalog.toml          the contracts the registry tracks (git-tracked, edit by hand or `hdreg add`);
                      also the compile survey's list (entries with [contract.survey])
configs/<slug>.toml   hyperdrive.toml per contract, generated from the catalog by `hdreg sync`
scenarios/<slug>.scenario   optional differential test (calls, run on Cairo and revm; gives gas)
state/<network>.json  what `hdreg deploy` / `hdreg attest` did on a network (git-tracked; devnet ignored)
cairo/attestations.cairo    HdAttestations, the on-chain attestation registry
oracles/              Morpho Blue oracles over native Starknet feeds (Pragma, Chainlink) through
                      adapters, a test collateral token, their scenario, and
                      morpho-market-sepolia.sh (deploys and sets up a Morpho market; --dry-run)
launch/sepolia.sh     the whole Sepolia launch in one run (deployments, wiring, pool, market,
                      vault, governance handoff); dry run by default, --send to execute
launch/seed-sepolia.sh  activity for the apps after the launch: ENS names, Seaport orders and a
                      sale, Uniswap swaps, a vault deposit, a Morpho loan, two governance
                      proposals; dry run by default
governance/           an OpenZeppelin Governor + timelock voted with vSTRK (locked STRK), token
                      streams, their scenario, and sepolia.sh (hands Morpho Blue and the
                      PoolManager to the timelock; dry run by default)
SCHEMA.md             the data contract with the explorer site
site/                 the explorer site (build.py)
work/<slug>/          scratch: sources from Sourcify and the build (ignored)
out/<slug>/result.json      scratch: what `hdreg sync` measured (ignored)
```

## The owner's loop

```sh
cargo build -p hyperdrive -p hd-registry        # hdreg runs the hyperdrive next to it
H=./target/debug/hdreg

$H add 0x6982508145454Ce325dDbE47a25d4ec3d2311933 --protocol Pepe --kind token
$H sync --all                    # Sourcify -> check -> build (+ scenario); registry/out/<slug>/result.json
$H status                        # one table: what builds, what is deployed, what needs attention
$H plan --network sepolia --account me          # fee estimates per contract and the total; sends nothing
$H registry --network sepolia --account me      # once per network: HdAttestations, owned by `me`
$H deploy morpho-blue --network sepolia --account me    # skips what the network already runs
$H attest morpho-blue --network sepolia --account me    # rebuild, compare with the chain, record on-chain
$H feature morpho-blue --network sepolia --account me   # owner curation (also: revoke --reason)
$H site                          # registry/site/data per SCHEMA.md
$H publish --dry-run             # site data, `uv run registry/site/build.py`, rsync to $HDREG_REMOTE
```

## Tokens other projects issue

hyperdrive does not launch other projects' tokens on Starknet: whether
USDe, USDS, PEPE or WETH9 exist on Starknet is their issuers' decision.
Catalog entries for such tokens (and contracts that mint them, such as
UsdsJoin) carry `not_launched = "<reason>"`. They still sync, build and
run their scenarios against revm, so their compile and diff results stay
on record; `hdreg deploy` skips them ("skipped: not launched"), and on
the site their contract page says "Builds and passes its tests; not
deployed" with the reason, and no app or "Live on" row links to them. The Sepolia demo uses hyperdrive Test USD (tUSD,
`oracles/src/TestToken.sol`, no value) with a faucet instead.

The same field marks entries the registry does not launch for another
reason, with that reason: a router whose pools or executors cannot exist
on Starknet (UniversalRouter v1.2, 1inch, Odos), flows that need
an Ethereum signature from a Starknet account (UniswapX), contracts over
the class size limit (Compound III's AssetList, the v4
PositionDescriptor), and protocols whose other contracts are not in the
catalog yet (Aave v3, Balancer v3, EigenLayer).

Pendle v2 deploys as a set (factories behind proxies, the YT and market
creation codes in code-data contracts), which catalog entries alone cannot
express: `registry/launch/pendle-sepolia.sh` deploys it. Its router, facets,
gauge controller and oracle are the catalog's verified builds; the factories,
SY and market are registry/pendle's own build and stay `not_launched` here
(addresses in registry/pendle/README.md).

## Local contracts

`[[local]]` tables at the end of catalog.toml name hyperdrive's own
contracts, whose sources are in this repository and which have no
Ethereum deployment: NativeTokens, hyperdrive Test USD (`test-usd`) and
its faucet (`faucet-tusd`), and the Pragma STRK/USD oracles
(`pragma-strk-usd` for Morpho Blue, `pragma-strk-usd-aggregator`, a
Chainlink AggregatorV3-shaped feed for ENS). Each has `slug`, `name`,
`source` (relative to registry/), `contract`, and optionally `solc`,
`args`, `init` and `after`. `hdreg deploy <slug>` deploys one with
`hyperdrive deploy` (from its project, so the project's hyperdrive.toml
links apply) and records it in state/<network>.json like a catalog
contract, so `$test-usd` and the others resolve in `args`. `hdreg plan`
estimates them; `hdreg status` lists them; the site does not list them as
contracts (the apps read tUSD and the faucet from the state).

## Ready for integration

`integration = "<what is missing>"` marks a contract whose on-chain part
works once an off-chain network is connected: Chainlink's aggregator and
CCIP router, LayerZero's EndpointV2, the Stargate pool, Across's spoke
pool and the ERC-4337 entry points. The text says what is missing and what
an operator configures. The site shows a "ready for integration" badge
instead of a deployment status, a "Ready for integration" table on the
home page, and on the contract page the missing parts with a link to a
prefilled GitHub issue ("Integration: <protocol>").

## Constructor arguments and initializers

`hdreg deploy` passes the catalog's `args` to `hyperdrive deploy --args`
and its `init` to `--init`. In both, `$deployer` is the deploying
account: hyperdrive replaces it with the account's Starknet address and
maps that to the EVM address the contract sees as `msg.sender`, so an
owner or admin set to `$deployer` can administer the deployment.

`init` is one call (`initialize($deployer, ...)`) that `hyperdrive deploy`
sends in the same transaction as the deployment (a multicall: the UDC
deployment, then the call). It is for implementations behind a proxy
whose constructor disables or skips initialization: deployed alone they
are unusable until initialized, and initializing in a later transaction
would let anyone take them first. The fee plan (`hdreg plan`, or
`hyperdrive deploy --dry-run`) estimates the declarations and the
deployment with its init call as one sequence, so an init that reverts
shows up there.

```sh
hyperdrive deploy src/Token.sol --network devnet --account devnet \
  --args '"Token", "TOK", $deployer' --init 'initialize($deployer)'
```

`$<slug>` (for example `$layerzero-endpoint-v2`) is another catalog
contract: `hdreg deploy` replaces it with that contract's Starknet address
on the network, deploying it first when it is not there yet. Use it when
a constructor calls the contract it is given (Stargate reads its
endpoint's `eid()`, MetaMorpho its asset's `decimals()`). `hdreg plan`
estimates with a placeholder address for a reference that is not deployed
yet; such a constructor's call then fails the estimate, and the plan says
so. Addresses inside arrays and tuples (`[$deployer]`, `($deployer, 5)`)
are resolved too.

`setup` lists transactions sent before the deployment, each `$<slug>:
call(...)` to another catalog contract, by the deploying account, with
`$deployer` and `$<slug>` resolved as in `args` (the slugs are deployed
first). ENS's NameWrapper and ETHRegistrarController claim their reverse
record in their constructors, which works only once the ReverseRegistrar
owns addr.reverse in the ENS registry; their `setup` gives it that node
(the deployer owns the registry's root). The calls must be idempotent:
each `hdreg deploy` of the contract sends them again.

`after` lists transactions sent after the deployment, in the same
`$<slug>: call(...)` form; the slug may be the contract itself
(`$chainlink-eth-usd-aggregator: disableAccessCheck()`). They are the
post-deploy wiring: the .eth node for the BaseRegistrar, the NameWrapper
as its controller, the ETHRegistrarController as a controller of the
NameWrapper and the ReverseRegistrar, the PublicResolver as the default
resolver. `hdreg deploy` records each line that succeeded in the state
(`wired`) and sends only the others on a later run, also when the
contract itself is already deployed; the calls must still be idempotent.
Wiring that is not idempotent (Morpho's enableIrm and createMarket,
MetaMorpho's submitCap, funding the faucet, seeding a pool) is in
launch/sepolia.sh, which checks the chain before each step.

`$<slug> as $<other>: call(...)` sends the call to `slug`'s deployment
encoded with `other`'s ABI: a router or proxy whose own ABI lacks the
function it forwards (PendleRouterV4's `setSelectorToFacets` is
ActionStorageV4's).

A recorded deployment counts only on the HdRegistry `hyperdrive deploy`
uses for the network (~/.hyperdrive/networks.toml or $HD_NETWORKS_FILE):
after a new registry, `hdreg deploy` and `hdreg plan` treat contracts on
the previous one as not deployed.

A contract whose constructor creates others (`new SenderCreator()` in the
EntryPoint, `new BlockedMessageLib()` in EndpointV2, `new USDeSilo()` in
sUSDe, `new LPToken()` in Stargate) deploys with them: `hyperdrive
deploy` builds each created contract, declares its class and registers it
in HdRegistry under `selector(name)` in the deployment's transaction
(registering needs the registry admin's account). A created contract's
own divergences need acknowledging in the parent's entry too.

`undeployable = "<why>"` marks a contract that builds but whose
constructor needs contracts the registry does not have (Maker's Vat for
sDAI, for example). `hdreg deploy` and `hdreg plan` skip it and say why;
the site still shows its check and build.

Implementations behind a proxy whose constructor calls
`_disableInitializers()` deploy and answer view calls, but `init` cannot
initialize them (the implementation refuses on purpose); they are usable
only behind a proxy, which the registry does not deploy yet. Their notes
say so.

## The Sepolia launch

```sh
registry/launch/sepolia.sh                          # dry run: hdreg plan fees, the wiring it would send
registry/launch/sepolia.sh --account test --send    # deploy and wire; skips what is done
registry/launch/sepolia.sh --network http://127.0.0.1:5091/rpc --account devnet --send   # a devnet fork
```

It deploys, in order: NativeTokens (the first deployment creates the
HdRegistry with STRK as its value token), tUSD and its faucet (funded
with 1,000,000 tUSD), the Pragma STRK/USD oracles, Multicall3, Permit2,
the Uniswap v4 set (then a tUSD / native STRK pool initialized at
Pragma's price and seeded with a full-range position of $SEED_STRK STRK,
default 1,000), Morpho Blue with AdaptiveCurveIrm (a tUSD market against
native STRK, LLTV 77%, seeded with 50,000 tUSD), the MetaMorpho vault
(cap submitted; the 24 h `acceptCap` and `setSupplyQueue` commands are
printed at the end), the ENS set with its PublicResolver, Seaport over
its ConduitController, the ready-for-integration contracts, and last
governance/sepolia.sh (Morpho Blue and the PoolManager to the timelock).
It needs Foundry's `cast` for ABI encoding and keccak.

## Seeding the Sepolia apps

```sh
registry/launch/seed-sepolia.sh                                    # dry run: reads, simulations, fee estimates per section
registry/launch/seed-sepolia.sh --account test --voter v1 --voter v2 --buyer b1 --send
registry/launch/seed-sepolia.sh --account test --only uniswap,morpho --send
```

Sections (`--only ens,seaport,uniswap,vault,morpho,gov,vault2,eas`, all by default):

- ens: four .eth names, commit then register with the PublicResolver
  (addr, url, description), one primary name.
- seaport: a native STRK listing, a tUSD offer, and a tUSD listing that
  `--buyer` fills with `fulfillBasicOrder`; orders recorded with
  `Seaport.validate`.
- uniswap: a narrow position around the price of the tUSD / STRK pool and
  8 swaps in both directions through the UniversalRouter (Permit2), with
  the price impact of each.
- vault: MetaMorpho acceptCap, setSupplyQueue, a 10,000 tUSD deposit.
- morpho: STRK collateral and a tUSD borrow on the market; prints
  utilization and APYs.
- gov: a treasury top-up, vSTRK locks for the deployer and each `--voter`,
  proposal 1 (enableLltv 91.5% and a 7-day STRK stream) voted For /
  Against / Abstain and executed, proposal 2 (enableLltv 86%) left Active.
- vault2: a Morpho Vault V2 over tUSD from VaultV2Factory (fixed salt),
  named "hyperdrive tUSD Vault V2" (hdtUSDv2), the deployer as owner,
  curator and allocator, a MorphoMarketV1AdapterV2 with caps on the
  adapter, STRK collateral and the tUSD / STRK market (submit and the call
  in one vault `multicall`, timelocks being 0), a 10,000 tUSD deposit and
  6,000 allocated to the market, which is also the liquidity market.
- eas: the naming schema (`bytes32 schemaId,string name`, UID
  0x44d562ac...87fc as on Ethereum) and three schemas, each named; a build
  attestation of every contract in the deployment record (slug, repo,
  hyperdrive commit, class hash; recipient the contract) by `multiAttest`;
  8 attestations by the deployer and the voters, one revoked, one expiring
  after a day, one with a `refUID`; a timestamp of keccak256("hyperdrive").

`--voter` and `--buyer` are sncast accounts you create and fund; the
script passes their names to `hyperdrive --account` and reads no keys.
The header of the script lists what each account needs, measured on a
fork. Each step is skipped when the chain shows it done. The ABIs it calls
with are `launch/SeedAbi.sol`. On a devnet fork of Sepolia, use
`--network http://127.0.0.1:5090/rpc --state registry/state/sepolia.json`
and `devnet:N` accounts.

## Testing on a local devnet

```sh
~/.hyperdrive/bin/starknet-devnet --seed 0 --port 5090 &   # the one `hyperdrive doctor` installs
export HD_NETWORKS_FILE=/tmp/hd-devnet-networks.toml   # keep the devnet's registry out of ~/.hyperdrive
$H deploy --all --network http://127.0.0.1:5090/rpc --account devnet
```

Accounts are hyperdrive's: an sncast account name (from
~/.starknet_accounts/starknet_open_zeppelin_accounts.json or
`--accounts-file`), `--keystore` with `--address`, or `devnet`. hdreg never
reads or prints keys; it passes the account name to `hyperdrive`.

## Anyone can check

```sh
hyperdrive verify <eth address> [--config registry/configs/<slug>.toml] --starknet <address> --network sepolia
hyperdrive verify ... --attest --account <theirs>      # add their own attestation
hyperdrive attestations show <eth or starknet address> --network sepolia
```

`verify` fetches the sources Sourcify matched against the chain, builds
them with the contract's own solc version and prints the class hashes a
correct deployment has; with `--starknet` it compares them with the
deployed class and checks the part classes are declared.
