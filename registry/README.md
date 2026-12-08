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
