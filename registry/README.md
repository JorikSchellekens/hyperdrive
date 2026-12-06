# Registry

Verified Starknet equivalents of Ethereum contracts (SPEC.md, M12).

```
catalog.toml          the contracts the registry tracks (git-tracked, edit by hand or `hdreg add`)
configs/<slug>.toml   hyperdrive.toml per contract, generated from the catalog by `hdreg sync`
scenarios/<slug>.scenario   optional differential test (calls, run on Cairo and revm; gives gas)
state/<network>.json  what `hdreg deploy` / `hdreg attest` did on a network (git-tracked; devnet ignored)
cairo/attestations.cairo    HdAttestations, the on-chain attestation registry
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
$H registry --network sepolia --account me      # once per network: HdAttestations, owned by `me`
$H deploy wld --network sepolia --account me    # skips what the network already runs
$H attest wld --network sepolia --account me    # rebuild, compare with the chain, record on-chain
$H feature wld --network sepolia --account me   # owner curation (also: revoke --reason)
$H site                          # registry/site/data per SCHEMA.md
$H publish --dry-run             # site data, `uv run registry/site/build.py`, rsync to $HDREG_REMOTE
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
