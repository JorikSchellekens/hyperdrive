# Registry site data

The pipeline (registry/ tooling) writes static JSON; the explorer site
(registry/site) reads only these files. Both sides keep to this schema;
change it here first.

All numbers are measured, never estimated. Missing data is `null` (the
site says "not yet measured"), never a made-up value.

## `data/index.json`

```json
{
  "generated_at": "2026-12-06T18:00:00Z",
  "hyperdrive": { "version": "0.x.y", "commit": "abc1234" },
  "network": "SN_SEPOLIA",
  "registry_address": "0x...",          // attestation registry on Starknet, or null
  "contracts": [ <summary>, ... ]
}
```

`<summary>`: `slug`, `name`, `protocol`, `kind` (dex, lending, stablecoin,
restaking, infra, token, nft, ...), `status`, `ethereum.address`,
`starknet.address` (or null), `tiers` (counts), `fits` (bool),
`gas_headline` (one call: `{ call, evm_gas, l2_gas }` or null).

`status`: `deployed` (live on Starknet and attested), `verified` (build
reproduced and matched, no on-chain attestation), `builds` (compiles, not verified),
`failing` (does not compile or does not fit; `failure` says why).

## `data/contracts/<slug>.json`

```json
{
  "slug": "uniswap-v4-pool-manager",
  "name": "PoolManager",
  "protocol": "Uniswap v4",
  "kind": "dex",
  "description": "One sentence: what it does.",
  "status": "deployed",
  "failure": null,
  "ethereum": {
    "chain_id": 1,
    "address": "0x...",
    "proxy": null,                       // proxy address when this is an implementation
    "sourcify": "full",                  // full | partial | null
    "source_url": "https://sourcify.dev/...",
    "solc": "0.8.26",
    "optimizer_runs": 44444444,
    "via_ir": true,
    "compilation_target": "src/PoolManager.sol:PoolManager"
  },
  "starknet": {
    "network": "SN_SEPOLIA",
    "address": "0x...",                  // null until deployed
    "alias": "0x...",                    // the EVM address the contract sees as address(this)
    "deploy_tx": "0x...",
    "classes": [ { "name": "PoolManager", "class_hash": "0x...", "casm_felts": 79610 } ],
    "build_seconds": 3.7
  },
  "check": {
    "tiers": { "exact": 1234, "mapped": 48, "divergent": 3, "blocked": 0 },
    "findings": [
      { "code": "HD0151", "tier": "divergent", "title": "block.timestamp follows Starknet block cadence",
        "file": "src/PoolManager.sol", "line": 120, "snippet": "if (block.timestamp > deadline) ...",
        "acknowledged": "deadlines in seconds; cadence irrelevant" }
    ]
  },
  "assumptions": [ { "id": "A-ALIAS", "text": "..." } ],
  "tests": {
    "diff_runs": [ { "call": "initialize(...)", "match": true, "evm_gas": 51234, "l2_gas": 812345 } ],
    "summary": "12 calls match the EVM on return data, reverts, events and storage"
  },
  "gas": [ { "call": "swap(...)", "evm_gas": 120000, "l2_gas": 2100000, "l2_gas_typed": 2300000 } ],
  "reproduce": "hyperdrive verify 0x... --starknet 0x... --network sepolia",
  "attestations": [ { "attester": "0x...", "tx": "0x...", "time": "2026-12-06T18:00:00Z", "kind": "rebuild" } ]
}
```

## Additions (2026-12-06, from building the site)

- `index.sample: bool`: the data is a sample (the site shows a banner).
- `build.solc`: the solc version hyperdrive built with, next to
  `ethereum.solc` (the deployed one). Verification needs them equal; the
  site shows both when they differ.
- Findings: `column` (1-based) and `count` (identical findings at the same
  code merged; `line` is the first). Mapped findings may be summarised per
  code to keep pages small.
- `gas[]` rows: `ok: bool` (false: the call reverted; its cost is not the
  call's cost).
- `check.tiers` may be `null` when `check` could not run (see `failure`).
- `name` is unique across the registry (e.g. "UniversalRouter v2" and
  "UniversalRouter v1.2"); `slug` stays the URL key.
- `gas_headline` is chosen by the pipeline (the catalog's `headline` call
  for the contract, else the first successful measured call).

## Additions (2026-12-06, the contract explorer)

- `index.networks`: per network key (the value of `index.network` and
  `starknet.network`), what the browser needs to talk to it:

  ```json
  "networks": {
    "SN_SEPOLIA": {
      "name": "Starknet Sepolia",
      "chain_id": "0x534e5f5345504f4c4941",
      "rpc": ["https://starknet-sepolia.drpc.org", "/rpc/sepolia"],
      "explorer": "https://sepolia.voyager.online",
      "registry": "0x...",                  // HdRegistry: alias_of, resolve, value_token
      "value_token": "0x...",               // optional; the registry's value_token() wins
      "dev": false                          // true only for a local devnet
    }
  }
  ```

  Every field is optional: the site falls back to its built-in name,
  explorer and RPC list for `SN_SEPOLIA` and `SN_MAIN`, the chain id
  encoded from the key, and `index.registry_address` for `registry`.
  `rpc` endpoints are tried in order. A mainnet entry later is data only.
- `abi` (per contract): solc's JSON ABI of the deployed contract, as
  solc writes it (`internalType` kept: struct names in forms). With
  `starknet.address` it turns on the Read, Write and Events tabs. The site
  serves it as `/contracts/<slug>/abi.json` (not inlined in the page).
- `starknet.entry_points`: Solidity signature (`transfer(address,uint256)`)
  -> typed Starknet entry point name (`transfer`), as
  crates/hd-lower/src/typed.rs `generate` names them (`Typed::entries`).
  Functions without a typed entry point are absent and are called through
  `__evm_call`. Optional: without it the site computes names with
  typed.rs's rules (snake case, overload suffixes). The pipeline should
  write it from the build so the two never disagree; `hyperdrive build`
  does not write it to `out/` yet (registry/site/tools/devnet_data.py
  computes it and checks every name is in the class ABI).
- `starknet.deploy_block`: block number of `deploy_tx`, where the Events
  tab stops scanning back. Without it the scan can go back to block 0.
- `starknet.classes[0]` is the deployed (main) class; split part classes
  follow. The Overview compares `classes[0].class_hash` with
  `starknet_getClassHashAt(address)`.

## Additions (2026-12-11, licenses and the protocol directory)

- `license` (per contract, in `index.json` summaries and
  `contracts/<slug>.json`): the licenses of the verified sources, measured
  by `hdreg site` from the SPDX tags in `registry/work/<slug>/sourcify.json`
  (the Sourcify sources `hdreg sync` laid out), plus the catalog's
  `[contract.license]` details. `null` when the sources were never fetched.

  ```json
  "license": {
    "spdx": "BUSL-1.1",                   // the core file's tag: the file that defines the deployed contract; null if untagged
    "file": "lib/v4-core/src/PoolManager.sol",
    "files": [ { "id": "MIT", "count": 147 }, { "id": "BUSL-1.1", "count": 28 } ],  // per SPDX expression, most files first
    "untagged": 0,                        // source files without a tag
    "total": 179,                         // source files
    "business": true,                     // spdx is a business license (BUSL-*, LZBL-*): production use needs the licensor's grant
    "text": "https://...",                // license text: the catalog's, else spdx.org for listed identifiers, else null
    "licensor": "Universal Navigation Inc.",          // catalog; null when not given
    "change_date": "the earlier of 2027-06-15 or ...", // catalog, as the license states it
    "converts_by": "2027-06-15",          // catalog, YYYY-MM-DD: the latest date it converts
    "change_license": "MIT",              // catalog
    "grant": "Additional Use Grants listed at ...",   // catalog: how production use is granted before then
    "repository": null,                   // catalog: the repository's license when the core file is untagged
    "note": null                          // catalog
  }
  ```

  An SPDX tag is the text after the first `SPDX-License-Identifier:` up to
  the end of the line or `*/`, as solc reads it. Nothing here is enforced
  on-chain. The site compares `converts_by` with `generated_at` to say
  whether a business license has converted.
- `index.protocols`: `[{ "name", "about" }]` from the catalog's
  `[[protocol]]` tables (for protocols a shown contract uses): what each
  protocol is on Ethereum, for the site's protocol directory.
