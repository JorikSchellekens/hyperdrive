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
reproduced and matched, not deployed), `builds` (compiles, not verified),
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
