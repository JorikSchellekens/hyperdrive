#!/usr/bin/env python3
"""Build the hyperdrive registry site: static HTML from the registry JSON.

    uv run registry/site/build.py                      # data from registry/site/data
    uv run registry/site/build.py --data registry/site/sample-data
    uv run registry/site/build.py --data DIR --out DIR --base-url URL

Python standard library only. Reads index.json and contracts/<slug>.json
(registry/SCHEMA.md), docs/diagnostics.md (for the code table) and, for the
apps' contract addresses, registry/state/<network>.json; writes
registry/site/dist/. The site renders only what the JSON says: a null is
shown as "not yet measured" (or "not deployed" for deploy fields), and a
contract page leaves out a section whose data is all null.
"""

import argparse
import hashlib
import html
import json
import re
import shutil
import sys
import tomllib
from datetime import datetime
from pathlib import Path
from urllib.parse import urlparse

from og_cards import OGBuilder

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
GITHUB = "https://github.com/JorikSchellekens/hyperdrive"
DOCS = GITHUB + "/blob/main/docs"
# static/install.sh, served at /install.sh.
INSTALL = "curl -fsSL https://hyperdrive.mempoolsurfer.com/install.sh | sh"
INSTALL_SOURCE = f"cargo install --locked --git {GITHUB} hyperdrive"
LIMIT = 81920
TIERS = ["exact", "mapped", "divergent", "blocked"]
STATUSES = ["deployed", "verified", "builds", "failing"]
STATUS_TEXT = {
    "deployed": "live on Starknet and attested",
    "verified": "build reproduced and matched, no on-chain attestation",
    "builds": "compiles and fits, not verified yet",
    "failing": "does not compile or does not fit yet",
}
TIER_TEXT = {
    "exact": "proved equivalent, no assumption",
    "mapped": "equivalent under a recorded assumption",
    "divergent": "behaves differently on Starknet",
    "blocked": "cannot be preserved; the source must change",
}
NETWORKS = {
    "SN_SEPOLIA": ("Starknet Sepolia", "https://sepolia.voyager.online", "https://sepolia.starkscan.co"),
    "SN_MAIN": ("Starknet", "https://voyager.online", "https://starkscan.co"),
}
# The network switch at the top right of every page (site.js), in menu
# order. key: the network key of the site data (index.json `network`); the
# entry with the site's key is the current one, shown checked. short: the
# switch's label. status: "live" (deployed; `site` is the URL of its
# registry site, None while there is none) or "soon" (listed, disabled,
# "Coming soon"). note: one line under the name. link: (text, primary source).
SITE_NETWORKS = [
    {"key": "SN_SEPOLIA", "name": "Starknet Sepolia", "short": "Sepolia", "testnet": True, "status": "live", "site": None,
     "note": "Everything on this site runs here. Tokens have no value."},
    {"key": "SN_MAIN", "name": "Starknet mainnet", "short": "Mainnet", "testnet": False, "status": "soon", "site": None},
    {"key": "SN_L1_TESTNET", "name": "Starknet L1 testnet", "short": "L1 testnet", "testnet": True, "status": "soon", "site": None,
     "note": "StarkWare published the Starknet L1 node code on 2026-12-09. hyperdrive will deploy there when the public testnet launches.",
     "link": ("StarkWare's announcement", "https://www.starknet.io/l1")},
]
# The last line of the network menu.
NETWORK_FOOT = "Sepolia only for now. Mainnet deployment needs a governance-approved plan."
# Browser RPC endpoints when index.json `networks` gives none (SCHEMA.md).
# publicnode answers CORS for any origin and serves JSON-RPC batches;
# drpc's free plan refuses batches of more than 3 requests (measured
# 2026-12-06), so it is the fallback.
DEFAULT_RPC = {
    "SN_SEPOLIA": ["https://starknet-sepolia-rpc.publicnode.com", "https://starknet-sepolia.drpc.org"],
    "SN_MAIN": ["https://starknet-rpc.publicnode.com", "https://starknet.drpc.org"],
}
ETH = {1: ("Ethereum", "https://etherscan.io"), 11155111: ("Sepolia", "https://sepolia.etherscan.io")}
# Contracts with an `integration` text (bridges, oracle networks): deployed,
# waiting for their off-chain network. The call to action opens a prefilled
# GitHub issue.
INTEGRATION_TEXT = "on-chain contracts deployable; an off-chain network must be connected"
INTEGRATION_CTA = "Work on this protocol? Reach out to get it live."


def integration_issue(protocol):
    from urllib.parse import quote
    return f"{GITHUB}/issues/new?title=" + quote(f"Integration: {protocol}")
# The /apps/ pages: which registry slugs each part of an app uses.
# WETH9 is not a part: the PositionManager and UniversalRouter are deployed
# with WETH 0x0 (WRAP/UNWRAP revert; native STRK is currency 0).
UNISWAP = {"poolManager": "uniswap-v4-pool-manager", "permit2": "uniswap-permit2", "router": "uniswap-universal-router-v2",
           "positionManager": "uniswap-v4-position-manager", "stateView": "uniswap-v4-state-view", "quoter": "uniswap-v4-quoter"}
UNISWAP_TOKENS = ["test-usd"]
# Starknet's native tokens linked as ERC20s (registry/native/<file>.toml [links]), by network.
NATIVE_LINKS = {"SN_SEPOLIA": "sepolia.toml"}
MORPHO = "morpho-blue"
# The ENS app (/apps/ens/): the page exists once the controller is deployed;
# the PublicResolver is optional (without it names register with no resolver).
ENS = {"controller": "ens-eth-registrar-controller", "registry": "ens-registry", "baseRegistrar": "ens-base-registrar",
       "nameWrapper": "ens-name-wrapper", "reverseRegistrar": "ens-reverse-registrar", "priceOracle": "ens-price-oracle",
       "publicResolver": "ens-public-resolver"}
# MetaMorpho vaults on the registry's Morpho Blue: slug -> the vault's name on
# chain (the catalog name is the Ethereum original's). Their pages are the
# Morpho app opened on the vault; /apps/morpho/ lists them under Earn.
METAMORPHO = {"metamorpho-steakhouse-usdc": "hyperdrive Test USD Vault"}
# Morpho Vault V2 (in the Morpho app: Earn lists the vaults VaultV2Factory
# created, Curate creates and sets one up): app part -> registry slug. Both
# optional; the app says which one is not deployed on the network.
VAULT_V2 = {"factory": "morpho-vault-v2-factory", "adapterFactory": "morpho-market-v1-adapter-v2-factory"}
MORPHO_IRM = "morpho-adaptive-curve-irm"
# Ethereum Attestation Service (/apps/eas/): the page exists once EAS is
# deployed; the SchemaRegistry is read from EAS.getSchemaRegistry() when it
# is not in the data or state.
EAS = {"eas": "eas", "registry": "eas-schema-registry"}
# The Starknet Sepolia STRK faucet: Starknet's docs list "Sepolia Faucet:
# Starknet Foundation" at this URL (docs.starknet.io/llms-full.txt, tools
# section, checked 2026-12-10; the quickstarts also link
# starknet-faucet.vercel.app).
STRK_FAUCET = "https://faucet.starknet.io/"
# Who signs attestations: known attester accounts -> label. Others are "independent".
ATTESTERS = {"0x03d53ff2d49e32c690fc87670dbaaf49179b675dc6fb1a23aa13ae32f526e736": "hyperdrive maintainer"}
# Seaport: the marketplace contract, the NFT collections its app lists
# (slug -> name, standard, how the app names items), the ENS registrar
# controller (its NameRegistered logs name .eth tokens) and the test
# stablecoin listings and offers are priced in.
SEAPORT = "seaport-1-6"
SEAPORT_NFTS = {"ens-base-registrar": ("ENS .eth names", "erc721", "ens-registrar"), "ens-name-wrapper": ("ENS wrapped names", "erc1155", "ens-wrapper"),
                "uniswap-v4-position-manager": ("Uniswap v4 positions", "erc721", "v4-position")}
ENS_CONTROLLER = "ens-eth-registrar-controller"
TUSD = "test-usd"
# Test token faucets (registry/oracles/src/Faucet.sol): registry state slug ->
# the slug of the token it gives. The Morpho, Uniswap and that token's pages
# show "Get test <symbol>" once the faucet is in registry/state/<network>.json.
FAUCETS = {"faucet-tusd": "test-usd"}
# Governance (registry/governance): app part -> registry state slug. The
# page /apps/governance/ shows once the Governor is in registry state; the
# votes token, timelock and vSTRK are read from the Governor, so only the
# Governor is required.
GOVERNANCE = {"governor": "hyper-governor", "timelock": "gov-timelock", "votes": "vstrk-votes", "streams": "token-streams"}
# The governance page (/governance/; /apps/governance/ redirects to it,
# hash routes included).
GOV_PATH = "/governance/"
# Contracts the launch hands to the timelock (registry/launch/sepolia.sh):
# slug -> [(owner-only function, what a passed proposal changes with it)].
# The governance page reads owner() of these and of every deployed contract
# whose ABI has owner(), and lists those the timelock owns; contract pages of
# these slugs carry the "Governed by STRK holders" badge.
GOVERNED = {
    "morpho-blue": [
        ("enableLltv", "allow a liquidation LTV for new markets"),
        ("enableIrm", "allow an interest rate model for new markets"),
        ("setFee", "set a market's protocol fee (at most 25% of interest)"),
        ("setFeeRecipient", "set the address that receives protocol fees"),
        ("setOwner", "hand the contract to a new owner"),
    ],
    "uniswap-v4-pool-manager": [
        ("setProtocolFeeController", "set the contract that sets pool protocol fees (at most 0.1% of a swap) and collects them"),
        ("transferOwnership", "hand the contract to a new owner"),
    ],
}
# Fee recipient setters a proposal can call ("Set fee recipient", the proposal builder):
# slug -> (Solidity signature, what the address becomes).
FEE_RECIPIENT = {
    "morpho-blue": ("setFeeRecipient(address)", "receives Morpho Blue's market fees, as supply shares"),
    "metamorpho-steakhouse-usdc": ("setFeeRecipient(address)", "receives the vault's performance fee, as vault shares"),
    "uniswap-v4-pool-manager": ("setProtocolFeeController(address)", "becomes the protocol fee controller: it sets pool protocol fees and collects them to any address"),
}
LICENSE_NAMES = {"BUSL-1.1": "Business Source License 1.1", "LZBL-1.2": "LayerZero Business License 1.2"}
GOVERNED_NAMES = {"morpho-blue": "Morpho Blue", "uniswap-v4-pool-manager": "Uniswap v4 PoolManager"}
# The live numbers of the governance page and the home band: data-k -> label
# (apps/govstats.js reads them; a number shows once it is above 0).
GOV_NUMBERS = [("vstrk", "vSTRK locked"), ("quorum", "votes for quorum"), ("proposals", "proposals"),
               ("governed", "contracts owned by the timelock"), ("treasury", "STRK in the treasury")]
# Names of app contracts that may be deployed before they are in the catalog.
STATE_NAMES = {"uniswap-v4-state-view": "StateView", "uniswap-v4-quoter": "V4Quoter", "weth9": "WETH9", "faucet-tusd": "Test USD faucet",
               "test-usd": "hyperdrive Test USD", "hyper-governor": "HyperGovernor", "gov-timelock": "GovTimelock",
               "vstrk-votes": "VSTRKVotes", "token-streams": "TokenStreams",
               "ens-public-resolver": "PublicResolver", "eas": "EAS", "eas-schema-registry": "SchemaRegistry",
               "morpho-vault-v2-factory": "VaultV2Factory", "morpho-market-v1-adapter-v2-factory": "MorphoMarketV1AdapterV2Factory",
               "morpho-adaptive-curve-irm": "AdaptiveCurveIrm"}

# The home page's "Live on Starknet" table: protocol, contract label, the
# registry slugs it covers (a row shows once one of them is deployed) and the
# label of its app link. Status and links come from the data.
LIVE = [
    ("Uniswap v4", "PoolManager and periphery", ["uniswap-v4-pool-manager", "uniswap-v4-position-manager", "uniswap-universal-router-v2"], "Swap and LP"),
    ("Morpho", "Morpho Blue", ["morpho-blue"], "Lend and borrow"),
    ("Morpho", "MetaMorpho vault", ["metamorpho-steakhouse-usdc"], "Vault"),
    ("ENS", "ETHRegistrarController and NameWrapper", ["ens-eth-registrar-controller", "ens-name-wrapper"], "Register names"),
    ("Morpho", "Vault V2 factories", list(VAULT_V2.values()), "Earn and curate"),
    ("Seaport", "Seaport 1.6", [SEAPORT], "NFT marketplace"),
    ("Ethereum Attestation Service", "EAS and SchemaRegistry", list(EAS.values()), "Attest"),
    ("Uniswap", "Permit2", ["uniswap-permit2"], None),
]

e = html.escape


def theorem_count():
    """How many theorems `hyperdrive prove` checks: the entries of THEOREMS in prove.rs, or None."""
    path = REPO / "crates" / "hyperdrive" / "src" / "cmd" / "prove.rs"
    try:
        text = path.read_text()
        block = text[text.index("pub const THEOREMS"):]
        block = block[:block.index("\n];")]
    except (OSError, ValueError):
        return None
    n = len(re.findall(r'^\s*\((?:\s*$|\s*")', block, re.M))
    return n or None


# ---------------------------------------------------------------- helpers

def num(v, unit=""):
    if v is None:
        return '<span class="nm">not yet measured</span>'
    return f"{v:,}{unit}"


def inline(text):
    """Escape, then render `code` spans."""
    return re.sub(r"`([^`]+)`", r"<code>\1</code>", e(text or ""))


def cap(t):
    """Sentence case for text that starts lowercase; hyperdrive stays lowercase."""
    t = t or ""
    return t if t.startswith("hyperdrive") else t[:1].upper() + t[1:]


def short(addr):
    if not addr:
        return ""
    return addr if len(addr) <= 14 else f"{addr[:6]}…{addr[-4:]}"


ICON = {
    "copy": '<svg viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.4" aria-hidden="true"><rect x="5.5" y="5.5" width="8" height="8" rx="1.5"/><path d="M10.5 5.5V3.5a1 1 0 0 0-1-1h-6a1 1 0 0 0-1 1v6a1 1 0 0 0 1 1h2"/></svg>',
    "search": '<svg viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.5" aria-hidden="true"><circle cx="7" cy="7" r="4.5"/><path d="m10.5 10.5 3 3"/></svg>',
    "sun": '<svg class="theme-light" viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.4" aria-hidden="true"><circle cx="8" cy="8" r="3"/><path d="M8 1.5v1.5M8 13v1.5M1.5 8H3M13 8h1.5M3.4 3.4l1 1M11.6 11.6l1 1M3.4 12.6l1-1M11.6 4.4l1-1"/></svg>',
    "moon": '<svg class="theme-dark" viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.4" aria-hidden="true"><path d="M13.5 9.5A5.5 5.5 0 0 1 6.5 2.5a5.5 5.5 0 1 0 7 7Z"/></svg>',
    "github": '<svg viewBox="0 0 16 16" fill="currentColor" aria-hidden="true"><path d="M8 .2a8 8 0 0 0-2.5 15.6c.4 0 .5-.2.5-.4v-1.5c-2.2.5-2.7-1-2.7-1-.4-.9-.9-1.2-.9-1.2-.7-.5.1-.5.1-.5.8.1 1.2.8 1.2.8.7 1.3 1.9.9 2.3.7.1-.5.3-.9.5-1.1-1.8-.2-3.6-.9-3.6-4 0-.9.3-1.6.8-2.1-.1-.2-.4-1 .1-2.1 0 0 .7-.2 2.2.8a7.5 7.5 0 0 1 4 0c1.5-1 2.2-.8 2.2-.8.4 1.1.2 1.9.1 2.1.5.6.8 1.3.8 2.1 0 3.1-1.9 3.7-3.6 3.9.3.3.5.8.5 1.5v2.2c0 .2.1.5.6.4A8 8 0 0 0 8 .2Z"/></svg>',
    "vote": '<svg viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.4" aria-hidden="true"><rect x="2.5" y="7" width="11" height="6.5" rx="1.5"/><path d="M5 7V3.5h6V7M6.5 5h3"/></svg>',
    "eth": '<svg viewBox="0 0 16 16" aria-hidden="true"><path fill="currentColor" opacity=".55" d="M8 1 3.5 8.3 8 11l4.5-2.7z"/><path fill="currentColor" d="M8 12 3.5 9.3 8 15.5l4.5-6.2z"/></svg>',
    "stark": '<svg viewBox="0 0 16 16" aria-hidden="true"><path fill="currentColor" d="M8 1.5c.5 3.3 1.5 4.3 4.8 4.8-3.3.5-4.3 1.5-4.8 4.8-.5-3.3-1.5-4.3-4.8-4.8C6.5 5.8 7.5 4.8 8 1.5Z" transform="translate(0 1.2)"/></svg>',
    "share": '<svg viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.4" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><circle cx="12" cy="3.5" r="2"/><circle cx="4" cy="8" r="2"/><circle cx="12" cy="12.5" r="2"/><path d="m5.8 7 4.4-2.5M5.8 9l4.4 2.5"/></svg>',
}

MARK = ('<svg viewBox="0 0 256 256" aria-hidden="true"><defs>'
        '<linearGradient id="mbg" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="#25228C"/><stop offset=".55" stop-color="#12105E"/><stop offset="1" stop-color="#08083A"/></linearGradient>'
        '<linearGradient id="mst" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="#fff"/><stop offset=".6" stop-color="#FFE6DC"/><stop offset="1" stop-color="#FFB49A"/></linearGradient>'
        '<linearGradient id="mbar" x1="0" y1="0" x2="1" y2="0"><stop offset="0" stop-color="#EC796B" stop-opacity="0"/><stop offset=".55" stop-color="#F59A82" stop-opacity=".85"/><stop offset="1" stop-color="#fff"/></linearGradient></defs>'
        '<rect x="8" y="8" width="240" height="240" rx="58" fill="url(#mbg)"/>'
        '<rect x="59" y="94.5" width="54" height="7" rx="3.5" fill="url(#mbar)"/><rect x="42" y="124" width="92" height="8" rx="4" fill="url(#mbar)"/><rect x="59" y="154.5" width="54" height="7" rx="3.5" fill="url(#mbar)"/>'
        '<path d="M146 68c6.7 40.8 19.2 53.3 60 60-40.8 6.7-53.3 19.2-60 60-6.7-40.8-19.2-53.3-60-60 40.8-6.7 53.3-19.2 60-60Z" fill="url(#mst)"/></svg>')


def copy_btn(text, label):
    return f'<button class="copy" type="button" data-copy="{e(text)}" aria-label="Copy {e(label)}">{ICON["copy"]}</button>'


def share_btn(url, title, label):
    return (f'<button class="share" type="button" data-share-url="{e(url)}" data-share-title="{e(title)}" '
            f'aria-label="Share {e(label)}">{ICON["share"]}<span>Share</span></button>')


def trim_desc(text, limit=160):
    t = " ".join((text or "").replace("\u2014", " - ").replace("\u2013", "-").split())
    if len(t) <= limit:
        return t
    cut = t[: limit - 3].rsplit(" ", 1)[0].rstrip(" ,;:-")
    return cut + "..."


def addr(a, label):
    if not a:
        return '<span class="faint">not deployed</span>'
    return f'<span class="addr"><span title="{e(a)}">{e(short(a))}</span>{copy_btn(a, label)}</span>'


def badge(status):
    return f'<span class="badge {e(status)}" title="{e(STATUS_TEXT.get(status, ""))}">{e(status)}</span>'


def integration_badge():
    return f'<span class="badge integration" title="{e(INTEGRATION_TEXT)}">ready for integration</span>'


def tier_badge(t):
    return f'<span class="badge {e(t)}">{e(t)}</span>'


def cmd(text):
    return f'<div class="cmd"><pre tabindex="0"><code>{e(text)}</code></pre>{copy_btn(text, "command")}</div>'


# ---------------------------------------------------------------- data

def load_diagnostics():
    """Code table and tier table from docs/diagnostics.md (generated by `hyperdrive explain --markdown`)."""
    path = REPO / "docs" / "diagnostics.md"
    codes = {}
    if not path.exists():
        return codes
    for line in path.read_text().splitlines():
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) == 4 and re.fullmatch(r"HD\d{4}", cells[0]):
            codes[cells[0]] = {"tier": cells[1], "meaning": cells[2], "todo": cells[3]}
    return codes


def load_logos():
    """registry/logos.toml: per slug, the logo id and its source (see tools/fetch_logos.py)."""
    path = REPO / "registry" / "logos.toml"
    if not path.exists():
        return {}, {}, {}
    conf = tomllib.loads(path.read_text())
    logos = {}
    for lid, meta in (conf.get("logo") or {}).items():
        files = [HERE / "static" / "logos" / f"{lid}-{size}.webp" for size in (96, 192)]
        if all(f.exists() for f in files):
            v = hashlib.sha256(b"".join(f.read_bytes() for f in files)).hexdigest()[:8]
            logos[lid] = dict(meta, id=lid, v=v)
    slugs = {s: logos[lid] for s, lid in (conf.get("contracts") or {}).items() if lid in logos}
    # Slugs listed with "" have no logo on purpose (no protocol fallback).
    none = {s for s, lid in (conf.get("contracts") or {}).items() if not lid}
    return logos, slugs, conf.get("projects") or {}, none


def protocol_fallback(slug_logo, none, contracts):
    """A contract without its own logo shows its protocol's: the logo of another
    contract of the same protocol (StateView gets Uniswap's, the ENS registry ENS's).
    contracts: [(slug, protocol)]."""
    by_proto = {}
    for slug, proto in contracts:
        if slug in slug_logo and proto:
            by_proto.setdefault(proto, slug_logo[slug])
    out = dict(slug_logo)
    for slug, proto in contracts:
        if slug not in out and slug not in none and proto in by_proto:
            out[slug] = by_proto[proto]
    return out


def needs_line(text):
    """The first clause of an `integration` text, without parentheses: what the
    off-chain side must provide, in one line."""
    t = re.sub(r"\s*\([^)]*\)", "", (text or "").strip())
    t = re.split(r"(?<=[.;])\s|,\s(?:and|with|then)\s|\.\s*$", t, maxsplit=1)[0].rstrip(".;, ")
    return t if len(t) <= 110 else t[:107].rstrip() + "..."


def norm_felt(a):
    """0x-hex felt with 64 digits, lowercase (attester addresses come padded or not)."""
    try:
        return "0x" + format(int(a, 16), "064x")
    except (TypeError, ValueError):
        return a or ""


def attester_label(a):
    return ATTESTERS.get(norm_felt(a), "independent")


def monogram(label):
    m = re.search(r"[A-Za-z0-9]", label or "")
    return m.group(0).upper() if m else "?"


def load_state(state_dir, network):
    """registry/state/<network>.json files whose chain_id is the site's network: slug -> deployment."""
    out = {}
    if not state_dir or not state_dir.is_dir():
        return out
    for p in sorted(state_dir.glob("*.json")):
        try:
            st = json.loads(p.read_text())
        except (OSError, ValueError):
            continue
        if st.get("chain_id") == network:
            # Only deployments on the file's current HdRegistry: records left
            # from an earlier registry are not deployed, and their EVM aliases
            # (CREATE-style, per registry) collide with the current ones.
            reg = st.get("hd_registry")
            out.update({k: v for k, v in (st.get("contracts") or {}).items() if not reg or v.get("registry") in (None, reg)})
    return out


def native_links(network):
    """[(symbol, evm alias)] of the native token links of a network, from registry/native/<network>.toml."""
    name = NATIVE_LINKS.get(network)
    path = REPO / "registry" / "native" / name if name else None
    if not path or not path.exists():
        return []
    import tomllib
    links = tomllib.loads(path.read_text()).get("links") or {}
    return [(sym, v["evm"]) for sym, v in links.items() if isinstance(v, dict) and v.get("evm")]


def load(data):
    index = json.loads((data / "index.json").read_text())
    contracts = {}
    for s in index["contracts"]:
        p = data / "contracts" / f"{s['slug']}.json"
        contracts[s["slug"]] = json.loads(p.read_text()) if p.exists() else None
    return index, contracts


# ---------------------------------------------------------------- layout

def chain_id_of(key):
    """Starknet chain id of a network key that is a short string (SN_SEPOLIA)."""
    return "0x" + key.encode().hex() if key and len(key) < 32 and key.isascii() else None


class Site:
    def __init__(self, index, contracts, diags, out, base_url, sample, dev_signer=False, state=None):
        self.index, self.contracts, self.diags = index, contracts, diags
        self.state = state or {}
        self.out, self.base, self.sample, self.dev_signer = out, base_url.rstrip("/"), sample, dev_signer
        self.pages = []
        self.logos, self.slug_logo, self.projects, no_logo = load_logos()
        self.glossary = json.loads((HERE / "glossary.json").read_text())["terms"]
        self.slug_logo = protocol_fallback(self.slug_logo, no_logo, [(c["slug"], c.get("protocol")) for c in index["contracts"]])
        css = (HERE / "static" / "style.css").read_bytes()
        js = (HERE / "static" / "site.js").read_bytes()
        xjs = b"".join(p.read_bytes() for p in sorted((HERE / "static" / "x").glob("*.js")))
        self.v = hashlib.sha256(css + js + xjs).hexdigest()[:10]
        host = urlparse(self.base).netloc or "hyperdrive.mempoolsurfer.com"
        self.og = OGBuilder(out, HERE / ".og-cache", HERE / "static" / "og.png", host=host)

    def logo_src(self, slug, size=96):
        lg = self.slug_logo.get(slug)
        return f'/logos/{lg["id"]}-{size}.webp?v={lg["v"]}' if lg else None

    def logo(self, slug, label, cls=""):
        """The project's logo on a neutral tile (its own, else its protocol's), or a
        monogram when there is none. Slug "hyperdrive": hyperdrive's own mark."""
        if slug == "hyperdrive":
            return f'<span class="logo own {cls}">{MARK}</span>'
        src = self.logo_src(slug, 192 if cls == "lg" else 96)
        if src:
            # The monogram sits under the image, so the tile is never blank
            # while the image loads (or if it fails). Logos are 1 to 4 KiB:
            # loaded eagerly (lazy loading left empty tiles on long pages).
            return (f'<span class="logo {cls}"><span class="lm" aria-hidden="true">{e(monogram(label))}</span>'
                    f'<img src="{src}" alt="" width="96" height="96" decoding="async" onload="this.parentNode.classList.add(\'ld\')"></span>')
        return f'<span class="logo mg {cls}" aria-hidden="true">{e(monogram(label))}</span>'

    def project(self, slug, protocol):
        """Who the trademark disclaimer names: the logo's owner, else the protocol."""
        return self.projects.get(slug) or (self.slug_logo.get(slug) or {}).get("project") or protocol or "the original project"

    def network(self, key):
        """A network for the browser: index.json `networks[key]` over the defaults."""
        nets = self.index.get("networks") or {}
        n = dict(nets.get(key) or {})
        name, voyager, _ = NETWORKS.get(key, (key or "Starknet", None, None))
        n.setdefault("name", name)
        n.setdefault("explorer", voyager)
        n.setdefault("chain_id", chain_id_of(key))
        n.setdefault("registry", self.index.get("registry_address") if key == self.index.get("network") else None)
        rpc = n.get("rpc") or DEFAULT_RPC.get(key) or []
        n["rpc"] = [rpc] if isinstance(rpc, str) else rpc
        n["key"] = key
        n["dev"] = bool(n.get("dev"))
        return n

    def interactive(self, d):
        """Does the contract page get Read, Write and Events tabs?"""
        sn = (d or {}).get("starknet") or {}
        if not (sn.get("address") and d.get("abi")):
            return False
        return bool(self.network(sn.get("network") or self.index.get("network"))["rpc"])

    def gov_ready(self):
        """Is the Governor deployed on the site's network (registry state or data), with an RPC to read it?"""
        gov = self.deployment(GOVERNANCE["governor"])
        return bool(gov and gov["evm"] and self.app_network())

    def nav(self, active):
        # Labels shorten on narrow screens (style.css "header fit"): "Trust model"
        # to "Trust", "Governance" to "Gov"; nav-trust and nav-dev hide on phones.
        gov = [(GOV_PATH, 'Gov<span class="hide-ph">ernance</span>', "")] if self.gov_ready() else []
        items = [("/apps/", "Apps", ""), ("/contracts/", "Registry", ""), *gov,
                 ("/developers/", "Developers", "nav-dev"),
                 ("/how-it-works/", 'Trust<span class="hide-xs"> model</span>', "nav-trust")]
        links = "".join(
            f'<a href="{h}" class="{c}"{" aria-current=page" if active == h else ""}>{t}</a>' for h, t, c in items)
        # GitHub is in the footer: the header's room goes to the search and the network switch.
        return (f'{links}<button class="icon-btn" id="theme" type="button" aria-label="Dark theme">{ICON["sun"]}{ICON["moon"]}</button>')

    def net_switch(self):
        """The header's network switch (button) and its menu (rendered after
        the header: the header's backdrop-filter would clip a fixed child).
        site.js opens it. Rows from SITE_NETWORKS; the current one is the
        site data's network."""
        key = self.index.get("network")
        nets = [dict(n) for n in SITE_NETWORKS]
        if not any(n["key"] == key for n in nets):
            # A network without an entry (a local devnet): listed first, current.
            name = self.network(key)["name"]
            nets.insert(0, {"key": key, "name": name, "short": name.replace("Starknet ", ""), "testnet": key != "SN_MAIN",
                            "status": "live", "site": None, "note": "Everything on this site runs here."})
        cur = next(n for n in nets if n["key"] == key)
        chev = '<svg class="chev" viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="m4 6 4 4 4-4"/></svg>'
        check = '<svg class="ck" viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="m3.5 8.5 3 3 6-7"/></svg>'
        tn = '<span class="nt">testnet</span>' if cur["testnet"] else ""
        button = (f'<button type="button" class="netbtn{" test" if cur["testnet"] else ""}" id="netbtn" aria-haspopup="menu" aria-expanded="false" aria-controls="netmenu">'
                  f'<span class="sr">Network: </span><span class="dot" aria-hidden="true"></span><span class="nn">{e(cur["short"])}</span>'
                  f'{" " + tn if tn else ""}{chev}</button>')
        rows = []
        for i, n in enumerate(nets):
            current = n["key"] == key
            soon = n["status"] != "live"
            tag = ('<span class="ni-t soon">Coming soon</span>' if soon else
                   '<span class="ni-t">testnet</span>' if n.get("testnet") else "")
            note = f'<span class="ni-x" id="netx{i}">{e(n["note"])}</span>' if n.get("note") else ""
            attrs = (f'role="menuitemradio" aria-checked="{"true" if current else "false"}" tabindex="-1" class="netit{" cur" if current else ""}{" soon" if soon else ""}" '
                     f'aria-labelledby="netn{i}"' + (f' aria-describedby="netx{i}"' if note else "") + (' aria-disabled="true"' if soon else ""))
            inner = (f'<span class="ni-h"><span class="ni-n" id="netn{i}">{e(n["name"])}</span>{tag}{check if current else ""}</span>{note}')
            if n["status"] == "live" and not current and n.get("site"):
                rows.append(f'<a {attrs} href="{e(n["site"])}">{inner}</a>')
            else:
                rows.append(f'<div {attrs}>{inner}</div>')
            if n.get("link"):
                text, href = n["link"]
                rows.append(f'<a role="menuitem" tabindex="-1" class="netlink" href="{e(href)}" rel="noopener">{e(text)}</a>')
        menu = (f'<div class="wpop netpop" id="netpop" hidden><p class="netk" id="netk">Network</p>'
                f'<div role="menu" id="netmenu" aria-labelledby="netk">{"".join(rows)}</div>'
                f'<p class="netfoot">{e(NETWORK_FOOT)}</p></div>')
        return button, menu

    def ld_breadcrumbs(self, items):
        """Schema.org BreadcrumbList from [(name, path_or_url), ...]."""
        return {
            "@context": "https://schema.org",
            "@type": "BreadcrumbList",
            "itemListElement": [
                {
                    "@type": "ListItem",
                    "position": i + 1,
                    "name": name,
                    "item": href if href.startswith("http") else self.base + href,
                }
                for i, (name, href) in enumerate(items)
            ],
        }

    def page(self, path, title, desc, body, active="", scripts="", og_image="/og.png", og_alt="", jsonld=None,
             robots="index, follow, max-image-preview:large"):
        url = self.base + path
        full = title if title.startswith("hyperdrive") else f"{title} - hyperdrive"
        desc = trim_desc(desc, 160)
        og_url = og_image if og_image.startswith("http") else self.base + og_image
        alt = og_alt or full
        ld_html = "".join(
            '<script type="application/ld+json">' + json.dumps(obj, separators=(",", ":")).replace("</", "<\\/") + "</script>\n"
            for obj in (jsonld or [])
        )
        gen = self.index.get("generated_at") or ""
        hd = self.index.get("hyperdrive") or {}
        ver = e(hd.get("version") or "")
        commit = hd.get("commit")
        ver_html = f'hyperdrive {ver}' + (f' (<a href="{GITHUB}/commit/{e(commit)}">{e(commit[:7])}</a>)' if commit else "")
        banner = ('<div class="sample" role="note"><strong>Sample data.</strong> Built from the compile survey; '
                  'nothing on this site is deployed or attested yet.</div>') if self.sample else ""
        if self.dev_signer:
            banner += ('<div class="sample" role="note"><strong>Dev build.</strong> The devnet account signer is enabled '
                       'for local testing. Never deploy this build.</div>')
        search = (f'<form class="gsearch" role="search" action="/contracts/" method="get" autocomplete="off">'
                  f'<label><span class="sr">Search the registry</span>{ICON["search"]}'
                  f'<input id="gq" name="q" type="search" placeholder="Address, alias or name" spellcheck="false" '
                  f'aria-autocomplete="list" aria-controls="gres" aria-expanded="false" role="combobox"><kbd aria-hidden="true">/</kbd></label>'
                  f'<div class="gres" id="gres" role="listbox" hidden></div></form>'
                  f'<button class="icon-btn gopen" type="button" aria-label="Search">{ICON["search"]}</button>')
        net_btn, net_menu = self.net_switch()
        doc = f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{e(full)}</title>
<meta name="description" content="{e(desc)}">
<meta name="robots" content="{e(robots)}">
<link rel="canonical" href="{e(url)}">
<link rel="alternate" type="text/plain" href="/llms.txt" title="LLM summary">
<meta name="theme-color" content="#ffffff" media="(prefers-color-scheme: light)">
<meta name="theme-color" content="#08081d" media="(prefers-color-scheme: dark)">
<meta property="og:type" content="website">
<meta property="og:site_name" content="hyperdrive">
<meta property="og:locale" content="en_US">
<meta property="og:title" content="{e(full)}">
<meta property="og:description" content="{e(desc)}">
<meta property="og:url" content="{e(url)}">
<meta property="og:image" content="{e(og_url)}">
<meta property="og:image:width" content="1200">
<meta property="og:image:height" content="630">
<meta property="og:image:alt" content="{e(alt)}">
<meta name="twitter:card" content="summary_large_image">
<meta name="twitter:title" content="{e(full)}">
<meta name="twitter:description" content="{e(desc)}">
<meta name="twitter:image" content="{e(og_url)}">
<meta name="twitter:image:alt" content="{e(alt)}">
<link rel="icon" href="/favicon.svg" type="image/svg+xml">
<link rel="icon" href="/favicon-32.png" sizes="32x32" type="image/png">
<link rel="apple-touch-icon" href="/apple-touch-icon.png">
<link rel="stylesheet" href="/style.css?v={self.v}">
<script>(function(){{try{{var t=localStorage.getItem("theme")}}catch(e){{}}document.documentElement.dataset.theme=t||(matchMedia("(prefers-color-scheme: dark)").matches?"dark":"light")}})()</script>
<script src="/site.js?v={self.v}" defer></script>
<script defer data-domain="hyperdrive.mempoolsurfer.com" data-api="/pls/api/event" src="/pls/script.js"></script>
{ld_html}{scripts}</head>
<body>
<a class="skip" href="#main">Skip to content</a>
{banner}
<header class="top"><div class="wrap">
<a class="brand" href="/" aria-label="hyperdrive">{MARK}<span>hyperdrive</span></a>
{search}
<nav class="main" aria-label="Main">{self.nav(active)}</nav>
{net_btn}
</div></header>
{net_menu}
<main id="main">
{body}
</main>
<footer class="site"><div class="wrap">
<div>hyperdrive. Open source (MIT or Apache-2.0). No cookies.<br>Data generated {e(gen)} by {ver_html}.
<p class="tm">hyperdrive is not affiliated with or endorsed by the listed protocols. Names and logos are trademarks of their owners and identify the original Ethereum contracts. <a href="/how-it-works/#trademarks">Logo sources</a>.</p></div>
<nav aria-label="Footer"><a href="/start/">New here</a><a href="/glossary/">Glossary</a><a href="/apps/">Apps</a>{f'<a href="{GOV_PATH}">Governance</a>' if self.gov_ready() else ""}{'<a href="/protocols/">Protocols</a><a href="/teams/">For teams</a>' if self.protocol_list() else ""}<a href="/contracts/">Contracts</a><a href="/how-it-works/">Trust model</a><a href="/developers/">Developers</a><a href="{GITHUB}">GitHub</a><a href="{DOCS}/guide.md">Guide</a></nav>
</div></footer>
</body>
</html>
"""
        target = self.out / (path.lstrip("/") + "index.html" if path.endswith("/") else path.lstrip("/"))
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(doc)
        if path.endswith("/"):
            self.pages.append(path)

    # ------------------------------------------------------------ shared pieces

    def flow(self):
        steps = [
            ("Ethereum address", "The contract deployed on Ethereum."),
            ("Sourcify source", "The source and compiler settings Sourcify matched to that bytecode."),
            ("hyperdrive build", "Deterministic: the same source, settings, hyperdrive version and hyperdrive.toml give the same class hashes."),
            ("Class hash check", "The rebuilt class hashes must equal the deployed ones. HdAttestations on Starknet records each match."),
        ]
        lis = "".join(f"<li><h3>{t}</h3><p>{d}</p></li>" for t, d in steps)
        return f'<ol class="flow">{lis}</ol>'

    def ordered(self, rows):
        """Deployed, verified, builds, failing; within each, contracts with a measured gas headline first."""
        rank = {k: i for i, k in enumerate(STATUSES)}
        return sorted(rows, key=lambda s: (rank.get(s.get("status"), len(rank)), s.get("gas_headline") is None))

    def gap(self, s):
        """One line on why a failing contract is not on Starknet: the catalog notes, else the tool's message."""
        d = self.contracts.get(s["slug"]) or {}
        text = d.get("notes") or d.get("failure") or s.get("failure") or ""
        line = re.split(r"(?<=[.;])\s", text.strip(), maxsplit=1)[0].rstrip(".;")
        return line if len(line) <= 140 else line[:137].rstrip() + "..."

    def catalog_table(self, rows, filters=True):
        trs = []
        for s in self.ordered(rows):
            g = s.get("gas_headline")
            gas = (f'<b>{num(g.get("l2_gas"))}</b> <span class="faint">L2</span><small>{e(g.get("call") or "")}: {num(g.get("evm_gas"))} EVM</small>'
                   if g else '<span class="nm">not yet measured</span>')
            sn = ((self.contracts.get(s.get("slug")) or {}).get("starknet") or s.get("starknet") or {})
            search = " ".join([s.get("name", ""), s.get("protocol", ""), s.get("kind", ""), s.get("slug", ""),
                               (s.get("ethereum") or {}).get("address") or "", sn.get("address") or "", sn.get("alias") or ""]).lower()
            integ = bool(s.get("integration"))
            trs.append(
                f'<tr data-search="{e(search)}" data-kind="{e(s.get("kind", ""))}" data-status="{"integration" if integ else e(s.get("status", ""))}">'
                f'<td class="cname"><div class="cn">{self.logo(s["slug"], s.get("protocol") or s.get("name"))}<div>'
                f'<a href="/contracts/{e(s["slug"])}/">{e(METAMORPHO.get(s["slug"]) or s["name"])}</a><span class="proto">{e(s.get("protocol", ""))}'
                + (f', built from {e(s["name"])}' if s["slug"] in METAMORPHO else "") + '</span>'
                + (f'<span class="why">{inline(cap(self.gap(s)))}</span>' if s.get("status") == "failing" and self.gap(s) else "")
                + '</div></div></td>'
                f'<td data-label="Kind" class="inl lo-md"><span class="kind">{e(s.get("kind", ""))}</span></td>'
                f'<td data-label="Status" class="inl">{integration_badge() if integ else badge(s.get("status", ""))}</td>'
                f'<td data-label="Ethereum">{addr((s.get("ethereum") or {}).get("address"), "Ethereum address")}</td>'
                f'<td data-label="Starknet">{addr((s.get("starknet") or {}).get("address"), "Starknet address")}</td>'
                f'<td data-label="Headline gas" class="num gas lo-md">{gas}</td></tr>')
        empty = '<div class="empty" id="empty" hidden>No contracts match. Clear the search or pick another kind.</div>' if filters else ""
        return (f'<div class="table rtable"><table class="catalog"{" id=catalog" if filters else ""}>'
                '<thead><tr><th scope="col">Contract</th><th scope="col" class="lo-md">Kind</th><th scope="col">Status</th>'
                '<th scope="col">Ethereum</th><th scope="col">Starknet</th><th scope="col" class="num lo-md">Headline gas</th></tr></thead>'
                f'<tbody>{"".join(trs)}</tbody></table>{empty}</div>')

    # ------------------------------------------------------------ pages

    def attested(self, slug):
        """Has the deployment of a slug an on-chain attestation (site data, else registry state)?"""
        if (self.contracts.get(slug) or {}).get("attestations"):
            return True
        return bool((self.state.get(slug) or {}).get("attestations"))

    def attesters(self, slug):
        """The accounts that attested a slug's deployment (site data, else registry state), normalised."""
        a = (self.contracts.get(slug) or {}).get("attestations") or (self.state.get(slug) or {}).get("attestations") or []
        return {norm_felt(x.get("attester")) for x in a if x.get("attester")}

    def live_rows(self):
        """The home page's live protocols (LIVE): [(protocol, contract, catalog slug, app path, app label, attested)],
        only for parts deployed on the site's network."""
        rows = []
        for protocol, contract, slugs, label in LIVE:
            deployed = [s for s in slugs if s in self.contracts and self.deployment(s)
                        and not (self.contracts.get(s) or {}).get("integration")]
            if not deployed:
                continue
            app = next((p for s in deployed for p, _, _ in self.app_kinds(s)), None)
            rows.append((protocol, contract, deployed[0], app, label, all(self.attested(s) for s in deployed)))
        # Governance is hyperdrive's own (registry/governance), not a catalog
        # contract: a row once the Governor is in registry state.
        gov = self.deployment(GOVERNANCE["governor"])
        if gov and gov["evm"] and self.app_network():
            rows.append(("Governance", "OpenZeppelin Governor, TimelockController, vSTRK", None, GOV_PATH, "Vote and propose",
                         self.attested(GOVERNANCE["governor"])))
        return rows

    def onboarding(self):
        """Three steps from a first visit to a first transaction (home and /apps/)."""
        if not self.app_network():
            return ""
        swap = "/apps/uniswap/" if self.deployment(UNISWAP["poolManager"]) else "/apps/"
        ext = '<svg viewBox="0 0 16 16" fill="none" stroke="currentColor" stroke-width="1.5" aria-hidden="true"><path d="M9 3h4v4M13 3 7.5 8.5M11.5 9.5V12a1 1 0 0 1-1 1H4a1 1 0 0 1-1-1V5.5a1 1 0 0 1 1-1h2.5"/></svg>'
        tusd = "Claim test tUSD from the faucet card, then swap it on Uniswap v4." if self.faucets() else "Swap STRK on Uniswap v4."
        steps = [
            ("Connect in 10 seconds (no extension needed)", "Use Cartridge Controller with a browser passkey (FaceID / TouchID), or connect Ready or Braavos.",
             f'<a class="btn primary" href="{swap}?connect">Connect with passkey</a>'),
            ("Get Sepolia STRK", "Test STRK pays the fees. The Starknet Sepolia faucet sends it to your Starknet address.",
             f'<a class="btn" href="{STRK_FAUCET}" rel="noopener">Starknet faucet{ext}</a>'),
            ("Claim tUSD, then swap" if self.faucets() else "Swap", tusd, f'<a class="btn" href="{swap}">Open Uniswap v4</a>'),
        ]
        lis = "".join(f"<li><h3>{t}</h3><p>{d}</p>{b}</li>" for t, d, b in steps)
        return (f'<ol class="onboard" aria-label="First steps on {e(self.app_network()["name"])}">{lis}</ol>'
                '<p class="onboard-more">First time with a wallet or a testnet? <a href="/start/">Read the guide for new users</a>: '
                'what this site is, whether it is safe, what STRK and tUSD are. Terms: <a href="/glossary/">glossary</a>.</p>')

    def registry_tabs(self, current):
        """Sub-navigation shared by /contracts/ and /protocols/ under the Registry nav item."""
        has_protos = bool(self.protocol_list())
        has_integ = any(c.get("integration") for c in self.index["contracts"])
        if not (has_protos or has_integ):
            return ""
        n_all = len(self.index["contracts"])
        n_proto = len(self.protocol_list())
        n_integ = sum(1 for c in self.index["contracts"] if c.get("integration"))
        tabs = [("/contracts/", "All contracts", n_all, current == "contracts")]
        if has_protos:
            tabs.append(("/protocols/", "By protocol", n_proto, current == "protocols"))
        if has_integ:
            tabs.append(("/contracts/#integration", "Ready for integration", n_integ, False))
        links = "".join(
            f'<a href="{h}"{" aria-current=page" if act else ""}>{e(lbl)} <span class="c">{n}</span></a>'
            for h, lbl, n, act in tabs)
        return f'<nav class="xtabs" aria-label="Registry views">{links}</nav>'

    def home_apps_cards(self):
        """Compact 5-card grid of the live protocol apps for the home page."""
        if not self.app_network():
            return ""
        # Show the 5 protocol apps (governance has its own band right below).
        have = {}
        if self.deployment(UNISWAP["poolManager"]):
            have["dex"] = UNISWAP["poolManager"]
        if self.deployment(MORPHO):
            have["lending"] = MORPHO
        if self.ens_ready():
            have["names"] = ENS["controller"]
        if self.seaport_path():
            have["nft"] = SEAPORT
        if self.eas_ready():
            have["attest"] = EAS["eas"]
        cards = []
        for key, path, title, sub, verb, logo, _ in self.APP_CARDS:
            if key not in have:
                continue
            slug = have[key]
            extra = f'<a class="ac-x" href="/contracts/{e(slug)}/">Verified contract</a>' if slug in self.contracts else ""
            cards.append(
                f'<div class="appcard"><div class="ac-h">{self.logo(logo, title)}<div><a class="ac-l" href="{path}"><b>{e(title)}</b></a><small>{e(sub)}</small></div></div>'
                f'<p>{e(verb)}</p><div class="ac-n">{extra}<span class="go">Open app</span></div></div>')
        return f'<div class="appcards">{"".join(cards)}</div>' if cards else ""

    def logo_by_id(self, lid, label):
        """Render a logo tile directly by registry/logos.toml logo id (for survey protocols not in site data)."""
        lg = self.logos.get(lid)
        if lg:
            src = f'/logos/{lg["id"]}-96.webp?v={lg["v"]}'
            return (f'<span class="logo"><span class="lm" aria-hidden="true">{e(monogram(label))}</span>'
                    f'<img src="{src}" alt="" width="96" height="96" decoding="async" onload="this.parentNode.classList.add(\'ld\')"></span>')
        return f'<span class="logo mg" aria-hidden="true">{e(monogram(label))}</span>'

    def home_compat_wall(self):
        """Blue-chip Ethereum protocol compatibility wall (44 of 50 surveyed mainnet contracts build unmodified)."""
        # (name, logo_id, contract_note, status_key, status_label, href)
        items = [
            ("Uniswap v4", "uniswap", "PoolManager, Router, Permit2", "live", "Live on Sepolia", "/apps/uniswap/"),
            ("Morpho", "morpho", "Morpho Blue, MetaMorpho, V2", "live", "Live on Sepolia", "/apps/morpho/"),
            ("ENS", "ens", "Registrar, NameWrapper, Resolver", "live", "Live on Sepolia", "/apps/ens/"),
            ("Seaport 1.6", "opensea", "NFT marketplace", "live", "Live on Sepolia", "/apps/seaport/"),
            ("Aave v3", "aave", "Pool (3 classes)", "builds", "Builds unmodified", f"{GITHUB}/blob/main/scripts/survey/results/README.md"),
            ("Compound III", "compound", "Comet USDC, Governor", "builds", "Builds unmodified", f"{GITHUB}/blob/main/scripts/survey/results/README.md"),
            ("Balancer v3", "balancer", "Vault (5 classes)", "builds", "Builds unmodified", f"{GITHUB}/blob/main/scripts/survey/results/README.md"),
            ("1inch v6", "1inch", "AggregationRouter (5 classes)", "builds", "Builds unmodified", f"{GITHUB}/blob/main/scripts/survey/results/README.md"),
            ("Pendle v4", "pendle", "Router (1 class)", "builds", "Builds unmodified", f"{GITHUB}/blob/main/scripts/survey/results/README.md"),
            ("EigenLayer", "eigen", "Strategy & DelegationManager", "builds", "Builds unmodified", f"{GITHUB}/blob/main/scripts/survey/results/README.md"),
            ("Ether.fi", "etherfi", "LiquidityPool, weETH", "builds", "Builds unmodified", f"{GITHUB}/blob/main/scripts/survey/results/README.md"),
            ("LayerZero v2", "layerzero", "EndpointV2", "integration", "Ready for integration", "/contracts/layerzero-endpoint-v2/"),
            ("Chainlink", "chainlink", "CCIP Router, Aggregator", "integration", "Ready for integration", "/contracts/chainlink-ccip-router/"),
            ("Stargate", "stargate", "StargatePoolUSDC", "integration", "Ready for integration", "/contracts/stargate-pool-usdc/"),
            ("Frax", "frax", "sfrxETH (2 classes)", "builds", "Builds unmodified", f"{GITHUB}/blob/main/scripts/survey/results/README.md"),
            ("Sky", "sky", "USDS, sUSDS, SKY", "builds", "Builds unmodified", f"{GITHUB}/blob/main/scripts/survey/results/README.md"),
            ("Ethena", "usde", "USDe, sUSDe, ENA", "builds", "Builds unmodified", f"{GITHUB}/blob/main/scripts/survey/results/README.md"),
            ("PayPal", "pyusd", "PYUSD (2 classes)", "builds", "Builds unmodified", f"{GITHUB}/blob/main/scripts/survey/results/README.md"),
        ]
        tiles = []
        for name, lid, note, sk, sl, href in items:
            tiles.append(
                f'<a class="cwall-item" href="{e(href)}">'
                f'{self.logo_by_id(lid, name)}'
                f'<div class="cw-t"><b>{e(name)}</b><small>{e(note)}</small></div>'
                f'<span class="cw-s {sk}">{e(sl)}</span></a>')
        return f"""
<section class="block"><div class="wrap">
<div class="section-head"><div><p class="kicker">Compatibility</p><h2>44 of 50 top Ethereum contracts build unmodified</h2>
<p>Compiled directly from Sourcify-verified mainnet sources and fit inside Starknet's 81,920-felt class limit. Contracts larger than one class split automatically by selector.</p></div>
<a class="btn" href="{GITHUB}/blob/main/scripts/survey/results/README.md">Full 50-contract survey</a></div>
<div class="cwall">{"".join(tiles)}</div>
</div></section>"""

    def home_gas_bars(self, bench):
        """Visual horizontal gas comparison bars (Raw hyperdrive vs Native OpenZeppelin Cairo)."""
        # Pick the 3 clearest headline rows: ERC20 transfer, ERC721 transferFrom, ERC721 safeTransferFrom.
        picks = [bench[0], bench[3], bench[4]]
        max_v = max(max(float(r.rstrip("M")), float(n.rstrip("M"))) for _, _, r, n, _ in picks)
        rows = []
        for label, _, raw_s, nat_s, win in picks:
            raw_v = float(raw_s.rstrip("M"))
            nat_v = float(nat_s.rstrip("M"))
            rw = raw_v / max_v * 100.0
            nw = nat_v / max_v * 100.0
            if raw_v < nat_v:
                pct = round((1.0 - raw_v / nat_v) * 100)
                delta = f'<span class="gb-tag win">{pct}% less than native</span>'
            else:
                delta = f'<span class="gb-tag">{raw_v / nat_v:.1f}x native</span>'
            rows.append(
                f'<div class="gbar-row">'
                f'<div class="gbar-h"><span>{label}</span>{delta}</div>'
                f'<div class="gbar-track"><span class="gbar-lbl">hyperdrive (raw)</span><div class="gbar-bar"><i class="hd{" win" if win else ""}" style="width:{rw:.1f}%"></i></div><b>{raw_s}</b></div>'
                f'<div class="gbar-track"><span class="gbar-lbl">Native OZ Cairo</span><div class="gbar-bar"><i class="nat" style="width:{nw:.1f}%"></i></div><b>{nat_s}</b></div>'
                f'</div>')
        return f'<div class="gbars" aria-label="L2 gas comparison bars">{"".join(rows)}</div>'

    def dev_terminal(self):
        """Interactive 3-tab real CLI output preview (check, test --compare, deploy) + stack callout."""
        tabs = [
            ("check", "hyperdrive check",
             "$ hyperdrive check src/Counter.sol\n"
             "  exact:     412 operations (proved equivalent, no assumption)\n"
             "  mapped:      6 findings   (msg.sender, storage, events)\n"
             "  divergent:   1 finding    (HD0151: block.timestamp at src/Counter.sol:28:16)\n"
             "  blocked:     0 findings\n\n"
             "  Acknowledge HD0151 in hyperdrive.toml with a reason, or run `hyperdrive explain HD0151`."),
            ("test", "hyperdrive test --compare",
             "$ hyperdrive test --compare\n"
             "Ran 4 tests for test/Counter.t.sol:CounterTest on Cairo\n"
             "[PASS] testFuzz_SetNumber(uint256) (runs: 32, mean L2 gas: 3.11M)  forge: PASS\n"
             "[PASS] test_EmitsNumberSet() (steps: 12,717, L2 gas: 3.45M)        forge: PASS\n"
             "[PASS] test_Increment() (steps: 10,207, L2 gas: 2.41M)             forge: PASS, EVM gas 11405\n"
             "[PASS] test_RevertWhen_CallerIsNotOwner() (L2 gas: 8.31M)          forge: PASS\n"
             "Suite result: ok. 4 passed; 0 failed; forge agrees on 4 of 4 tests."),
            ("deploy", "hyperdrive deploy",
             "$ hyperdrive deploy src/Counter.sol --network sepolia --account me --args 5\n"
             "  declared  Counter  0x04a8...91f2  (20,671 CASM felts, 16.1 STRK)\n"
             "  deployed  Counter  0x0550...1fe51\n"
             "  alias     0x7FA9385bE102ac3EAc297483Dd6233D62b3e1496 (registered in HdRegistry)\n"
             "  abi       typed Starknet entry points: increment(), number(), setNumber(u256)\n"
             "  wrote     out/Counter/ASSUMPTIONS.md and out/Counter/deployments.json"),
        ]
        btns = "".join(
            f'<button type="button" role="tab" id="dt-{k}" aria-controls="dp-{k}" aria-selected="{"true" if i == 0 else "false"}" data-dtab="{k}">{e(lbl)}</button>'
            for i, (k, lbl, _) in enumerate(tabs))
        panels = "".join(
            f'<div role="tabpanel" id="dp-{k}" aria-labelledby="dt-{k}"{" hidden" if i > 0 else ""}><pre tabindex="0"><code>{e(out)}</code></pre></div>'
            for i, (k, _, out) in enumerate(tabs))
        stack = (
            '<div class="dstack">'
            '<div><h3>Unmodified Solidity</h3><p>Compile through solc\'s Yul into normal Starknet classes with typed Cairo ABIs.</p></div>'
            '<div><h3>Existing Foundry tests</h3><p>Run your <code>*.t.sol</code> suite on Cairo and compare every test against <code>forge test</code>.</p></div>'
            '<div><h3>Existing ethers.js frontends</h3><p>Keep your web app with the built-in <a href="/developers/#provider">EIP-1193 provider</a> backed by Starknet wallets.</p></div>'
            '</div>')
        return f'{stack}<div class="dterm" data-dterm><div class="dt-bar" role="tablist" aria-label="CLI output examples">{btns}</div>{panels}</div>'

    def home(self):
        cs = self.index["contracts"]
        fits = sum(1 for c in cs if c.get("fits"))
        # Live means running on the network (site data, else registry state), attested or not.
        live = [c["slug"] for c in cs if self.deployment(c["slug"])]
        attested = sum(1 for s in live if self.attested(s))
        net = self.network(self.index.get("network"))["name"]
        has_apps = bool(self.app_network()) and any(self.app_kinds(s) for s in self.contracts)
        bench = [("ERC20 <code>transfer</code>", "1.01M", "0.76M", "0.58M", False), ("ERC20 <code>approve</code>", "0.84M", "0.60M", "0.33M", False),
                 ("ERC20 <code>balanceOf</code>", "0.59M", "0.35M", "0.19M", False), ("ERC721 <code>transferFrom</code>", "2.13M", "1.67M", "1.98M", True),
                 ("ERC721 <code>safeTransferFrom</code>", "2.28M", "1.82M", "1.84M", True)]
        bench_rows = "".join(
            f'<tr{" class=win" if w else ""}><td class="pri">{c}</td><td class="num" data-label="Typed">{t}</td><td class="num" data-label="Raw">{r}</td><td class="num" data-label="Native">{n}</td></tr>' for c, t, r, n, w in bench)
        _, _, erc20_raw, erc20_native, _ = bench[0]
        ratio = float(erc20_raw.rstrip("M")) / float(erc20_native.rstrip("M"))
        thm = theorem_count()
        proved = f"{thm:,} Lean 4 theorems cover" if thm else "Lean 4 theorems cover"
        # A counter shows only once it is above zero.
        stats = [
            ("44 / 50", 44, "top Ethereum contracts build unmodified"),
            (f"{attested:,}", attested, f"contracts live and attested on {net}") if attested else (f"{len(live):,}", len(live), f"contracts live on {net}"),
            (f"{thm:,}", thm or 0, "Lean 4 theorems (zero sorry)"),
            (f"{ratio:.1f}x", 1, "native Cairo gas (ERC20 raw; ERC721 cheaper)"),
        ]
        stats_html = "".join(f"<div><b>{t}</b><span>{e(label)}</span></div>" for t, n, label in stats if n > 0)
        actions = (('<a class="btn primary" href="/port/">Port any contract</a>' if has_apps else "")
                   + ('<a class="btn" href="/apps/">Try live apps</a>' if has_apps else "")
                   + f'<a class="btn{"" if has_apps else " primary"}" href="/developers/">Install CLI</a>'
                   + f'<a class="btn" href="{GITHUB}">{ICON["github"]}GitHub</a>')
        app_cards = self.home_apps_cards()
        live_sec = ""
        if app_cards:
            swap = "/apps/uniswap/" if self.deployment(UNISWAP["poolManager"]) else "/apps/"
            passkey = (f'<div class="pkbar"><div><strong>No Starknet wallet extension?</strong> '
                       f'<span>Try Uniswap v4 on {e(net)} in 10 seconds with a browser passkey (Cartridge Controller). '
                       f'Free test STRK from the <a href="{STRK_FAUCET}" rel="noopener">faucet</a>, free test tUSD in any app. '
                       f'<a href="/start/">New user guide</a>.</span></div>'
                       f'<a class="btn primary" href="{swap}?connect">Try with passkey</a></div>')
            live_sec = f"""
<section class="block"><div class="wrap">
<div class="section-head"><div><p class="kicker">Live on {e(net)}</p><h2>Ethereum protocols, native on Starknet</h2>
<p>Unmodified Ethereum contracts compiled from Sourcify sources and running with native STRK and Starknet wallets.</p></div>
<a class="btn" href="/contracts/">Browse {len(cs)} contracts</a></div>
{app_cards}
{passkey}
</div></section>"""
        testnet = self.index.get("network") != "SN_MAIN"
        eyebrow = (f"{net} testnet · MIT or Apache-2.0" if testnet
                   else "Solidity to Starknet compiler · MIT or Apache-2.0")
        timelock = (f'<a href="{GOV_PATH}">STRK holders\' timelock</a>' if self.gov_ready()
                    else "STRK holders' timelock")
        quick = "\n".join([
            "hyperdrive init my-token && cd my-token",
            "hyperdrive check src/Counter.sol",
            "hyperdrive test",
        ])
        body = f"""
<section class="hero"><div class="wrap">
<div class="eyebrow"><span class="dot"></span>{e(eyebrow)}</div>
<h1>Ethereum's ecosystem, native on Starknet.</h1>
<p class="lead">hyperdrive compiles unmodified Ethereum Solidity to Starknet contract classes, proved in Lean 4 and diff-tested against revm. Live deployments run on native STRK and belong to the {timelock}.</p>
<div class="actions">{actions}</div>
<div class="stats" aria-label="Measured status">{stats_html}</div>
</div></section>
{live_sec}
{self.gov_band()}
{self.home_compat_wall()}
<section class="block"><div class="wrap">
<p class="kicker">Benchmarks</p><h2>L2 gas per call</h2>
<p class="muted"><code>hyperdrive bench</code>, Starknet v0.14.5 pricing, excluding account validation. Native: OpenZeppelin Contracts for Cairo 4.0.1.</p>
{self.home_gas_bars(bench)}
<div class="table rtable bench"><table><thead><tr><th scope="col">Call</th><th scope="col" class="num">Typed</th><th scope="col" class="num">Raw</th><th scope="col" class="num">Native</th></tr></thead>
<tbody>{bench_rows}</tbody></table></div>
<p class="faint" style="font-size:13px;margin-top:12px">Through the raw <code>__evm_call</code> entry point, ERC721 transfers cost less than native Cairo and an ERC20 transfer is {ratio:.1f}x native. Typed entry points (what starknet.js calls) add ABI re-encoding. <a href="{DOCS}/costs.md">Where the gas goes</a>.</p>
</div></section>

<section class="block"><div class="wrap">
<div class="section-head"><div><p class="kicker">Trust model</p><h2>Verification</h2>
<p>Builds are deterministic. Anyone can rebuild a contract from its Sourcify source, compare the class hashes with Starknet, and attest the result on-chain:</p></div>
<a class="btn" href="/how-it-works/">Trust model</a></div>
{cmd("hyperdrive verify <eth-addr> --starknet <sn-addr> --network sepolia")}
<ul class="checks">
<li><strong>Diagnostics.</strong> <code>hyperdrive check</code> reports every EVM difference at its Solidity line.</li>
<li><strong>Differential testing.</strong> <code>hyperdrive test</code> and <code>hyperdrive diff</code> compare each call with revm: return data, reverts, events, storage and balances.</li>
<li><strong>Proofs.</strong> {proved} the lowering, the Cairo printer, class splitting, library linking, the runtime and the precompiles (<a href="{DOCS}/proofs.md">docs/proofs.md</a>).</li>
</ul>
</div></section>

<section class="block"><div class="wrap">
<div id="quickstart"><p class="kicker">CLI</p><h2>Deploy your Solidity project today</h2>
<p class="muted">Keep your Solidity, your Foundry tests and your ethers.js frontend. The installer puts <code>hyperdrive</code> in <code>~/.hyperdrive/bin</code> and runs <code>hyperdrive doctor</code>, which fetches solc and the Cairo corelib once.</p>
{self.dev_terminal()}
{cmd(INSTALL)}
<p class="muted">Start a project (or run <code>hyperdrive init</code> in an existing Foundry repo):</p>
<div class="cmd multi"><pre tabindex="0"><code>{e(quick)}</code></pre>{copy_btn(quick, "commands")}</div>
<div class="actions"><a class="btn primary" href="/developers/">Developer workflow</a><a class="btn" href="{DOCS}/guide.md">Read the guide</a></div>
</div>
</div></section>
"""
        home_desc = ("Compile unmodified Ethereum Solidity to Starknet Cairo classes. "
                     "Proved in Lean 4, diff-tested against revm, with live apps on native STRK.")
        hd_ver = (self.index.get("hyperdrive") or {}).get("version") or ""
        home_ld = [
            {
                "@context": "https://schema.org",
                "@type": "WebSite",
                "name": "hyperdrive",
                "url": self.base + "/",
                "description": home_desc,
                "potentialAction": {
                    "@type": "SearchAction",
                    "target": {
                        "@type": "EntryPoint",
                        "urlTemplate": self.base + "/contracts/?q={search_term_string}",
                    },
                    "query-input": "required name=search_term_string",
                },
            },
            {
                "@context": "https://schema.org",
                "@type": "SoftwareApplication",
                "name": "hyperdrive",
                "applicationCategory": "DeveloperApplication",
                "operatingSystem": "macOS, Linux",
                "url": self.base + "/",
                "downloadUrl": self.base + "/install.sh",
                **({"softwareVersion": hd_ver} if hd_ver else {}),
                "license": "MIT OR Apache-2.0",
                "isAccessibleForFree": True,
                "description": home_desc,
                "codeRepository": GITHUB,
            },
        ]
        self.page("/", "hyperdrive: Solidity to Starknet Compiler & Live Apps",
                  home_desc, body, "/",
                  f'<script type="module" src="/x/apps.js?v={self.v}"></script>\n' if self.gov_ready() else "",
                  og_image="/og.png",
                  og_alt="hyperdrive: Ethereum's ecosystem, native on Starknet. Unmodified Solidity, verified against revm, proved in Lean 4.",
                  jsonld=home_ld)

    def gov_band(self):
        """The home page's governance band: STRK-holder ownership, live numbers (apps.js), Vote and Delegate."""
        if not self.gov_ready():
            return ""
        net = self.app_network()
        stats = "".join(f'<div data-k="{k}" hidden><b></b><span>{e(t)}</span></div>' for k, t in GOV_NUMBERS if k != "treasury")
        cfg = {"network": {k: net.get(k) for k in ["key", "name", "chain_id", "rpc", "explorer", "registry", "value_token", "dev"]}, **self.gov_cfg()}
        cfg_json = json.dumps(cfg, separators=(",", ":")).replace("</", "<\\/")
        return f"""<section class="block govband" aria-labelledby="govband-h"><div class="wrap"><div class="gband">
<div class="gb-text"><p class="kicker">Governance</p><h2 id="govband-h">Owned by STRK holders</h2>
<p>No new token, no single operator. Deployments with an owner belong to the vSTRK timelock from day one and their fees flow to the treasury. STRK holders govern each protocol together and can delegate any piece needed to make it succeed (frontends, liquidity, risk, ops or fees) through proposals.</p>
<div class="actions"><a class="btn primary" href="{GOV_PATH}#/proposals">Vote</a><a class="btn" href="{GOV_PATH}#/delegate">Delegate STRK</a><a class="btn" href="/teams/">Contribute or propose</a></div></div>
<div class="stats gstats" id="gov-numbers" aria-live="polite">{stats}</div>
</div></div>
<script type="application/json" id="hd-gov-band">{cfg_json}</script>
</section>"""

    def integration_section(self, net):
        """Ready for integration table (on /contracts/#integration): contracts with an `integration` text."""
        rows = [c for c in self.index["contracts"] if c.get("integration")]
        if not rows:
            return ""
        trs = []
        for c in rows:
            d = self.contracts.get(c["slug"]) or {}
            dep = self.deployment(c["slug"])
            where = ("Deployed" if dep else "Builds, not deployed")
            # One "Needs" line; the owner-call recipe is on the contract page.
            trs.append(f'<tr><td class="cname"><div class="cn">{self.logo(c["slug"], c.get("protocol"))}<div>'
                       f'<a href="/contracts/{e(c["slug"])}/">{e(c["name"])}</a><span class="proto">{e(c.get("protocol") or "")}</span></div></div></td>'
                       f'<td data-label="Needs" class="integ-needs wide">{inline(cap(needs_line(d.get("integration") or c.get("integration") or "")))}</td>'
                       f'<td data-label="Status" class="faint sm tag">{where}</td></tr>')
        return f"""
<section class="block" id="integration">
<div class="section-head"><div><p class="kicker">Bridges and oracles</p><h2>Ready for integration</h2>
<p>The on-chain contracts are rebuilt from Ethereum and work once their off-chain network is connected. Each row says what is missing; the contract page has the setup calls.</p></div>
<a class="btn" href="{e(integration_issue("bridge or oracle network"))}">{e(INTEGRATION_CTA)}</a></div>
<div class="table rtable"><table><thead><tr><th scope="col">Contract</th><th scope="col">Needs</th><th scope="col">Status</th></tr></thead>
<tbody>{"".join(trs)}</tbody></table></div>
</section>"""

    def catalog(self):
        cs = self.index["contracts"]
        net = self.network(self.index.get("network"))["name"]
        kinds = sorted({c.get("kind", "") for c in cs})
        chips = '<button class="chip" type="button" data-kind="" aria-pressed="true">All</button>' + "".join(
            f'<button class="chip" type="button" data-kind="{e(k)}" aria-pressed="false">{e(k)}</button>' for k in kinds)
        opts = '<option value="">Any status</option>' + "".join(
            f'<option value="{s}">{"failing (known gaps)" if s == "failing" else s}</option>' for s in STATUSES)
        if any(c.get("integration") for c in cs):
            opts += '<option value="integration">ready for integration</option>'
        legend = " ".join(f'<span style="display:inline-block;margin-right:14px">{badge(s)} <span class="faint">{STATUS_TEXT[s]}</span></span>' for s in STATUSES)
        if any(c.get("integration") for c in cs):
            legend += f' <span style="display:inline-block;margin-right:14px">{integration_badge()} <span class="faint">{INTEGRATION_TEXT}</span></span>'
        body = f"""
<div class="wrap">
<section class="block" style="padding-top:56px">
<p class="kicker">Registry</p>
<h1>Contracts</h1>
<p class="lead">{len(cs)} Ethereum contracts compiled by hyperdrive, sorted by status. Each page lists the check findings, the differential runs against revm, L2 gas and the command that reproduces the build.</p>
{self.registry_tabs("contracts")}
<div class="filters" role="search" style="margin-top:24px">
<label class="search"><span class="sr">Search contracts</span>{ICON["search"]}<input id="q" type="search" placeholder="Search name, protocol or address" autocomplete="off"></label>
<div class="chips" role="group" aria-label="Kind">{chips}</div>
<label><span class="sr">Status</span><select id="status">{opts}</select></label>
<span class="count" id="count" aria-live="polite">{len(cs)} contracts</span>
</div>
{self.catalog_table(cs)}
<p class="faint" style="font-size:13px;margin-top:16px;line-height:2">{legend}</p>
</section>
{self.integration_section(net)}
</div>"""
        cat_desc = (f"Browse {len(cs)} Ethereum Solidity contracts compiled to Starknet by hyperdrive, "
                    "with check diagnostics, revm diff tests, L2 gas, and reproducible builds.")
        cat_og = self.og.add(
            "contracts", "Registry", f"{len(cs)} Ethereum contracts on Starknet",
            "Check diagnostics, revm differential tests, L2 gas, and deterministic Sourcify rebuilds.",
            badge_text=f"{sum(1 for c in cs if c.get('status') == 'deployed')} live",
            footer="Unmodified Solidity. Verified against revm. Proved in Lean 4.",
        )
        self.page("/contracts/", "Ethereum Contracts Compiled to Starknet", cat_desc, body, "/contracts/",
                  og_image=cat_og, og_alt=f"hyperdrive registry: {len(cs)} Ethereum contracts compiled to Starknet",
                  jsonld=[self.ld_breadcrumbs([("Home", "/"), ("Registry", "/contracts/")])])

    def contract(self, s, d):
        slug = s["slug"]
        if d is None:
            d = {"name": s["name"], "protocol": s.get("protocol"), "status": s.get("status"), "kind": s.get("kind")}
        eth = d.get("ethereum") or {}
        sn = d.get("starknet") or {}
        net_id = sn.get("network") or self.index.get("network")
        net_name, voyager, starkscan = NETWORKS.get(net_id, (net_id or "Starknet", None, None))
        net_name = self.network(net_id)["name"]
        eth_name, etherscan = ETH.get(eth.get("chain_id"), (f"Chain {eth.get('chain_id')}" if eth.get("chain_id") else "Ethereum", None))
        status = d.get("status") or s.get("status")

        # header
        # The catalog's plain-language notes come first; the tool's own
        # message follows, smaller, for whoever wants the detail.
        fail = ""
        notes = d.get("notes")
        if status == "failing":
            raw = d.get("failure") or "The failure reason is not recorded."
            if notes:
                fail = (f'<div class="callout fail"><strong>Not on Starknet yet.</strong> {inline(cap(notes))}'
                        f'<p class="faint" style="font-size:13px;margin-top:8px">Details: {inline(raw)}</p></div>')
            else:
                fail = f'<div class="callout fail"><strong>Not on Starknet yet.</strong> {inline(raw)}</div>'
        elif d.get("undeployable"):
            fail = (f'<div class="callout fail"><strong>Builds, but not deployed on its own.</strong> {inline(cap(d["undeployable"]))}.'
                    + (f' {inline(cap(notes))}' if notes else "") + '</div>')
        elif d.get("not_launched"):
            fail = (f'<div class="callout note"><strong>Builds and passes its tests; not deployed.</strong> {inline(cap(d["not_launched"]))}.</div>')
        elif notes:
            fail = f'<div class="callout info"><strong>Deployment notes.</strong> {inline(cap(notes))}</div>'
        if d.get("integration"):
            issue = integration_issue(d.get("protocol") or d.get("name") or slug)
            fail += (f'<div class="callout note integration"><strong>Ready for integration.</strong> '
                     f'The on-chain contract works once its off-chain network is connected. Missing: {inline(cap(d["integration"]))}'
                     f'<p style="margin-top:8px"><a class="btn primary" href="{e(issue)}">{e(INTEGRATION_CTA)}</a></p></div>')
        eth_links = []
        if etherscan and eth.get("address"):
            eth_links.append(f'<a href="{etherscan}/address/{e(eth["address"])}">Etherscan</a>')
        if eth.get("source_url"):
            eth_links.append(f'<a href="{e(eth["source_url"])}">Source on Sourcify</a>')
        proxy = ""
        if eth.get("proxy"):
            proxy = f'<details class="dev"><summary>Proxy</summary><p class="faint sm">Implementation behind proxy {addr(eth["proxy"], "proxy address")}</p></details>'
        sn_links = []
        if sn.get("address") and voyager:
            sn_links.append(f'<a href="{voyager}/contract/{e(sn["address"])}">Voyager</a>')
            sn_links.append(f'<a href="{starkscan}/contract/{e(sn["address"])}">Starkscan</a>')
        if sn.get("deploy_tx") and voyager:
            sn_links.append(f'<a href="{voyager}/tx/{e(sn["deploy_tx"])}">Deploy transaction</a>')
        alias = ""
        if sn.get("alias"):
            alias = (f'<div class="evmrow"><div class="k">EVM address on Starknet</div>{addr(sn["alias"], "EVM address")}'
                     '<p>Starknet addresses are 251 bits; hyperdrive gives each contract a 160-bit EVM address, registered in HdRegistry. '
                     'Contracts see it as <code>address(this)</code>. <a href="/how-it-works/#assumed">How addresses map</a>.</p></div>')

        def full_addr(a, label):
            if not a:
                return '<div class="addr"><span class="faint">Not deployed yet</span></div>'
            return f'<div class="addr"><span title="{e(a)}">{e(a)}</span>{copy_btn(a, label)}</div>'

        cname = METAMORPHO.get(slug) or d.get("name") or slug
        proto = d.get("protocol") or ""
        page_title = f"{cname} ({proto}) on Starknet" if proto else f"{cname} on Starknet"
        share_title = f"{page_title} - hyperdrive"
        header = f"""
<nav class="crumbs" aria-label="Breadcrumb"><a href="/contracts/">Contracts</a> / {e(proto)}</nav>
<p class="kicker">{e(proto)}</p>
<div class="chead">{self.logo(slug, proto or d.get("name"), "lg")}<h1>{e(cname)}</h1>{badge(status)}{integration_badge() if d.get("integration") else ""}{self.gov_badge(slug)}<span class="kind">{e(d.get("kind") or "")}</span>{share_btn(f"/contracts/{slug}/", share_title, cname)}</div>
{f'<p class="cdesc">{inline(cap(d["description"]))}</p>' if d.get("description") else ""}
{self.built_from(slug, d)}
{self.summary_bar(slug, d)}
{self.lic_row(slug, d)}
{self.gov_callout(slug)}
{fail}
<div class="chains">
<div class="chain"><div class="label">{ICON["eth"]}{e(eth_name)}</div>{full_addr(eth.get("address"), "Ethereum address")}<div class="links">{" ".join(eth_links)}</div>{proxy}</div>
<div class="chain"><div class="label">{ICON["stark"]}{e(net_name)}</div>{full_addr(sn.get("address"), "Starknet address")}<div class="links">{" ".join(sn_links) or ('<span class="faint">No public explorer for this network</span>' if sn.get("address") else '<span class="faint">No explorer links until it is deployed</span>')}</div>{alias}</div>
</div>
<div class="callout info"><strong>State.</strong> The Starknet deployment starts with empty storage: balances, positions, owners and settings on Ethereum do not carry over.</div>"""
        secs = []
        secs.append(("differences", "Check findings", self.sec_findings(d)))
        secs.append(("assumptions", "Assumptions", self.sec_assumptions(d)))
        secs.append(("tests", "Differential tests (revm)", self.sec_tests(d)))
        secs.append(("cost", "L2 gas", self.sec_cost(d)))
        secs.append(("classes", "Classes", self.sec_classes(d)))
        secs.append(("reproduce", "Reproduce", self.sec_reproduce(d, eth)))
        secs.append(("attestations", "Attestations", self.sec_attest(d, voyager)))
        secs = [x for x in secs if x[2]]
        toc = "".join(f'<a href="#{i}">{t}</a>' for i, t, _ in secs)
        main = "".join(
            f'<section class="csec" id="{i}" aria-labelledby="{i}-h"><h2 id="{i}-h">{t}<a class="anchor" href="#{i}" aria-label="Link to {t}">#</a></h2>{h}</section>'
            for i, t, h in secs)
        report = (f'<div class="layout"><div>{main}</div><aside class="toc" aria-label="On this page"><p>On this page</p>{toc}</aside></div>'
                  if secs else '<p class="muted" style="margin-top:32px">No build report yet for this contract.</p>')
        scripts = ""
        if self.interactive(d):
            body_main, scripts = self.explorer(slug, d, sn, net_id, report)
        else:
            body_main = report
        body = f"""<div class="wrap">{header}
{body_main}
{self.siblings(slug, d)}
</div>"""
        c_desc = trim_desc(
            f"{proto + ' ' if proto else ''}{cname} compiled from Ethereum Solidity to Starknet: "
            f"{STATUS_TEXT.get(status, status)}. " + (d.get("description") or "")
        )
        c_status_badge = ("Live and attested on Starknet" if status == "deployed" and self.attested(slug)
                          else "Live on Starknet" if status == "deployed"
                          else cap(STATUS_TEXT.get(status, status)))
        if status == "deployed":
            c_og = self.og.add(
                f"contract-{slug}",
                proto or "Deployed contract",
                cname,
                d.get("description") or f"Unmodified {proto or cname} Solidity contract compiled to Starknet.",
                badge_text=c_status_badge,
                footer="Ethereum Solidity -> Native Starknet",
            )
        else:
            c_og = "/og/contracts.png" if self.og.bin else "/og.png"
        proto_key = re.sub(r"[^a-z0-9]+", "-", proto.lower()).strip("-") if proto else ""
        proto_in_list = any(p["key"] == proto_key for p in self.protocol_list())
        crumbs = [("Home", "/"), ("Registry", "/contracts/")]
        if proto:
            crumbs.append((proto, f"/protocols/#p-{proto_key}" if proto_in_list else f"/contracts/?q={proto}"))
        crumbs.append((cname, f"/contracts/{slug}/"))
        lic_obj = d.get("license") or self.lic(slug) or {}
        src_ld = {
            "@context": "https://schema.org",
            "@type": "SoftwareSourceCode",
            "name": cname,
            "description": c_desc,
            "programmingLanguage": "Solidity",
            "runtimePlatform": "Starknet / Cairo",
            "codeRepository": eth.get("source_url") or GITHUB,
            "url": self.base + f"/contracts/{slug}/",
        }
        if lic_obj.get("spdx"):
            src_ld["license"] = lic_obj.get("text") or lic_obj["spdx"]
        self.page(f"/contracts/{slug}/", page_title, c_desc, body, "/contracts/", scripts,
                  og_image=c_og,
                  og_alt=f"{cname} ({proto or 'Ethereum'}) - {c_status_badge}. Ethereum Solidity -> Native Starknet.",
                  jsonld=[self.ld_breadcrumbs(crumbs), src_ld])

    def governed(self, slug):
        """Is this one of the GOVERNED contracts, deployed, with the Governor deployed?"""
        dep = self.deployment(slug)
        return slug in GOVERNED and bool(dep and dep["evm"]) and self.gov_ready()

    def gov_badge(self, slug):
        if not self.governed(slug):
            return ""
        return (f'<a class="govbadge" href="{GOV_PATH}#/controls/{e(slug)}" title="The owner is the governance timelock">'
                f'{ICON["vote"]}Governed by STRK holders</a>')

    def gov_callout(self, slug):
        """Contract pages of governed contracts: which owner functions need a passed proposal."""
        if not self.governed(slug):
            return ""
        fns = "".join(f"<li><code>{e(fn)}</code>: {e(t)}</li>" for fn, t in GOVERNED[slug])
        return (f'<div class="callout gov" id="governance"><strong>Governed by STRK holders.</strong> The owner is the governance timelock: '
                f'these calls run only as part of a proposal that vSTRK holders passed.<ul class="govfns">{fns}</ul>'
                f'<p><a href="{GOV_PATH}#/controls/{e(slug)}">Owner and parameters, live</a> · <a href="{GOV_PATH}#/new">Propose a change</a></p></div>')

    def built_from(self, slug, d):
        """A renamed deployment (METAMORPHO: the on-chain name differs from the
        Ethereum original's): which Ethereum contract's source it was built from."""
        if slug not in METAMORPHO:
            return ""
        a = (d.get("ethereum") or {}).get("address")
        where = f' ({e(short(a))})' if a else ""
        return f'<p class="faint sm builtfrom">Built from the {e(d.get("name") or slug)} MetaMorpho source on Ethereum{where}.</p>'

    def summary_bar(self, slug, d):
        """Under the description: exact operations, blocked findings, revm matches (each only when measured)
        and a button per app."""
        tiers = (d.get("check") or {}).get("tiers")
        runs = (d.get("tests") or {}).get("diff_runs") or []
        stats = []
        if tiers is not None:
            if tiers.get("exact") is not None:
                stats.append((f'{tiers["exact"]:,}', "exact operations"))
            b = tiers.get("blocked") or 0
            stats.append((f"{b:,}" if b else "None", "blocked" if b else "blocked findings"))
        if runs:
            m = sum(1 for r in runs if r.get("match") is True)
            stats.append((f"{m:,}/{len(runs):,}", "calls match revm"))
        apps = self.app_kinds(slug)
        btns = "".join(f'<a class="btn{" primary" if i == 0 else ""}" href="{p}" title="{e(label)}">{"Open app" if len(apps) == 1 else e(label.split(":")[0])}</a>'
                       for i, (p, label, _) in enumerate(apps))
        if not stats and not btns:
            return ""
        st = "".join(f"<div><b>{v}</b><span>{e(t)}</span></div>" for v, t in stats)
        return (f'<div class="cbar{" applink" if btns else ""}">' + (f'<div class="stats">{st}</div>' if st else "")
                + (f'<div class="actions">{btns}</div>' if btns else "") + '</div>')

    def siblings(self, slug, d):
        """Other contracts of the same project (logo owner, else protocol)."""
        me = self.project(slug, d.get("protocol"))
        rows = [s for s in self.index["contracts"]
                if s["slug"] != slug and self.project(s["slug"], s.get("protocol")) == me]
        if not rows:
            return ""
        chips = "".join(
            f'<a class="sib" href="/contracts/{e(s["slug"])}/">{self.logo(s["slug"], s.get("protocol") or s.get("name"))}'
            f'<span>{e(METAMORPHO.get(s["slug"]) or s["name"])}</span>{badge(s.get("status", ""))}</a>' for s in rows)
        return f'<section class="siblings" aria-labelledby="sib-h"><h2 id="sib-h">More from {e(me)}</h2><div class="sibs">{chips}</div></section>'

    def trademarks(self):
        """How it works: which logos are shown, whose they are and where they came from."""
        by = {}
        for s in self.index["contracts"]:
            lg = self.slug_logo.get(s["slug"])
            if lg:
                by.setdefault(lg["id"], []).append(s)
        rows = []
        for lid, ss in sorted(by.items(), key=lambda kv: ((self.logos[kv[0]].get("project") or "").lower(), kv[0])):
            lg = self.logos[lid]
            src = lg.get("source") or ""
            host = re.sub(r"^https?://([^/]+).*$", r"\1", src)
            used = ", ".join(f'<a href="/contracts/{e(s["slug"])}/">{e(s["name"])}</a>' for s in ss)
            rows.append(f'<tr><td data-label="Logo">{self.logo(ss[0]["slug"], lg.get("project"))}</td>'
                        f'<td data-label="Owner">{e(lg.get("project") or "")}</td><td data-label="Shown for">{used}</td>'
                        f'<td data-label="Source"><a href="{e(src)}">{e(host)}</a><small class="faint">{e(lg.get("attribution") or "")}, '
                        f'retrieved {e(lg.get("retrieved") or "")}</small></td></tr>')
        none = [s for s in self.index["contracts"] if not self.slug_logo.get(s["slug"])]
        mono = (f'<p class="muted" style="margin-top:12px;font-size:14px">No logo is shown for {", ".join(e(s["name"]) for s in none)}: '
                'they get a letter instead.</p>') if none else ""
        table = (f'<div class="table rtable tmtable"><table><thead><tr><th scope="col">Logo</th><th scope="col">Owner</th>'
                 f'<th scope="col">Shown for</th><th scope="col">Source</th></tr></thead><tbody>{"".join(rows)}</tbody></table></div>') if rows else ""
        return f"""<section class="block" id="trademarks">
<h2>Trademarks</h2>
<p class="muted" style="margin-top:8px;max-width:680px">hyperdrive is not affiliated with or endorsed by any project listed in this registry. Project names and logos are trademarks of their owners. They are shown only to identify the original Ethereum contract that each Starknet build comes from. The images are copied from public icon sets, resized and served from this site; <code>registry/logos.toml</code> records each source. To have a logo removed or changed, <a href="{GITHUB}/issues">open an issue</a>.</p>
{table}{mono}
</section>"""

    def explorer(self, slug, d, sn, net_id, report):
        """Tabs of a deployed contract: Overview (live state and the report), Read, Write, Events."""
        net = self.network(net_id)
        abi_path = self.out / "contracts" / slug / "abi.json"
        abi_path.parent.mkdir(parents=True, exist_ok=True)
        abi_bytes = json.dumps(d["abi"], separators=(",", ":")).encode()
        abi_path.write_bytes(abi_bytes)
        abi_v = hashlib.sha256(abi_bytes).hexdigest()[:10]
        known = {}
        for c in self.contracts.values():
            a = ((c or {}).get("starknet") or {}).get("alias")
            if a:
                known[a.lower()] = c["slug"]
        cfg = {
            "slug": slug,
            "name": d.get("name"),
            "address": sn["address"],
            "alias": sn.get("alias"),
            "deploy_tx": sn.get("deploy_tx"),
            "deploy_block": sn.get("deploy_block"),
            "classes": [{"name": c.get("name"), "class_hash": c.get("class_hash")} for c in sn.get("classes") or []],
            "network": {k: net.get(k) for k in ["key", "name", "chain_id", "rpc", "explorer", "registry", "value_token", "dev"]},
            "abi": f"/contracts/{slug}/abi.json?v={abi_v}",
            "entry_points": sn.get("entry_points"),
            "known": known,
        }
        cfg_json = json.dumps(cfg, separators=(",", ":")).replace("</", "<\\/")
        n_read = sum(1 for i in d["abi"] if i.get("type") == "function" and i.get("stateMutability") in ("view", "pure"))
        n_write = sum(1 for i in d["abi"] if i.get("type") == "function" and i.get("stateMutability") not in ("view", "pure"))
        n_ev = sum(1 for i in d["abi"] if i.get("type") == "event")
        tabs = [("overview", "Overview", None), ("read", "Read", n_read), ("write", "Write", n_write), ("events", "Events", n_ev)]
        bar = "".join(
            f'<a role="tab" href="#{"" if t == "overview" else t}" data-tab="{t}" id="t-{t}" aria-controls="tab-{t}" aria-selected="{"true" if t == "overview" else "false"}">'
            f'{label}{f" <span class=c>{n}</span>" if n is not None else ""}</a>'
            for t, label, n in tabs)
        nojs = '<p class="muted">Calling the contract needs JavaScript.</p>'
        body = f"""<nav class="xtabs" role="tablist" aria-label="Contract">{bar}</nav>
<noscript><style>.xtabs{{display:none}} [role=tabpanel]{{display:block!important}}</style></noscript>
<section role="tabpanel" id="tab-overview" aria-labelledby="t-overview">
<div class="livebox" id="x-live"><p class="faint">Reading the contract on {e(net["name"])}…</p><noscript>{nojs}</noscript></div>
{report}
</section>
<section role="tabpanel" id="tab-read" aria-labelledby="t-read" hidden><div class="xpanel" id="x-read">{nojs}</div></section>
<section role="tabpanel" id="tab-write" aria-labelledby="t-write" hidden><div class="xpanel" id="x-write">{nojs}</div></section>
<section role="tabpanel" id="tab-events" aria-labelledby="t-events" hidden><div class="xpanel" id="x-events">{nojs}</div></section>
<script type="application/json" id="hd-contract">{cfg_json}</script>"""
        scripts = f'<script type="module" src="/x/explorer.js?v={self.v}"></script>\n'
        if self.dev_signer and net["dev"]:
            scripts += f'<script src="/devsigner.js?v={self.v}" defer></script>\n'
        return body, scripts

    def sec_findings(self, d):
        check = d.get("check") or {}
        tiers = check.get("tiers")
        findings = check.get("findings")
        if tiers is None and not findings:
            return ""
        tiers = tiers or {}
        tiles = "".join(
            f'<div>{tier_badge(t)}<b>{num(tiers.get(t))}</b><p>{TIER_TEXT[t]}</p></div>' for t in TIERS)
        out = [f'<p class="muted"><code>hyperdrive check</code> reports every place this contract depends on the EVM, at its Solidity line. '
               f'Exact counts operations; the other tiers count findings. <a href="/how-it-works/#tiers">About tiers</a>.</p>',
               f'<div class="tiers">{tiles}</div>']
        findings = findings or []
        for t in ["blocked", "divergent"]:
            fs = [f for f in findings if f.get("tier") == t]
            if not fs:
                continue
            items = []
            for f in fs:
                info = self.diags.get(f.get("code"), {})
                loc = f'{e(f["file"])}:{f["line"]}' if f.get("file") and f.get("line") else (e(f.get("file") or ""))
                snip = f'<pre tabindex="0"><code>{e(f["snippet"])}</code></pre>' if f.get("snippet") else ""
                help_ = f'<p class="help">{inline(info["todo"])}</p>' if info.get("todo") else ""
                if t == "divergent":
                    ack = (f'<p class="ack"><b>Acknowledged:</b> {inline(f["acknowledged"])}</p>' if f.get("acknowledged")
                           else '<p class="ack no"><b>Not acknowledged.</b></p>')
                else:
                    ack = ""
                items.append(
                    f'<div class="finding"><div class="fh"><a class="code" href="/how-it-works/#{e(f.get("code", ""))}">{e(f.get("code", ""))}</a>'
                    f'<span class="title">{inline(f.get("title"))}</span><span class="loc">{loc}</span></div>{snip}{help_}{ack}</div>')
            out.append(f'<div class="tgroup"><h3>{tier_badge(t)} {len(fs)} {"finding" if len(fs) == 1 else "findings"}</h3>{"".join(items)}</div>')
        collapsed = []
        for t in ["mapped", "exact"]:
            fs = [f for f in findings if f.get("tier") == t]
            if not fs:
                continue
            groups = {}
            for f in fs:
                groups.setdefault(f.get("code"), []).append(f)
            parts = []
            for code, g in sorted(groups.items(), key=lambda kv: (-len(kv[1]), kv[0] or "")):
                info = self.diags.get(code, {})
                occ = "".join(
                    f'<div class="occ"><span>{e(f.get("file") or "")}{":" + str(f["line"]) if f.get("line") else ""}</span><span>{e(f.get("snippet") or "")}</span></div>'
                    for f in g)
                todo = f'<p class="help" style="font-size:13.5px;color:var(--text-2);margin:0 0 10px">{inline(info["todo"])}</p>' if info.get("todo") else ""
                parts.append(
                    f'<details class="mgroup"><summary><a class="code mono" href="/how-it-works/#{e(code or "")}">{e(code or "")}</a>'
                    f'<span>{inline(g[0].get("title"))}</span><span class="n">{len(g)}</span></summary><div class="body">{todo}{occ}</div></details>')
            label = "Mapped: equivalent under the assumptions below" if t == "mapped" else "Exact findings"
            collapsed.append((len(fs), f'<div class="tgroup"><h3>{tier_badge(t)} {e(label)}</h3>{"".join(parts)}</div>'))
        if collapsed:
            n = sum(k for k, _ in collapsed)
            out.append(f'<details class="tcollapse"><summary>{n:,} mapped and exact {"finding" if n == 1 else "findings"}</summary>'
                       + "".join(h for _, h in collapsed) + '</details>')
        if tiers.get("exact"):
            out.append(f'<p class="muted" style="margin-top:20px;font-size:14px">The other {tiers["exact"]:,} operations translate exactly: proved equivalent, with no assumption.</p>')
        return "".join(out)

    def sec_assumptions(self, d):
        a = d.get("assumptions")
        intro = ('<p class="muted">From the build\'s certificate: what this contract\'s equivalence rests on, beyond the Lean proof. '
                 '<a href="/how-it-works/#assumed">What these mean</a>.</p>')
        if not a:
            return ""
        lis = "".join(f'<li><span class="id">{e(x.get("id") or "")}</span><span>{inline(cap(x.get("text")))}</span></li>' for x in a)
        ids = [x.get("id") for x in a if (x.get("id") or "").startswith("A-")]
        what = f'{len(a)} {"assumption" if len(a) == 1 else "assumptions"}' + (f': {", ".join(ids)}' if ids else "")
        return intro + f'<details class="tcollapse"><summary>{e(what)}</summary><ul class="alist">{lis}</ul></details>'

    def sec_tests(self, d):
        t = d.get("tests") or {}
        runs = t.get("diff_runs") or []
        intro = '<p class="muted">The same calls run on the compiled Cairo and on revm, compared on return data, reverts, events, storage and balances.</p>'
        if not runs:
            return ""
        summary = f'<p style="margin-bottom:16px">{inline(t["summary"])}</p>' if t.get("summary") else ""
        rows = "".join(
            f'<tr><td class="mono pri">{e(r.get("call") or "")}</td>'
            f'<td data-label="Result">{"<span class=match>match</span>" if r.get("match") else ("<span class=mismatch>mismatch</span>" if r.get("match") is False else "<span class=nm>not yet measured</span>")}</td>'
            f'<td data-label="EVM gas" class="num">{num(r.get("evm_gas"))}</td><td data-label="L2 gas" class="num">{num(r.get("l2_gas"))}</td></tr>'
            for r in runs)
        return (intro + summary + '<div class="table rtable"><table><thead><tr><th scope="col">Call</th><th scope="col">Result</th>'
                f'<th scope="col" class="num">EVM gas</th><th scope="col" class="num">Starknet L2 gas</th></tr></thead><tbody>{rows}</tbody></table></div>')

    def sec_cost(self, d):
        g = d.get("gas") or []
        intro = ('<p class="muted">EVM gas on Ethereum next to Starknet L2 gas for the same call. They are different units with different prices, '
                 'so compare contracts, not the two columns. Raw is the EVM calldata entry point; typed is the Starknet ABI entry point. '
                 f'<a href="{DOCS}/costs.md">About costs</a>.</p>')
        if not g:
            return ""
        rows = "".join(
            f'<tr><td class="mono pri">{e(r.get("call") or "")}</td><td data-label="EVM gas" class="num">{num(r.get("evm_gas"))}</td>'
            f'<td data-label="L2 gas, raw" class="num">{num(r.get("l2_gas"))}</td><td data-label="L2 gas, typed" class="num">{num(r.get("l2_gas_typed"))}</td></tr>'
            for r in g)
        return (intro + '<div class="table rtable"><table><thead><tr><th scope="col">Call</th><th scope="col" class="num">EVM gas</th>'
                f'<th scope="col" class="num">L2 gas, raw</th><th scope="col" class="num">L2 gas, typed</th></tr></thead><tbody>{rows}</tbody></table></div>')

    def sec_classes(self, d):
        sn = d.get("starknet") or {}
        cl = sn.get("classes") or []
        intro = (f'<p class="muted">Starknet limits a class to {LIMIT:,} CASM felts. A larger contract is split by function selector into classes '
                 'that call each other by library call.</p>')
        if not cl:
            return ""
        rows = []
        for c in cl:
            f = c.get("casm_felts")
            if f is None:
                meter = '<span class="nm">not yet measured</span>'
            else:
                pct = min(100.0, 100.0 * f / LIMIT)
                meter = (f'<div style="display:flex;align-items:center;gap:10px;justify-content:flex-end"><span>{f:,}</span>'
                         f'<div class="meter{" over" if f > LIMIT else ""}" role="img" aria-label="{pct:.0f} percent of the limit"><i style="width:{pct:.1f}%"></i></div></div>')
            h = c.get("class_hash")
            hh = addr(h, "class hash") if h else '<span class="faint">not declared</span>'
            rows.append(f'<tr><td class="mono pri">{e(c.get("name") or "")}</td><td data-label="Class hash">{hh}</td>'
                        f'<td data-label="CASM felts" class="num">{meter}</td></tr>')
        bs = sn.get("build_seconds")
        foot = f'<p class="faint" style="font-size:13px;margin-top:12px">Build time: {bs} s (wall time, depends on the compile cache).</p>' if bs is not None else ""
        return (intro + '<div class="table rtable"><table><thead><tr><th scope="col">Class</th><th scope="col">Class hash</th>'
                f'<th scope="col" class="num">CASM felts of {LIMIT:,}</th></tr></thead><tbody>{"".join(rows)}</tbody></table></div>' + foot)

    def sec_reproduce(self, d, eth):
        r = d.get("reproduce")
        if not r:
            return ""
        intro = '<p class="muted">Rebuilds from the Sourcify source with the settings below and compares class hashes with the deployed ones.</p>'
        c = cmd(r) if r else '<p class="muted"><span class="nm">No command recorded yet.</span></p>'

        def v(x):
            if x is None:
                return '<span class="nm">not recorded</span>'
            if isinstance(x, bool):
                return "yes" if x else "no"
            if isinstance(x, int):
                return f"{x:,}"
            return f"<code>{e(str(x))}</code>"
        kv = [("solc (deployed)", v(eth.get("solc"))), ("Optimizer runs", v(eth.get("optimizer_runs"))),
              ("Via IR (deployed)", v(eth.get("via_ir"))), ("Compilation target", v(eth.get("compilation_target"))),
              ("Sourcify match", v(eth.get("sourcify")))]
        dl = "".join(f"<dt>{k}</dt><dd>{val}</dd>" for k, val in kv)
        return intro + c + f'<details class="dev"><summary>Compiler settings of the Ethereum build</summary><dl class="kv">{dl}</dl></details>'

    def sec_attest(self, d, voyager):
        a = d.get("attestations") or []
        reg = self.index.get("registry_address")
        intro = ('<p class="muted">Each attestation is an on-chain record that someone rebuilt this contract and got the deployed class hashes. '
                 'Anyone who runs <code>hyperdrive verify</code> can add one.'
                 + (f' Registry: {addr(reg, "registry address")}' if reg else "") + '</p>')
        if not a:
            return ""
        who = {attester_label(x.get("attester")) for x in a}
        if who == {"hyperdrive maintainer"}:
            intro += ('<p class="callout info"><strong>Self-attested.</strong> Every attestation of this contract is from the hyperdrive maintainer. '
                      'An independent rebuild with <code>hyperdrive verify --attest</code> adds a second attester.</p>')
        rows = []
        for x in a:
            tx = x.get("tx")
            txl = f'<a class="mono" href="{voyager}/tx/{e(tx)}">{e(short(tx))}</a>' if tx and voyager else e(short(tx or ""))
            rows.append(f'<tr><td data-label="Attester">{addr(x.get("attester"), "attester")}<span class="att-who">{e(attester_label(x.get("attester")))}</span></td>'
                        f'<td data-label="Kind">{e(x.get("kind") or "")}</td>'
                        f'<td data-label="Time">{e(x.get("time") or "")}</td><td data-label="Transaction">{txl}</td></tr>')
        return (intro + '<div class="table rtable"><table><thead><tr><th scope="col">Attester</th><th scope="col">Kind</th><th scope="col">Time</th>'
                f'<th scope="col">Transaction</th></tr></thead><tbody>{"".join(rows)}</tbody></table></div>')

    def trust(self):
        legend = "".join(f'<div class="card">{tier_badge(t)}<p>{TIER_TEXT[t]}.</p></div>' for t in TIERS)
        diag_rows = "".join(
            f'<tr id="{c}"><td class="pri"><a href="#{c}">{c}</a></td><td class="tag">{tier_badge(v["tier"])}</td><td class="wide" data-label="Meaning">{inline(v["meaning"])}</td><td class="muted wide" data-label="What to do">{inline(v["todo"])}</td></tr>'
            for c, v in sorted(self.diags.items()))
        diag = (f'<div class="table rtable diag"><table><thead><tr><th scope="col">Code</th><th scope="col">Tier</th><th scope="col">Meaning</th>'
                f'<th scope="col">What to do</th></tr></thead><tbody>{diag_rows}</tbody></table></div>') if diag_rows else \
            f'<p class="muted">See <a href="{DOCS}/diagnostics.md">docs/diagnostics.md</a>.</p>'
        body = f"""
<div class="wrap">
<section class="block narrow" style="padding-top:56px">
<h1>Trust model</h1>
<p class="lead">A registry entry claims one thing: the Starknet class is the Ethereum contract's Sourcify source compiled by hyperdrive. Below: what is proved in Lean 4, tested against revm, assumed per build and trusted.</p>
</section>

<section class="block">
<div class="split" id="verify"><div><h2>Reproducible builds</h2><span class="tag badge plain">reproducible</span></div><div class="prose">
<p>The source comes from Sourcify, which matched it to the bytecode on Ethereum. hyperdrive compiles it deterministically: the same source, compiler settings, hyperdrive version and <code>hyperdrive.toml</code> always give the same Starknet class hashes. If they equal the hashes deployed on Starknet, the deployment is that source.</p>
{self.flow()}
{cmd("hyperdrive verify <ethereum address> --starknet <starknet address> --network sepolia")}
<p>HdAttestations on Starknet records who rebuilt a contract and which class hashes they got. <code>hyperdrive verify --attest</code> adds an attestation from any account.</p>
</div></div>

<div class="split" id="proved"><div><h2>Proved in Lean 4</h2><span class="tag badge exact">Lean 4</span></div><div class="prose">
<p>Checked by Lean, with no <code>sorry</code> and only standard axioms (<code>hyperdrive prove</code>):</p>
<ul>
<li><strong>The lowering.</strong> Every execution of a Yul statement, function or program is matched by its Cairo lowering, for any meaning of the builtins.</li>
<li><strong>Word arithmetic.</strong> The runtime's 256-bit arithmetic equals the Yellow Paper's definitions.</li>
<li><strong>Memory.</strong> <code>mload</code>, <code>mstore</code>, <code>mstore8</code> and the byte copies read and write exactly the EVM's bytes.</li>
<li><strong>Storage and hashing.</strong> keccak256 hashes exactly the memory bytes; storage behaves as the EVM's word map (assuming Poseidon is collision resistant).</li>
<li><strong>Calls.</strong> Calldata, returndata, revert data and event data cross a Starknet call unchanged; call frames, rollback, CREATE and CREATE2 addresses and nonces behave as on the EVM.</li>
<li><strong>The Cairo printer, class splitting and library linking.</strong> The printed Cairo runs as the proved lowering; a split contract has the unsplit contract's outcomes; linking keeps every execution.</li>
<li><strong>Precompiles.</strong> Each precompile's routine has theorems; the sha256 and secp256k1/r1 syscalls they call are trusted.</li>
</ul>
<p>The theorem list, per component and per precompile: <a href="{DOCS}/proofs.md">docs/proofs.md</a>.</p></div></div>

<div class="split" id="tested"><div><h2>Tested against revm</h2><span class="tag badge mapped">revm</span></div><div class="prose">
<p>Compared call by call with revm: the precompiles and value transfers, every example contract and the OpenZeppelin ERC20 and ERC721 scenarios. On a contract page, "Differential tests (revm)" lists the calls run for that contract and whether Cairo and revm agreed on return data, reverts, events, storage and balances.</p>
</div></div>

<div class="split" id="assumed"><div><h2>Assumptions</h2><span class="tag badge divergent">per contract</span></div><div class="prose">
<p>Each build writes the assumptions it relies on to <code>ASSUMPTIONS.md</code>; the contract page shows them. The common ones:</p>
<ul>
<li><strong>A-STORAGE-HASH.</strong> hyperdrive's Poseidon hashes have no collisions on the inputs a contract can reach (storage slots and hash caches).</li>
<li><strong>A-ALIAS.</strong> Contracts are registered with the alias registry, and an unregistered account's low 160 bits are not a registered alias. Two registered addresses never share an alias (that part is proved).</li>
<li><strong>A-SLOT-HASH.</strong> When mapping slots use Poseidon instead of keccak256, neither hash collides on reachable slots and constant slots stay clear of hashed ones. Off-chain tools that compute a mapping's slot number must use hyperdrive's slot function.</li>
<li><strong>A-SLOT-MODE.</strong> Code built with Poseidon slots and code built with keccak256 slots never share storage; an upgrade must keep the slot mode.</li>
<li><strong>A-SPLIT.</strong> A contract split into several classes runs each part with the main contract's storage, caller and address, and the part classes on the network are the ones whose hashes are embedded.</li>
<li><strong>Mapped findings and acknowledged divergences.</strong> Each mapped behaviour (for example, <code>msg.sender</code> is the caller's 160-bit alias) and each divergence the builder accepted, with their stated reason.</li>
</ul></div></div>

<div class="split" id="trusted"><div><h2>Trusted components</h2><span class="tag badge">not checked here</span></div><div class="prose">
<p>Neither proved nor tested by hyperdrive:</p>
<ul>
<li><strong>solc</strong>, which turns Solidity into Yul. hyperdrive starts from solc's Yul, so a solc bug affects both chains alike.</li>
<li><strong>The Yul parser</strong> in hyperdrive, <strong>the Cairo compiler</strong> (that it runs the printed Cairo as the proof models it) and the <strong>Sierra-to-CASM compiler</strong>.</li>
<li><strong>The Starknet OS</strong>, which runs the classes.</li>
<li><strong>Sourcify</strong>, for the match between the source and the Ethereum bytecode. You can check that match yourself with any Solidity verifier.</li>
</ul></div></div>

<div class="split" id="state"><div><h2>State</h2></div><div class="prose">
<p>A Starknet deployment starts with empty storage. Balances, positions, owners and settings on Ethereum do not carry over, and the deployment is not run by the Ethereum protocol's team unless the registry says so. Equivalence is about behaviour: the same calls on the same state give the same results.</p>
<p>Block times, gas units and account contracts differ on Starknet; <code>hyperdrive check</code> reports each dependency on them as a finding with a code (below).</p>
</div></div>
</section>

<section class="block" id="tiers">
<h2>Tiers</h2>
<p class="muted" style="margin-top:8px;max-width:680px">Every finding has a tier. Divergent findings must be acknowledged with a reason before a build counts; blocked ones stop the build.</p>
<div class="legend">{legend}</div>
</section>

<section class="block" id="codes">
<div class="section-head"><div><h2>Diagnostic codes</h2><p>Generated by <code>hyperdrive explain --markdown</code>. <code>hyperdrive explain HD0151</code> explains one code in the terminal.</p></div>
<a class="btn" href="{DOCS}/diagnostics.md">On GitHub</a></div>
{diag}
</section>
{self.licenses_section()}
{self.trademarks()}
</div>"""
        trust_desc = ("How hyperdrive verifies Solidity-to-Starknet builds: deterministic Sourcify rebuilds, "
                      "Lean 4 proofs, revm differential tests, assumptions, and diagnostic codes.")
        trust_og = self.og.add(
            "how-it-works", "Trust model", "Lean 4 proofs, revm tests & diagnostics",
            "Deterministic Sourcify rebuilds, on-chain class-hash attestations, and every EVM difference.",
            badge_text="Trust model",
            footer="Unmodified Solidity. Verified against revm. Proved in Lean 4.",
        )
        self.page("/how-it-works/", "Trust Model, Lean 4 Proofs & Diagnostics", trust_desc, body, "/how-it-works/",
                  og_image=trust_og, og_alt="hyperdrive trust model: Lean 4 proofs, revm differential tests, and diagnostic codes",
                  jsonld=[self.ld_breadcrumbs([("Home", "/"), ("Trust model", "/how-it-works/")])])

    def developers(self):
        steps = [
            ("Install", "Installs <code>hyperdrive</code> into <code>~/.hyperdrive/bin</code> (prebuilt for macOS and Linux on x86_64 and arm64, otherwise built with cargo) and runs <code>hyperdrive doctor</code>, which fetches solc and the Cairo corelib once. "
             f'Options: <code>sh -s -- --help</code>. <a href="/install.sh">Read the script</a>. From source: <code>{e(INSTALL_SOURCE)}</code>, then <code>hyperdrive doctor</code>.',
             INSTALL),
            ("Init a Foundry project", "In the project root. Adds <code>hyperdrive.toml</code>; <code>foundry.toml</code>, sources, tests and remappings stay as they are.",
             "hyperdrive init"),
            ("Check", "Every EVM dependency, with a code and the Solidity line. Acknowledge divergent findings in <code>hyperdrive.toml</code> with a reason; blocked ones need a source change.",
             "hyperdrive check src/MyContract.sol"),
            ("Test", "<code>*.t.sol</code> Foundry tests run on the compiled Cairo; scenarios run on Cairo and on revm and are compared call by call.",
             "hyperdrive test"),
            ("Bench", "L2 gas per call, class sizes against the 81,920-felt limit, and native Cairo baselines.",
             "hyperdrive bench"),
            ("Deploy", "Declare and deploy. <code>--dry-run</code> estimates fees first.",
             "hyperdrive deploy src/MyContract.sol --network sepolia --account myaccount"),
            ("Verify", "Rebuild from the Ethereum contract's Sourcify source and compare class hashes with the deployment. <code>--attest</code> records the result in HdAttestations.",
             "hyperdrive verify <ethereum address> --starknet <starknet address> --network sepolia"),
        ]
        lis = "".join(f'<li><h3>{t}</h3><p>{d}</p>{cmd(c)}</li>' for t, d, c in steps)
        provider = self.provider_reference()
        body = f"""
<div class="wrap">
<section class="block narrow" style="padding-top:56px">
<h1>Developers</h1>
<p class="lead">Keep your Solidity, your Foundry tests and your ethers.js frontend. hyperdrive compiles unmodified Solidity to Starknet classes, reports each EVM dependency at its Solidity line, and runs your <code>*.t.sol</code> tests on Cairo.</p>
<div class="actions"><a class="btn primary" href="{DOCS}/guide.md">Read the guide</a><a class="btn" href="#provider">EIP-1193 provider</a><a class="btn" href="{GITHUB}">GitHub</a></div>
</section>
<section class="block" style="padding-top:16px">
{self.dev_terminal()}
</section>
<section class="block narrow">
<ol class="steps">{lis}</ol>
</section>
<section class="block">
<div class="grid4" style="grid-template-columns:repeat(auto-fit,minmax(220px,1fr))">
<a class="card" href="{DOCS}/guide.md"><h3>Guide</h3><p>Quickstart, Foundry tests on Cairo, scenarios, and what changes from the EVM.</p><span class="go">docs/guide.md</span></a>
<a class="card" href="/how-it-works/#codes"><h3>Diagnostics</h3><p>Every code <code>check</code> can report, its tier and what to do about it.</p><span class="go">Diagnostic codes</span></a>
<a class="card" href="{DOCS}/costs.md"><h3>Costs</h3><p>How L2 gas is measured and where the cost of compiled contracts goes.</p><span class="go">docs/costs.md</span></a>
<a class="card" href="{GITHUB}/issues"><h3>Registry listing</h3><p>Open an issue with the Ethereum addresses to add a contract to the registry.</p><span class="go">Open an issue</span></a>
</div>
</section>
{provider}
</div>"""
        dev_desc = ("Install the hyperdrive CLI to compile Foundry Solidity projects to Starknet, "
                    "check EVM differences, run Foundry tests on Cairo, benchmark gas, and verify.")
        dev_og = self.og.add(
            "developers", "Developers & CLI", "Solidity to Starknet Compiler & CLI",
            "Compile Foundry projects, run *.t.sol tests on Cairo, benchmark L2 gas, deploy and verify.",
            badge_text="CLI",
            footer="Ethereum Solidity -> Native Starknet",
        )
        self.page("/developers/", "Solidity to Starknet Compiler & CLI", dev_desc, body, "/developers/",
                  og_image=dev_og, og_alt="hyperdrive Solidity to Starknet Compiler and CLI for Foundry projects",
                  jsonld=[self.ld_breadcrumbs([("Home", "/"), ("Developers", "/developers/")])])

    def provider_reference(self):
        """The EIP-1193 provider the apps use: how each Ethereum JSON-RPC method maps to Starknet."""
        net = self.app_network()
        if not net:
            return ""
        unsupported = ["eth_sign, personal_sign, eth_signTypedData*: a Starknet account has no secp256k1 key, and contracts see it as its low 160 bits",
                       "eth_sendRawTransaction: Starknet transactions are signed by the account contract",
                       "eth_getStorageAt: hyperdrive stores mapping slots under Poseidon hashes (HD0123)",
                       "eth_subscribe, eth_newFilter, eth_feeHistory, contract creation"]
        return f"""<section class="block" id="provider"><h2>EIP-1193 provider</h2>
<p class="muted" style="margin-top:8px;max-width:720px">Each <a href="/apps/">app</a> is ethers v6 code against <code>window.hdEthereum</code> (also announced through EIP-6963), an EIP-1193 provider backed by a Starknet wallet (get-starknet: Ready, Braavos; or Cartridge Controller) and Starknet JSON-RPC. It answers EVM JSON-RPC the way hyperdrive contracts see the chain.</p>
<div class="table rtable two"><table><thead><tr><th scope="col">Method</th><th scope="col">On Starknet</th></tr></thead><tbody>
<tr><td><code>eth_chainId</code></td><td><code>{e(net.get("chain_id") or "")}</code>: the Starknet chain id, which <code>block.chainid</code> returns inside the contracts, so EIP-712 domains match</td></tr>
<tr><td><code>eth_accounts</code></td><td>the connected account's low 160 bits: <code>msg.sender</code> in contracts built with the default address mode</td></tr>
<tr><td><code>eth_call</code></td><td><code>starknet_call</code> of <code>__evm_call</code> on the address <code>HdRegistry.resolve_with</code> gives for the EVM address; reverts are error 3 with the revert data</td></tr>
<tr><td><code>eth_sendTransaction</code></td><td>one wallet invoke of <code>__evm_call</code>; with value, <code>approve</code> of the value token and <code>__evm_call_value</code></td></tr>
<tr><td><code>eth_estimateGas</code></td><td><code>starknet_estimateFee</code> (SKIP_VALIDATE): Starknet L2 gas, a different unit from EVM gas</td></tr>
<tr><td><code>eth_getLogs</code>, receipts</td><td>Starknet events of registered contracts: keys are the topics as (high, low) pairs, data is <code>[len, 16-byte chunks]</code></td></tr>
<tr><td><code>eth_getBalance</code></td><td>the value token balance (STRK by default) of the connected account or a registered contract; 0 for other addresses</td></tr>
<tr><td><code>eth_getCode</code></td><td><code>0x00</code> for registered contracts, <code>0x</code> otherwise</td></tr>
</tbody></table></div>
<p class="faint sm">Not supported: {"; ".join(e(x) for x in unsupported)}.</p></section>"""

    # ------------------------------------------------------------ apps

    def deployment(self, slug):
        """Where a registry slug is deployed: { slug, name, sn, evm, deploy_block, abi } or None.
        The site data first; registry/state/<network>.json for contracts deployed since."""
        d = self.contracts.get(slug) or {}
        sn = d.get("starknet") or {}
        if sn.get("address"):
            return {"slug": slug, "name": d.get("name") or slug, "protocol": d.get("protocol"), "sn": sn["address"], "evm": sn.get("alias"),
                    "deploy_block": sn.get("deploy_block"), "abi": d.get("abi"), "in_registry": True}
        st = self.state.get(slug)
        if st and st.get("address"):
            return {"slug": slug, "name": d.get("name") or STATE_NAMES.get(slug, slug), "protocol": d.get("protocol"), "sn": st["address"], "evm": st.get("evm_address"),
                    "deploy_block": st.get("deploy_block"), "abi": d.get("abi"), "in_registry": slug in self.contracts}
        return None

    def app_kinds(self, slug):
        """The apps of one contract: [(path, label, standard)]."""
        d = self.contracts.get(slug) or {}
        dep = self.deployment(slug)
        if slug == SEAPORT and dep and dep["evm"]:
            return [("/apps/seaport/", "Seaport: NFT listings, offers and sales", "nft-market")]
        if slug in EAS.values() and self.eas_ready():
            return [("/apps/eas/", "EAS: schemas, attestations, timestamps", "attest")]
        if slug in VAULT_V2.values() and self.vault_v2_ready():
            return [("/apps/morpho/#curate", "Morpho Vault V2: earn, create and curate vaults", "lending")]
        ens = [("/apps/ens/", "ENS: register and manage .eth names", "names")] if slug in ENS.values() and self.ens_ready() else []
        if not (dep and dep["evm"] and d.get("abi")):
            if ens:
                return ens
            if slug in UNISWAP.values() and self.deployment(UNISWAP["poolManager"]):
                return [("/apps/uniswap/", "Uniswap v4: pools, swap, liquidity", "dex")]
            return []
        fn = {i.get("name") for i in d["abi"] if i.get("type") == "function"}
        out = list(ens)
        if slug == MORPHO:
            out.append(("/apps/morpho/", "Morpho: earn, borrow, positions", "lending"))
        if slug in UNISWAP.values():
            out.append(("/apps/uniswap/", "Uniswap v4: pools, swap, liquidity", "dex"))
        if {"asset", "deposit", "withdraw", "redeem", "previewDeposit", "convertToAssets"} <= fn:
            out.append((f"/apps/vault/{slug}/", ("MetaMorpho vault: deposit, withdraw" if slug in METAMORPHO else "ERC-4626 vault: deposit, withdraw, redeem")
                        + (", cooldown" if "cooldownAssets" in fn else ""), "erc4626"))
        if {"transfer", "approve", "balanceOf", "allowance", "totalSupply"} <= fn and "ownerOf" not in fn:
            out.append((f"/apps/token/{slug}/", "ERC20: balance, transfer, approve", "erc20"))
        elif {"ownerOf", "balanceOf", "transferFrom", "safeTransferFrom"} <= fn:
            out.append((f"/apps/token/{slug}/", "ERC721: owned tokens, transfer", "erc721"))
        return out

    def eas_ready(self):
        dep = self.deployment(EAS["eas"])
        return bool(dep and dep["evm"] and self.app_network())

    def vault_v2_ready(self):
        """The Morpho app shows Vault V2 once Morpho Blue and VaultV2Factory are deployed."""
        m, f = self.deployment(MORPHO), self.deployment(VAULT_V2["factory"])
        return bool(m and m["evm"] and f and f["evm"] and self.app_network())

    def vault_v2(self):
        """Vault V2 parts for the Morpho app: { factory, adapterFactory, irm, tusd }, each { evm, deploy_block } or None."""
        part = lambda v: {"evm": v["evm"], "deploy_block": v["deploy_block"]} if v and v["evm"] else None
        out = {k: part(self.deployment(v)) for k, v in VAULT_V2.items()}
        out["irm"] = part(self.deployment(MORPHO_IRM))
        out["tusd"] = part(self.deployment(TUSD))
        return out

    def ens_ready(self):
        dep = self.deployment(ENS["controller"])
        return bool(dep and dep["evm"])

    def app_network(self):
        key = self.index.get("network")
        net = self.network(key)
        return net if net["rpc"] else None

    def known_tokens(self):
        """EVM alias -> { slug, name, app } of every deployed contract, for labels in the apps."""
        known = {}
        for slug in list(self.contracts) + [s for s in self.state if s not in self.contracts]:
            dep = self.deployment(slug)
            if dep and dep["evm"]:
                apps = [p for p, _, std in self.app_kinds(slug) if std in ("erc20", "erc721")]
                # url: where a click on the name goes: its app, its registry page, else Voyager.
                ex = (self.app_network() or {}).get("explorer")
                url = apps[0] if apps else f"/contracts/{slug}/" if slug in self.contracts else f"{ex}/contract/{dep['sn']}" if ex else None
                known[dep["evm"].lower()] = {"slug": slug, "name": METAMORPHO.get(slug, dep["name"]), "app": apps[0] if apps else None, "url": url}
        return known

    def app_page(self, path, title, kicker, kind, slug, desc, cfg, logo_slug=None, contract_link=None, active="/apps/", hero="",
                 page_title=None, meta_desc=None, og_key=None, og_sub=None, og_badge="Live on Starknet", app_category="FinanceApplication"):
        net = self.app_network()
        cfg = {**cfg, "network": {k: net.get(k) for k in ["key", "name", "chain_id", "rpc", "explorer", "registry", "value_token", "dev"]},
               "known": self.known_tokens()}
        cfg_json = json.dumps(cfg, separators=(",", ":")).replace("</", "<\\/")
        full_title = page_title or f"{title} on Starknet"
        share_title = full_title if full_title.startswith("hyperdrive") else f"{full_title} - hyperdrive"
        # One header row (logo, name, wallet; the site header shows the network) so the app's first
        # control is above the fold; the description is one line under it.
        meta = ['<a class="ah-new" href="/start/">New here? Read the guide</a>']
        if logo_slug != "hyperdrive":
            meta.append('<span title="Storage started empty on Starknet">Empty at launch: Ethereum balances do not carry over.</span>')
        if slug and slug in self.contracts:
            meta.append(f'<a href="/contracts/{e(slug)}/">{"View verified contract" if self.attested(slug) else "View contract"}</a>')
        elif contract_link:
            meta.append(contract_link)
        meta.append(share_btn(path, share_title, title))
        body = f"""<div class="wrap app">
<div class="apphead">
<div class="ah-id">{self.logo(logo_slug or slug or "", kicker, "lg")}<h1>{e(title)}</h1></div>
<div id="app-wallet"></div>
</div>
<p class="ah-desc">{desc} <span class="ah-meta">{" · ".join(meta)}</span></p>
{hero}<div id="app-faucet"></div>
<div id="app-main"><div class="app-load" aria-busy="true"><span class="skel" style="width:40%"></span><span class="skel"></span><span class="skel" style="width:70%"></span></div><noscript><p class="muted">The app needs JavaScript.</p></noscript></div>
<script type="application/json" id="hd-app">{cfg_json}</script>
</div>"""
        scripts = f'<script type="module" src="/x/apps.js?v={self.v}"></script>\n'
        if self.dev_signer and net["dev"]:
            scripts += f'<script src="/devsigner.js?v={self.v}" defer></script>\n'
        plain_desc = meta_desc or re.sub(r"<[^>]+>", "", desc)
        if og_key:
            og_img = self.og.add(
                og_key,
                f"Live on {net['name']}" if og_key != "governance" else "Governance",
                f"{title} on Starknet" if og_key != "governance" else "Protocol Governance (vSTRK)",
                og_sub or plain_desc,
                badge_text=og_badge,
                footer="Unmodified Solidity on Starknet - Verified against revm",
            )
        elif slug and slug in self.contracts and self.deployment(slug) and self.og.bin:
            og_img = f"/og/contract-{slug}.png"
        else:
            og_img = "/og/apps.png" if self.og.bin else "/og.png"
        crumbs = [("Home", "/"), (title, path)] if path == GOV_PATH else [("Home", "/"), ("Apps", "/apps/"), (title, path)]
        app_ld = [
            self.ld_breadcrumbs(crumbs),
            {
                "@context": "https://schema.org",
                "@type": "WebApplication",
                "name": full_title,
                "url": self.base + path,
                "applicationCategory": app_category,
                "operatingSystem": "Web",
                "isAccessibleForFree": True,
                "description": trim_desc(plain_desc, 160),
            },
        ]
        self.page(path, full_title, plain_desc, body, active, scripts,
                  og_image=og_img, og_alt=f"{full_title} - Unmodified Solidity on Starknet, verified against revm",
                  jsonld=app_ld)

    def faucets(self, token_slug=None):
        """Deployed faucets (FAUCETS), all or those of one token: [{ slug, evm, token }]."""
        out = []
        for slug, tok in FAUCETS.items():
            dep = self.deployment(slug)
            if dep and dep["evm"] and (token_slug is None or tok == token_slug):
                out.append({"slug": slug, "evm": dep["evm"], "token": tok})
        return out

    def metamorpho_vaults(self):
        """Deployed METAMORPHO vaults for the Morpho app: [{ slug, name, evm, deploy_block }]."""
        out = []
        for slug, name in METAMORPHO.items():
            dep = self.deployment(slug)
            if dep and dep["evm"]:
                out.append({"slug": slug, "name": name, "evm": dep["evm"], "deploy_block": dep["deploy_block"]})
        return out

    def contract_cfg(self, dep, extra=None):
        return {"slug": dep["slug"], "name": dep["name"], "address": dep["sn"], "evm": dep["evm"], "deploy_block": dep["deploy_block"], **(extra or {})}

    def apps(self):
        """/apps/ and one page per app. Only for deployed contracts on a network with an RPC."""
        if not self.app_network():
            return
        tokens, vaults = [], []
        for slug in self.contracts:
            for path, label, std in self.app_kinds(slug):
                if std == "names":
                    continue  # /apps/ens/, below
                d = self.contracts[slug]
                dep = self.deployment(slug)
                fn = {i.get("name") for i in d.get("abi") or [] if i.get("type") == "function"}
                if std in ("erc20", "erc721"):
                    tokens.append((slug, d, path, std))
                    tname = self.display_name(slug, d)
                    self.app_page(path, tname, d.get("protocol") or "", std.upper(), slug,
                                  (f"Balance, transfer and approve on the unmodified {e(tname)} ERC20 contract." if std == "erc20" else
                                   f"Owned tokens and transfers on the unmodified {e(d.get('name') or slug)} ERC721 contract.")
                                  + (f" Built from the {e(d.get('name') or slug)} MetaMorpho source on Ethereum." if slug in METAMORPHO else ""),
                                  {"app": "token", "standard": std, "contract": self.contract_cfg(dep, {"enumerable": "tokenOfOwnerByIndex" in fn}),
                                   "faucets": self.faucets(slug) if std == "erc20" else []})
                elif std == "erc4626":
                    vaults.append((slug, d, path))
                    morpho = self.deployment(MORPHO)
                    if slug in METAMORPHO and morpho and morpho["evm"]:
                        self.app_page(path, METAMORPHO[slug], "Morpho", "MetaMorpho", slug,
                                      f"Deposit and withdraw on {e(METAMORPHO[slug])}, an unmodified MetaMorpho vault on the registry's Morpho Blue, "
                                      f"built from the {e(d.get('name') or slug)} MetaMorpho source on Ethereum.",
                                      {"app": "morpho", "contract": self.contract_cfg(morpho), "vaults": self.metamorpho_vaults(), "v2": self.vault_v2(),
                                       "start": f"vault/{dep['evm'].lower()}", "faucets": self.faucets()})
                        continue
                    cool = "cooldownAssets" in fn
                    self.app_page(path, d.get("name") or slug, d.get("protocol") or "", "ERC-4626", slug,
                                  f"Deposit, withdraw and redeem on the unmodified {e(d.get('name') or slug)} ERC-4626 vault" + (
                                      ", with its cooldown and unstake flow." if cool else "."),
                                  {"app": "vault", "contract": self.contract_cfg(dep, {"cooldown": cool})})
        lending = []
        morpho = self.deployment(MORPHO)
        if morpho and morpho["evm"]:
            lending.append(MORPHO)
            self.app_page("/apps/morpho/", "Morpho", "Morpho", "lending", MORPHO,
                          "Lend tUSD to earn interest, or borrow tUSD against STRK. Connect a wallet and claim free tUSD below, then deposit in Earn or pick a market in Borrow."
                          + (" Curate creates and sets up a Vault V2." if self.vault_v2_ready() else "") + " Unmodified Morpho contracts.",
                          {"app": "morpho", "contract": self.contract_cfg(morpho), "vaults": self.metamorpho_vaults(), "v2": self.vault_v2(), "faucets": self.faucets()},
                          page_title="Morpho Blue on Starknet",
                          meta_desc="Lend tUSD to earn interest, borrow against STRK, or curate Vault V2 on unmodified Morpho Blue contracts compiled from Ethereum Solidity to Starknet.",
                          og_key="app-morpho",
                          og_sub="Earn in MetaMorpho vaults, supply and borrow on Morpho Blue markets, or curate Vault V2.")
        names = []
        if self.ens_ready():
            names.append(ENS["controller"])
            ens = {k: self.deployment(v) for k, v in ENS.items()}
            missing = [k for k, v in ens.items() if not (v and v["evm"]) and k != "publicResolver"]
            self.app_page("/apps/ens/", "ENS", "ENS", "names", ENS["controller"],
                          "Register a .eth name for your address and set its records. Search a name, then request and register it: "
                          f"two transactions, rent paid in {e(self.value_symbol())}. Unmodified ENS contracts."
                          + ("" if ens["publicResolver"] else " The PublicResolver is not deployed yet: names register without records.")
                          + (f" Not deployed yet: {e(', '.join(ENS[k] for k in missing))}." if missing else ""),
                          {"app": "ens", "value_symbol": self.value_symbol(), "seaport": self.seaport_path(),
                           "ens": {k: ({"slug": v["slug"] if v["in_registry"] else None, "evm": v["evm"], "deploy_block": v["deploy_block"]} if v and v["evm"] else None)
                                   for k, v in ens.items()}},
                          page_title="ENS .eth Names on Starknet",
                          meta_desc=f"Search, register, renew, and set records for .eth names on unmodified ENS contracts compiled from Ethereum Solidity to Starknet. Rent paid in {self.value_symbol()}.",
                          og_key="app-ens",
                          og_sub=f"Search, register, renew, and set records for .eth names on Starknet. Rent paid in {self.value_symbol()}.",
                          app_category="UtilitiesApplication")
        dex = []
        parts = {k: self.deployment(v) for k, v in UNISWAP.items()}
        if parts["poolManager"]:
            dex.append(UNISWAP["poolManager"])
            missing = [UNISWAP[k] for k, v in parts.items() if not v]
            u = {k: ({"slug": v["slug"] if v["in_registry"] else None, "evm": v["evm"], "deploy_block": v["deploy_block"]} if v and v["evm"] else None) for k, v in parts.items()}
            # Tokens the swap and position selectors offer besides the pools'
            # own currencies: the test stablecoin and the native token links.
            utokens = [{"evm": d["evm"], "slug": s} for s in UNISWAP_TOKENS if (d := self.deployment(s)) and d["evm"]]
            utokens += [{"evm": evm, "native_link": sym} for sym, evm in native_links(self.index.get("network"))]
            u["tokens"] = utokens
            self.app_page("/apps/uniswap/", "Uniswap v4", "Uniswap v4", "dex", UNISWAP["poolManager"],
                          "Swap STRK and tUSD, or add liquidity to earn swap fees. Connect a wallet and claim free tUSD below, then enter an amount. Unmodified Uniswap v4 contracts."
                          + (f" {len(missing)} of {len(parts)} contracts are not deployed yet; their parts of the page stay off." if missing else ""),
                          {"app": "uniswap", "uniswap": u, "faucets": self.faucets(), "seaport": self.seaport_path()},
                          page_title="Uniswap v4 on Starknet",
                          meta_desc="Swap STRK and tUSD or provide liquidity on unmodified Uniswap v4 contracts compiled from Ethereum Solidity to Starknet. Claim free test tUSD to try.",
                          og_key="app-uniswap",
                          og_sub="Swap STRK and tUSD, explore pools, and manage concentrated liquidity positions.")
        gov = self.governance_app(morpho, parts["poolManager"])
        market = self.seaport_app()
        attest = self.eas_app()
        self.apps_index(tokens, vaults, lending, dex, parts, gov, names, market, attest)

    def eas_app(self):
        """/apps/eas/: schemas, attestations and timestamps on EAS, when it is deployed. Returns [slug] or []."""
        if not self.eas_ready():
            return []
        part = lambda v: {"slug": v["slug"] if v["in_registry"] else None, "evm": v["evm"], "deploy_block": v["deploy_block"]} if v and v["evm"] else None
        dep, reg = self.deployment(EAS["eas"]), self.deployment(EAS["registry"])
        ens = {k: part(self.deployment(ENS[k])) for k in ("registry", "publicResolver")}
        self.app_page("/apps/eas/", "Ethereum Attestation Service", "EAS", "attest", EAS["eas"],
                      "Register a schema, attest to an address or a piece of data under it, revoke, and timestamp data. "
                      "Attestations are made on-chain from your Starknet account. Unmodified EAS contracts.",
                      {"app": "eas", "eas": part(dep), "registry": part(reg),
                       "ens": ens if ens["registry"] else None, "ensApp": "/apps/ens/" if self.ens_ready() else None},
                      page_title="EAS Attestations on Starknet",
                      meta_desc="Register schemas, create and revoke on-chain attestations, and timestamp data on unmodified Ethereum Attestation Service contracts on Starknet.",
                      og_key="app-eas",
                      og_sub="Register schemas, make and revoke on-chain attestations, and timestamp data.",
                      app_category="UtilitiesApplication")
        return [EAS["eas"]]

    def governed_names(self):
        """Names of the GOVERNED contracts deployed on the site's network, for prose ("Morpho Blue and the Uniswap v4 PoolManager")."""
        the = lambda n: f"the {n}" if n.startswith("Uniswap") else n
        return [the(GOVERNED_NAMES.get(s) or self.display_name(s)) for s in GOVERNED if (d := self.deployment(s)) and d["evm"]]

    def governable(self):
        """Contracts governance may own: GOVERNED (with what a proposal can change), then every other
        deployed contract whose ABI has owner(). The page reads each owner() and lists the timelock's."""
        out = []

        def add(slug, params):
            dep = self.deployment(slug)
            if not (dep and dep["evm"]):
                return
            apps = [p for p, _, _ in self.app_kinds(slug)]
            name = GOVERNED_NAMES.get(slug) or self.display_name(slug)
            out.append({"slug": slug, "name": name, "evm": dep["evm"], "sn": dep["sn"],
                        "page": f"/contracts/{slug}/" if slug in self.contracts else None, "app": apps[0] if apps else None,
                        "params": [list(p) for p in params], "known": slug in GOVERNED})
        for slug, params in GOVERNED.items():
            add(slug, params)
        for slug in sorted(self.contracts):
            abi = (self.contracts.get(slug) or {}).get("abi") or []
            if slug not in GOVERNED and any(i.get("type") == "function" and i.get("name") == "owner" and not i.get("inputs")
                                            and i.get("stateMutability") in ("view", "pure") for i in abi):
                add(slug, [])
        return out

    def gov_cfg(self):
        """What the home band and the governance page read live: the Governor, timelock, votes and the governable contracts."""
        part = lambda v: {"slug": v["slug"], "name": v["name"], "address": v["sn"], "evm": v["evm"], "deploy_block": v["deploy_block"]} if v and v["evm"] else None
        gov = {k: part(self.deployment(v)) for k, v in GOVERNANCE.items()}
        return {"gov": gov, "governable": self.governable()}

    def governance_app(self, morpho, pool_manager):
        """/governance/ once the Governor is deployed (registry state, GOVERNANCE): the numbers, what
        governance controls, the treasury, then the app (proposals, delegate, vote, queue, execute).
        /apps/governance/ redirects to it. Returns the deployed parts."""
        gov = {k: self.deployment(v) for k, v in GOVERNANCE.items()}
        if not (gov["governor"] and gov["governor"]["evm"]):
            return None
        part = lambda v: {"slug": v["slug"], "name": v["name"], "address": v["sn"], "evm": v["evm"], "deploy_block": v["deploy_block"]} if v and v["evm"] else None
        tusd = self.deployment("test-usd")
        cfg = {"app": "governance", **self.gov_cfg(),
               # Contracts the timelock owns or is expected to own, and the tokens its treasury holds besides the value token.
               "owned": {"morpho": part(morpho), "poolManager": part(pool_manager)},
               "tokens": [part(tusd)] if tusd and tusd["evm"] else [],
               # The protocol directory's protocols (the "Accept protocol" and "Set fee recipient" actions) and 0xSplits, if deployed.
               "protocols": self.protocol_cfg(), "splits": self.splits_cfg()}
        explorer = self.app_network().get("explorer")
        link = (f'<a href="{e(explorer)}/contract/{e(gov["governor"]["sn"])}">View the Governor on Voyager</a>' if explorer else None)
        owned = self.governed_names()
        owns = f" The timelock owns {' and '.join(owned)}." if owned else ""
        # The numbers are read live (governance.js fills them); each stays hidden until it is above 0.
        stats = "".join(f'<div data-k="{k}" hidden><b></b><span>{e(t)}</span></div>' for k, t in GOV_NUMBERS)
        hero = f"""<section class="ghero" aria-label="Governance in numbers">
<div class="stats gstats" id="gov-numbers" aria-live="polite">{stats}</div>
<div class="actions gh-acts"><a class="btn primary" href="#/delegate">Lock STRK and delegate</a><a class="btn" href="#/proposals">Vote on proposals</a><a class="btn gh-more" href="#/new">New proposal</a><a class="btn gh-more" href="#/controls">What governance controls</a>{f'<a class="btn gh-more" href="/teams/">For builders</a>' if self.protocol_list() else ''}</div>
</section>
"""
        self.app_page(GOV_PATH, "Governance", "Governance", "governance", GOVERNANCE["governor"],
                      "Anyone with vSTRK (STRK locked in Starknet's voting token and delegated) votes. "
                      f"A passed proposal runs through the timelock after its delay.{owns}"
                      + (' Plans for a protocol: <a href="/protocols/">protocols</a>, <a href="/teams/">for teams</a>.' if self.protocol_list() else ""), cfg,
                      logo_slug="hyperdrive", contract_link=link, active=GOV_PATH, hero=hero,
                      page_title="Starknet Protocol Governance (vSTRK)",
                      meta_desc="Lock STRK into vSTRK, delegate voting power, and vote on proposals governing deployed Ethereum protocols on Starknet through an on-chain timelock.",
                      og_key="governance",
                      og_sub="Lock STRK into vSTRK, delegate, and vote on proposals governing Ethereum protocols on Starknet.",
                      og_badge="vSTRK Timelock",
                      app_category="UtilitiesApplication")
        self.redirect("/apps/governance/", GOV_PATH)
        return gov

    def redirect(self, path, to):
        """A static redirect page at `path` that keeps the query and hash (#/proposal/<id> deep links)."""
        url = self.base + to
        doc = f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8"><title>Moved to {e(to)}</title>
<link rel="canonical" href="{e(url)}"><meta name="robots" content="noindex">
<script>location.replace({json.dumps(to)} + location.search + location.hash)</script>
<meta http-equiv="refresh" content="0; url={e(to)}">
</head><body><p>This page moved to <a href="{e(to)}">{e(to)}</a>.</p></body></html>
"""
        target = self.out / path.lstrip("/") / "index.html"
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(doc)

    def seaport_path(self):
        """/apps/seaport/ when the marketplace page exists (Seaport deployed), else None: the ENS and Uniswap apps link items to it."""
        dep = self.deployment(SEAPORT)
        return "/apps/seaport/" if dep and dep["evm"] else None

    def seaport_app(self):
        """/apps/seaport/: the NFT marketplace over Seaport 1.6, when it is deployed. Returns [slug] or []."""
        dep = self.deployment(SEAPORT)
        if not (dep and dep["evm"]):
            return []
        cols = []
        for slug, (name, std, special) in SEAPORT_NFTS.items():
            c = self.deployment(slug)
            if c and c["evm"]:
                cols.append({"slug": slug, "name": name, "evm": c["evm"], "deploy_block": c["deploy_block"], "standard": std, "special": special})
        ctl, tusd = self.deployment(ENS_CONTROLLER), self.deployment(TUSD)
        self.app_page("/apps/seaport/", "Seaport", "Seaport", "nft-market", SEAPORT,
                      "Buy, sell and make offers on NFTs. Open an item to buy it or make an offer; list your own from Account "
                      "(one transaction, no off-chain signature). Unmodified Seaport 1.6. "
                      + (f"Collections: {e(', '.join(c['name'] for c in cols))}." if cols else "No NFT collection is deployed yet."),
                      {"app": "seaport", "contract": self.contract_cfg(dep), "collections": cols,
                       "ensController": {"evm": ctl["evm"], "deploy_block": ctl["deploy_block"]} if ctl and ctl["evm"] else None,
                       "tusd": {"evm": tusd["evm"]} if tusd and tusd["evm"] else None,
                       "valueSymbol": "STRK", "faucets": self.faucets(TUSD)},
                      page_title="Seaport NFT Marketplace on Starknet",
                      meta_desc="Buy, sell, and make offers on ENS names and Uniswap v4 positions on unmodified Seaport 1.6 contracts compiled from Ethereum Solidity to Starknet.",
                      og_key="app-seaport",
                      og_sub="List, buy, and make offers on ENS .eth names and Uniswap v4 liquidity positions.")
        return [SEAPORT]

    def value_symbol(self):
        """The symbol of msg.value on the site's network: index.json `networks[key].value_symbol`, else STRK."""
        return self.network(self.index.get("network")).get("value_symbol") or "STRK"

    # The /apps/ card per protocol app: (key, path, title, subtitle, verb,
    # logo slug, live count) where the live count is (event signature,
    # contract slug, unit singular, unit plural) for apps.js to count logs.
    APP_CARDS = [
        ("dex", "/apps/uniswap/", "Uniswap v4", "Swap and provide liquidity", "Swap tokens, explore pools and manage liquidity positions.",
         "uniswap-v4-pool-manager", ("Initialize(bytes32,address,address,uint24,int24,address,uint160,int24)", "uniswap-v4-pool-manager", "pool", "pools")),
        ("lending", "/apps/morpho/", "Morpho", "Lend and borrow", "Earn in Morpho vaults; supply, borrow and repay on Morpho Blue markets.",
         "morpho-blue", ("CreateMarket(bytes32,(address,address,address,address,uint256))", "morpho-blue", "market", "markets")),
        ("names", "/apps/ens/", "ENS", "Register .eth names", "Search, register and renew .eth names; set their records.",
         "ens-eth-registrar-controller", ("NameRegistered(string,bytes32,address,uint256,uint256,uint256)", "ens-eth-registrar-controller", "name registered", "names registered")),
        ("nft", "/apps/seaport/", "Seaport", "NFT marketplace", "List, buy and make offers on ENS names and Uniswap v4 positions.",
         SEAPORT, ("OrderFulfilled(bytes32,address,address,address,(uint8,address,uint256,uint256)[],(uint8,address,uint256,uint256,address)[])", SEAPORT, "sale", "sales")),
        ("attest", "/apps/eas/", "EAS", "Attestations", "Register schemas, make and revoke attestations, timestamp data.",
         "eas", ("Attested(address,address,bytes32,bytes32)", "eas", "attestation", "attestations")),
        ("governance", GOV_PATH, "Governance", "Vote and propose", "Lock STRK into vSTRK, delegate and vote; the timelock runs passed proposals.",
         "hyperdrive", ("ProposalCreated(uint256,address,address[],uint256[],string[],bytes[],uint256,uint256,string)", GOVERNANCE["governor"], "proposal", "proposals")),
    ]

    def display_name(self, slug, d=None):
        """The name a deployment goes by on Starknet (METAMORPHO: its on-chain name), else the catalog name."""
        d = d if d is not None else (self.contracts.get(slug) or {})
        nft = SEAPORT_NFTS.get(slug)
        return METAMORPHO.get(slug) or (nft[0] if nft else None) or d.get("name") or STATE_NAMES.get(slug, slug)

    def app_entries(self, have):
        """The protocol apps that exist: [(key, path, title, subtitle, verb, logo slug, count cfg or None, fallback text)]."""
        out = []
        for key, path, title, sub, verb, logo, count in self.APP_CARDS:
            if key not in have:
                continue
            sig, cslug, one, many = count
            dep = self.deployment(cslug)
            cfg = {"id": key, "sig": sig, "evm": dep["evm"], "from": dep.get("deploy_block") or 0, "one": one, "many": many} if dep and dep["evm"] else None
            out.append((key, path, title, sub, verb, logo, cfg, have[key]))
        return out

    def apps_index(self, tokens, vaults, lending, dex, parts, gov=None, ens_names=(), market=(), attest=()):
        net = self.app_network()
        # The fallback line of a card until (or unless) its live count is above 0.
        have = {}
        if dex:
            n = sum(1 for v in parts.values() if v)
            have["dex"] = f"{n} of {len(parts)} contracts deployed"
        if lending:
            have["lending"] = (f"{len(self.metamorpho_vaults())} vault{'' if len(self.metamorpho_vaults()) == 1 else 's'}, Morpho Blue markets"
                               + (", Vault V2" if self.vault_v2_ready() else ""))
        if ens_names:
            have["names"] = f"Rent in {self.value_symbol()}"
        if market:
            have["nft"] = "Listings, offers and sales"
        if attest:
            have["attest"] = "Schemas and attestations"
        if gov:
            n = sum(1 for v in gov.values() if v)
            have["governance"] = f"{n} of {len(gov)} deployed"
        entries = self.app_entries(have)
        cards = []
        counts = []
        for key, path, title, sub, verb, logo, cfg, fallback in entries:
            if cfg:
                counts.append(cfg)
            # One stretched link to the app, so a card can carry a second
            # link (the Governor's contract).
            extra = ""
            g = (gov or {}).get("governor") if key == "governance" else None
            if g and GOVERNANCE["governor"] in self.contracts:
                extra = f'<a class="ac-x" href="/contracts/{GOVERNANCE["governor"]}/">Governor contract</a>'
            elif g and g.get("sn") and net.get("explorer"):
                extra = f'<a class="ac-x" href="{e(net["explorer"])}/contract/{e(g["sn"])}">Governor contract</a>'
            cards.append(f'<div class="appcard"><div class="ac-h">{self.logo(logo, title)}<div><a class="ac-l" href="{path}"><b>{e(title)}</b></a><small>{e(sub)}</small></div></div>'
                         f'<p>{e(verb)}</p><div class="ac-n" data-count="{e(key)}"><span class="ac-v">{e(fallback)}</span>{extra}<span class="go">Open</span></div></div>')
        others = []
        for s, d, p, std in sorted(tokens, key=lambda t: (t[3], self.display_name(t[0], t[1]).lower())):
            if s in METAMORPHO:
                continue  # its vault is listed below
            others.append((s, self.display_name(s, d), p, std.upper()))
        for s, d, p in vaults:
            others.append((s, self.display_name(s, d), p, "ERC-4626 vault"))
        listing = "".join(f'<a href="{p}">{self.logo(s, n)}<span>{e(n)}</span><small>{e(k)}</small></a>' for s, n, p, k in others)
        other_sec = (f'<section class="block"><h2>Tokens and vaults</h2><p class="muted" style="margin-top:8px">Balance, transfer, approve; '
                     f'deposit and withdraw. One page per deployed token and vault contract.</p><div class="applist">{listing}</div></section>') if others else ""
        cfg_json = json.dumps({"network": {k: net.get(k) for k in ["key", "name", "chain_id", "rpc", "explorer", "registry", "value_token", "dev"]},
                               "counts": counts}, separators=(",", ":")).replace("</", "<\\/")
        body = f"""<div class="wrap">
<section class="block" style="padding-top:56px">
<p class="kicker">{e(net["name"])}{" testnet" if net.get("key") != "SN_MAIN" else ""}</p>
<h1>Ethereum apps on Starknet</h1>
<p class="lead">The unmodified Ethereum contracts, used from a Starknet wallet. The frontends are standard Ethereum code (ethers.js v6) over an <a href="/developers/#provider">EIP-1193 provider</a>. Reads need no wallet.</p>
{self.onboarding()}
<h2 style="margin-top:56px">{len(cards)} apps</h2>
<div class="appcards">{"".join(cards)}</div>
</section>
{other_sec}
<script type="application/json" id="hd-apps-index">{cfg_json}</script>
</div>"""
        scripts = f'<script type="module" src="/x/apps.js?v={self.v}"></script>\n'
        apps_desc = (f"Use unmodified Uniswap v4, Morpho, ENS, Seaport, and EAS on {net['name']} from a Starknet wallet. "
                     "Standard ethers.js frontends over EIP-1193.")
        apps_og = self.og.add(
            "apps", f"Live on {net['name']}", "Ethereum Apps on Starknet",
            "Uniswap v4, Morpho Blue, ENS, Seaport 1.6, and EAS running unmodified Solidity with native STRK.",
            badge_text=f"{len(cards)} live apps",
            footer="Unmodified Solidity on Starknet - Verified against revm",
        )
        self.page("/apps/", "Ethereum Apps on Starknet: Uniswap, Morpho, ENS", apps_desc, body, "/apps/", scripts,
                  og_image=apps_og, og_alt=f"Live Ethereum apps on {net['name']}: Uniswap v4, Morpho, ENS, Seaport, and EAS",
                  jsonld=[self.ld_breadcrumbs([("Home", "/"), ("Apps", "/apps/")])])

    # ------------------------------------------------------------ licenses, protocols, teams

    def lic(self, slug):
        """The `license` object of a contract (SCHEMA.md), from its detail, else its summary."""
        d = self.contracts.get(slug) or {}
        if d.get("license"):
            return d["license"]
        return next((s.get("license") for s in self.index["contracts"] if s["slug"] == slug), None)

    def lic_label(self, l):
        if not l:
            return "not recorded"
        if l.get("spdx") and self.lic_converted(l) and l.get("change_license"):
            return f'{l["change_license"]} (was {l["spdx"]})'
        if l.get("spdx"):
            return l["spdx"]
        if l.get("repository"):
            return f'{l["repository"]} (repository)'
        return "no SPDX tag"

    def lic_converted(self, l):
        """Has a business license passed its change date (converts_by against the data's date)?"""
        cb, today = (l or {}).get("converts_by"), (self.index.get("generated_at") or "")[:10]
        return bool(cb and today and cb <= today)

    def lic_restricted(self, l):
        """A business license still before its change date: production use needs the licensor's grant."""
        return bool(l and l.get("business") and not self.lic_converted(l))

    def lic_badge(self, l, short=False):
        cls = " biz" if self.lic_restricted(l) else ""
        if short and l and l.get("spdx"):
            l = {**l, "converts_by": None}
        title = LICENSE_NAMES.get((l or {}).get("spdx") or "", "")
        if title and self.lic_converted(l):
            title = f"{title}, converted on its change date {l['converts_by']}"
        attr = f' title="{e(title)}"' if title else ""
        return f'<span class="lic{cls}"{attr}>{e(self.lic_label(l))}</span>'

    def lic_note(self, l):
        """The one-line note of a business license (empty for other licenses)."""
        if not (l and l.get("business")):
            return ""
        name = LICENSE_NAMES.get(l["spdx"], l["spdx"])
        if self.lic_converted(l):
            to = l.get("change_license") or "its change license"
            return f"{name}: the change date ({l['converts_by']}) has passed; the code is now under {to}."
        key = self.index.get("network")
        where = f" ({self.network(key)['name'].replace('Starknet ', '')} is a testnet)" if key != "SN_MAIN" else ""
        until = f"waits until {l['converts_by']}" if l.get("converts_by") else "waits until its change date"
        return f"{name}: non-production use{where}. Production use needs the licensor's grant or {until}."

    def lic_files(self, l):
        """"147 MIT, 28 BUSL-1.1 and 4 AGPL-3.0-only of 179 source files"."""
        if not l:
            return ""
        parts = [f'{f["count"]:,} {f["id"]}' for f in l.get("files") or []]
        if l.get("untagged"):
            parts.append(f'{l["untagged"]:,} untagged')
        if not parts:
            return ""
        text = parts[0] if len(parts) == 1 else ", ".join(parts[:-1]) + " and " + parts[-1]
        return f'{text} of {l.get("total", 0):,} source file{"" if l.get("total") == 1 else "s"}'

    def lic_row(self, slug, d):
        """Contract pages: the license row near the top, with the license text and, for a
        business license, the one-line note and its parameters."""
        l = d.get("license") or self.lic(slug)
        if not l:
            return ""
        text = l.get("text")
        src = (d.get("ethereum") or {}).get("source_url")
        link = (f'<a href="{e(text)}">License text</a>' if text else
                f'<a href="{e(src)}">Source on Sourcify</a>' if src else "")
        core = f'<span class="faint sm">in <code>{e(l.get("file") or "")}</code></span>' if l.get("file") else ""
        note = self.lic_note(l)
        kv = [(k, l.get(f)) for k, f in [("Licensor", "licensor"), ("Change date", "change_date"), ("Change license", "change_license"),
                                         ("Production use before then", "grant"), ("Repository license", "repository")] if l.get(f)]
        dl = ("<dl class=\"lickv\">" + "".join(f"<div><dt>{e(k)}</dt><dd>{inline(v)}</dd></div>" for k, v in kv) + "</dl>") if kv else ""
        files = self.lic_files(l)
        foot = " ".join(x for x in [f"Source files: {e(files)}." if files else "", inline(l["note"]) if l.get("note") else "",
                                     "Nothing about the license is enforced on-chain."] if x)
        return (f'<div class="licrow{" biz" if self.lic_restricted(l) else ""}" id="license"><div class="lr-h"><span class="lr-k">License</span>{self.lic_badge(l)}{core}'
                f'<span class="lr-l">{link}</span></div>'
                + (f'<p class="lr-note">{e(note)}</p>' if note else "") + dl + f'<p class="faint sm lr-f">{foot}</p></div>')

    def license_table(self, slugs, caption):
        """Business-licensed contracts among `slugs`: contract, license, licensor, change date, production use, text."""
        rows = []
        for slug in slugs:
            l = self.lic(slug)
            if not (l and l.get("business")):
                continue
            d = self.contracts.get(slug) or {}
            name = METAMORPHO.get(slug) or d.get("name") or slug
            src = f'<a href="{e(l["text"])}">LICENSE</a>' if l.get("text") else "none"
            status = (f'converted to {e(l.get("change_license") or "its change license")}' if self.lic_converted(l)
                      else "licensor's grant" + (f', or from {e(l["converts_by"])}' if l.get("converts_by") else ""))
            rows.append(f'<tr><td class="cname"><div class="cn">{self.logo(slug, d.get("protocol") or name)}<div><a href="/contracts/{e(slug)}/#license">{e(name)}</a>'
                        f'<span class="proto">{e(d.get("protocol") or "")}</span></div></div></td>'
                        f'<td data-label="License">{self.lic_badge(l, short=True)}</td><td data-label="Licensor">{e(l.get("licensor") or "not given")}</td>'
                        f'<td data-label="Change date" class="wide lo-md">{inline(l.get("change_date") or "not given")}</td>'
                        f'<td data-label="Change license" class="lo-md">{e(l.get("change_license") or "not named")}</td>'
                        f'<td data-label="Production use">{status}</td>'
                        f'<td data-label="Source">{src}</td></tr>')
        if not rows:
            return ""
        return (f'<div class="table rtable lictable"><table><caption class="sr">{e(caption)}</caption><thead><tr><th scope="col">Contract</th><th scope="col">License</th>'
                '<th scope="col">Licensor</th><th scope="col" class="lo-md">Change date</th><th scope="col" class="lo-md">Change license</th><th scope="col">Production use</th>'
                f'<th scope="col">Source</th></tr></thead><tbody>{"".join(rows)}</tbody></table></div>')

    def noop_fn(self, slug):
        """The read an "Accept protocol" action calls: owner() when the ABI has it, else the first
        view function without inputs (Solidity signature), else None."""
        abi = (self.contracts.get(slug) or {}).get("abi") or []
        views = [i for i in abi if i.get("type") == "function" and not i.get("inputs") and i.get("stateMutability") in ("view", "pure")]
        own = next((i for i in views if i.get("name") == "owner"), None)
        pick = own or (sorted(views, key=lambda i: i["name"])[0] if views else None)
        return f'{pick["name"]}()' if pick else None

    def has_owner(self, slug):
        return self.noop_fn(slug) == "owner()"

    def protocol_list(self):
        """Live, attested protocols: contracts with status deployed and a deployment on the site's
        network, grouped by catalog protocol. [{key, name, about, slugs}], governed ones first."""
        if getattr(self, "_plist", None) is not None:
            return self._plist
        groups = {}
        for s in self.index["contracts"]:
            if s.get("status") != "deployed" or not self.deployment(s["slug"]):
                continue
            groups.setdefault(s.get("protocol") or s.get("name"), []).append(s["slug"])
        about = {p["name"]: p.get("about") for p in self.index.get("protocols") or []}
        out = [{"key": re.sub(r"[^a-z0-9]+", "-", n.lower()).strip("-"), "name": n, "about": about.get(n), "slugs": ss} for n, ss in groups.items()]
        self._plist = sorted(out, key=lambda p: (not any(s in GOVERNED for s in p["slugs"]), -len(p["slugs"]), p["name"].lower()))
        return self._plist

    def protocol_cfg(self):
        """What the proposal builder and the directory read per protocol."""
        out = []
        for p in self.protocol_list():
            cs = []
            for slug in p["slugs"]:
                dep = self.deployment(slug)
                if not (dep and dep["evm"]):
                    continue
                cs.append({"slug": slug, "name": self.display_name(slug), "evm": dep["evm"], "noop": self.noop_fn(slug), "owner": self.has_owner(slug)})
            biz = [(slug, self.lic(slug)) for slug in p["slugs"] if self.lic_restricted(self.lic(slug))]
            lic = None
            if biz:
                slug, l = biz[0]
                lic = {"slug": slug, "name": self.display_name(slug), "spdx": l.get("spdx"), "licensor": l.get("licensor"),
                       "converts_by": l.get("converts_by"), "note": self.lic_note(l)}
            fees = [{"slug": s, "name": self.display_name(s), "evm": c["evm"], "fn": FEE_RECIPIENT[s][0], "what": FEE_RECIPIENT[s][1]}
                    for s in p["slugs"] if s in FEE_RECIPIENT for c in cs if c["slug"] == s]
            out.append({"key": p["key"], "name": p["name"], "contracts": cs, "license": lic, "fees": fees})
        return out

    def splits_cfg(self):
        """0xSplits v2 on the site's network (registry state), or None: a fee recipient can be a split only once it is deployed."""
        f = self.deployment("splits-pull-factory")
        return {"factory": f["evm"]} if f and f["evm"] else None

    def protocols_page(self):
        """/protocols/: the live, attested protocols, with verification, contracts, license, owner (read
        live) and the governance proposals that target their contracts (ProposalCreated logs, live)."""
        plist = self.protocol_list()
        if not plist:
            return
        net = self.network(self.index.get("network"))["name"]
        gov = self.gov_ready()
        cards = []
        n_contracts = sum(len(p["slugs"]) for p in plist)
        for p in plist:
            rows, att, runs_ok, runs, full = [], 0, 0, 0, 0
            for slug in p["slugs"]:
                d = self.contracts.get(slug) or {}
                att += len(d.get("attestations") or [])
                rs = (d.get("tests") or {}).get("diff_runs") or []
                runs += len(rs)
                runs_ok += sum(1 for r in rs if r.get("match") is True)
                full += 1 if (d.get("ethereum") or {}).get("sourcify") == "full" else 0
                dep = self.deployment(slug)
                integ = ' <span class="badge integration sm" title="' + e(INTEGRATION_TEXT) + '">integration</span>' if d.get("integration") else ""
                owner = (f'<span data-owner="{e(slug)}" class="faint">reading owner()</span>' if self.has_owner(slug) and gov
                         else '<span class="faint">owner() not read</span>' if self.has_owner(slug) else '<span class="faint">no owner</span>')
                rows.append(f'<tr><td class="cname"><div class="cn">{self.logo(slug, p["name"])}<div><a href="/contracts/{e(slug)}/">{e(self.display_name(slug))}</a>{integ}'
                            f'<span class="proto">{inline(cap(d.get("description") or ""))}</span></div></div></td>'
                            f'<td data-label="License">{self.lic_badge(self.lic(slug))}</td>'
                            f'<td data-label="Owner">{owner}</td>'
                            f'<td data-label="Starknet">{addr(dep["sn"] if dep else None, "Starknet address")}</td></tr>')
            k = len(p["slugs"])
            ver = [f'{k} contract{"" if k == 1 else "s"} rebuilt from Sourcify and attested on-chain ({att} attestation{"" if att == 1 else "s"})']
            if full:
                ver.append(f'Sourcify full match: {full} of {k}')
            if runs:
                ver.append(f'revm: {runs_ok} of {runs} calls match')
            lics = [(s, self.lic(s)) for s in p["slugs"]]
            biz = [(s, l) for s, l in lics if l and l.get("business")]
            labels = sorted({self.lic_label(l) for _, l in lics})
            lic_dd = " ".join(self.lic_badge(l) for l in ({self.lic_label(l): l for _, l in lics}).values())
            for s, l in biz:
                lic_dd += (f'<p class="lr-note sm"><a href="/contracts/{e(s)}/#license">{e(self.display_name(s))}</a>: {e(self.lic_note(l))}'
                           + (f' Licensor: {e(l["licensor"].rstrip("."))}.' if l.get("licensor") else "") + '</p>')
            plan = f'{GOV_PATH}#/new?protocol={e(p["key"])}'
            about = f'<p class="pabout"><span class="pk">On Ethereum</span>{inline(p["about"])}</p>' if p.get("about") else ""
            props = (f'<div class="pprops" data-proposals="{e(p["key"])}"><p class="faint sm">Reading proposals from the Governor\'s ProposalCreated logs.</p></div>' if gov
                     else '<p class="faint sm">Governance is not deployed on this network.</p>')
            cards.append(f"""<section class="pcard" id="p-{e(p["key"])}" aria-labelledby="p-{e(p["key"])}-h">
<div class="ph">{self.logo(p["slugs"][0], p["name"], "lg")}<h2 id="p-{e(p["key"])}-h">{e(p["name"])}</h2>
<div class="ph-acts">{share_btn(f"/protocols/#p-{p['key']}", f"{p['name']} on Starknet - hyperdrive", p["name"])}{f'<a class="btn primary sm" href="{plan}">Propose a plan</a>' if gov else ""}</div></div>
{about}
<dl class="pfacts">
<div><dt>Verification</dt><dd>{e("; ".join(ver))}.</dd></div>
<div><dt>License</dt><dd>{lic_dd}</dd></div>
<div><dt>Owner</dt><dd>{f'<span data-owner-sum="{e(p["key"])}">' + ("reading owner()" if gov else "") + '</span>' if any(self.has_owner(s) for s in p["slugs"]) else "No contract here has an owner."}</dd></div>
<div><dt>Proposals</dt><dd>{props}</dd></div>
</dl>
<div class="table rtable ptable"><table><caption class="sr">{e(p["name"])} contracts</caption><thead><tr><th scope="col">Contract</th><th scope="col">License</th><th scope="col">Owner</th><th scope="col">Starknet</th></tr></thead>
<tbody>{"".join(rows)}</tbody></table></div>
</section>""")
        cfg = None
        if gov:
            netc = self.app_network()
            g = self.gov_cfg()["gov"]
            cfg = {"network": {k: netc.get(k) for k in ["key", "name", "chain_id", "rpc", "explorer", "registry", "value_token", "dev"]},
                   "gov": {"governor": g["governor"], "timelock": g["timelock"]},
                   "protocols": [{"key": p["key"], "contracts": [{"slug": c["slug"], "evm": c["evm"], "owner": c["owner"]} for c in p["contracts"]]} for p in self.protocol_cfg()]}
        cfg_json = json.dumps(cfg, separators=(",", ":")).replace("</", "<\\/") if cfg else ""
        toc = "".join(f'<a href="#p-{e(p["key"])}">{e(p["name"])}</a>' for p in plist)
        body = f"""
<div class="wrap">
<section class="block narrow" style="padding-top:56px;padding-bottom:16px">
<p class="kicker">Registry</p>
<h1>Protocols on {e(net)}</h1>
<p class="lead">{len(plist)} Ethereum protocols, {n_contracts} contracts, each rebuilt from its verified Sourcify source and attested on-chain. Contracts with an owner belong to the STRK holders' timelock; the owner column is read live. STRK holders govern each protocol together and can delegate any piece it needs (frontends, liquidity, risk, ops or fees) through proposals.</p>
{self.registry_tabs("protocols")}
<div class="actions" style="margin-top:20px"><a class="btn primary" href="/teams/">Contribute or propose</a>{f'<a class="btn" href="{GOV_PATH}#/proposals">Proposals</a>' if gov else ""}</div>
<nav class="ptoc" aria-label="Protocols">{toc}</nav>
</section>
<div class="plist">{"".join(cards)}</div>
{f'<script type="application/json" id="hd-protocols">{cfg_json}</script>' if cfg else ""}
</div>"""
        proto_desc = (f"{len(plist)} Ethereum protocols ({n_contracts} contracts) rebuilt from Sourcify and attested on {net}. "
                      "Live owner(), licenses, and governance proposals.")
        proto_og = self.og.add(
            "protocols", "Registry", f"{len(plist)} Ethereum Protocols on {net}",
            f"{n_contracts} verified contracts rebuilt from Sourcify, with live owner(), licenses, and governance proposals.",
            badge_text=f"{len(plist)} protocols",
            footer="Ethereum Solidity -> Native Starknet",
        )
        self.page("/protocols/", f"Ethereum Protocols Live on {net}", proto_desc,
                  body, "/contracts/", f'<script type="module" src="/x/apps.js?v={self.v}"></script>\n' if cfg else "",
                  og_image=proto_og, og_alt=f"{len(plist)} Ethereum protocols live and attested on {net}",
                  jsonld=[self.ld_breadcrumbs([("Home", "/"), ("Registry", "/contracts/"), ("Protocols", "/protocols/")])])

    def teams(self):
        """/teams/: for the original teams and independent builders: how to propose a plan for a protocol."""
        plist = self.protocol_list()
        if not plist:
            return
        net = self.network(self.index.get("network"))["name"]
        gov = self.gov_ready()
        slugs = [s for p in plist for s in p["slugs"]]
        new = f"{GOV_PATH}#/new"
        from urllib.parse import quote
        issue = f"{GITHUB}/issues/new?title=" + quote("Plan: <protocol>")
        splits = self.splits_cfg()
        actions = [
            ("Accept protocol", "The timelock calls a read function (<code>owner()</code>, else another view without arguments) on one of the protocol's contracts. It changes nothing and records the contract in the proposal's targets, which links the proposal to the protocol here and on /protocols/. The terms go in the description."),
            ("Set fee recipient", "<code>setFeeRecipient</code> (Morpho Blue, MetaMorpho) or <code>setProtocolFeeController</code> (Uniswap v4 PoolManager) to a plain address. "
             + ("A 0xSplits v2 split can be the recipient: create it at PullSplitFactory first." if splits else
                f"A revenue share through a 0xSplits v2 split needs 0xSplits deployed on {e(net)}; it is a catalog candidate and is not deployed yet.")),
            ("Create a TokenStream", "Pays a recipient from the treasury per second: the token's <code>approve</code>, then <code>TokenStreams.create</code>. A later proposal can cancel it."),
            ("Transfer, custom call", "A one-off payment from the treasury, or any call the timelock can make."),
        ]
        act_rows = "".join(f'<tr><td class="pri">{e(t)}</td><td class="wide" data-label="On-chain">{d}</td></tr>' for t, d in actions)
        lic_tab = self.license_table(slugs, "Business-licensed contracts")
        gov_tabs = (f'<nav class="xtabs" aria-label="Governance views">'
                    f'<a href="{GOV_PATH}">Proposals and voting</a>'
                    f'<a href="/teams/" aria-current="page">For builders and teams</a></nav>') if gov else ""
        body = f"""
<div class="wrap guide">
<section class="block narrow" style="padding-top:56px;padding-bottom:8px">
<p class="kicker">Governance</p>
<h1>Build and govern protocols on Starknet</h1>
<p class="lead">{len(slugs)} contracts of {len(plist)} Ethereum protocols are live on {e(net)}, rebuilt from their verified sources and attested. A protocol does not need a single operator: STRK holders govern each deployment together, and any team or builder can propose to take on any piece it needs (frontends, liquidity, risk curation, ops or full stewardship) until the protocol runs itself.</p>
{gov_tabs}
<div class="actions" style="margin-top:20px"><a class="btn primary" href="/protocols/">Browse protocols</a>{f'<a class="btn" href="{new}">Write a proposal</a>' if gov else ""}<a class="btn" href="{GITHUB}/issues">GitHub issues</a></div>
</section>
<section class="block narrow prose" style="padding-top:8px">
<h2 id="status">Status of the ports</h2>
<ul>
<li><strong>Compiled and checked.</strong> Each contract is its Ethereum source from Sourcify, compiled by hyperdrive, diff-tested against revm and attested on-chain. See the <a href="/how-it-works/">trust model</a>.</li>
<li><strong>Owned by STRK holders.</strong> Contracts with an owner are assigned to GovTimelock, and the fees they can charge go to the treasury. Changing either takes a passed proposal.{f' <a href="{GOV_PATH}#/controls">What governance controls</a>.' if gov else ""}</li>
<li><strong>Empty state.</strong> Each deployment starts with empty storage: no balances, positions or settings come from Ethereum.</li>
</ul>
<h2 id="steps">Steps</h2>
<ol>
<li><strong>Pick a protocol.</strong> The <a href="/protocols/">protocol directory</a> lists each one's contracts, owner, license and the proposals that already target it.</li>
<li><strong>Get voting power.</strong> Proposing needs the Governor's proposal threshold in delegated vSTRK.{f' <a href="{GOV_PATH}#/delegate">Lock STRK and delegate</a>.' if gov else ""}</li>
<li><strong>Write the proposal.</strong> "Propose a plan" on a protocol opens the builder with its contracts and an outline for the terms. Bundle the actions you need in one proposal.</li>
<li><strong>Discuss it.</strong> Open a <a href="{issue}">GitHub issue</a> titled with the protocol, link the proposal, answer questions.</li>
<li><strong>Vote and execute.</strong> Voting opens after the voting delay and lasts the voting period; a passed proposal is queued and runs through the timelock after its delay.{f' The <a href="{GOV_PATH}">governance page</a> shows the current values.' if gov else ""}</li>
</ol>
<h2 id="actions">Actions in a proposal</h2>
<div class="table rtable"><table><caption class="sr">Proposal actions</caption><thead><tr><th scope="col">Action</th><th scope="col">On-chain</th></tr></thead><tbody>{act_rows}</tbody></table></div>
<p>The description is free text: who you are, what you will run or build, the revenue share, the streams you ask for, the timeline. Several teams may propose for the same protocol, competing or complementary; each proposal is voted on its own.</p>
<h2 id="licenses">Licenses</h2>
<p>Each port keeps the license of its source; every contract page shows it with a link to the text. Nothing is enforced on-chain. A business license (BUSL-1.1, LZBL-1.2) allows non-production use: {e(net)} is a testnet. A team proposing to run a business-licensed protocol on mainnet needs the licensor's permission until the change date. For the original team that is its own license: it is the licensor.</p>
</section>
<section class="block">{lic_tab}</section>
</div>"""
        teams_desc = (f"Propose a governance plan to run, grow, or monetize verified Ethereum protocols on {net}. "
                      "Open to original teams and independent builders; vSTRK holders vote.")
        teams_og = self.og.add(
            "teams", "For teams & builders", "Run an Ethereum Protocol on Starknet",
            f"Propose a governance plan for any of {len(plist)} verified Ethereum protocols on {net}. vSTRK holders vote.",
            badge_text="Governance",
            footer="Unmodified Solidity. Owned by STRK holders.",
        )
        teams_crumbs = [("Home", "/"), ("Governance", GOV_PATH), ("For teams", "/teams/")] if gov else [("Home", "/"), ("For teams", "/teams/")]
        self.page("/teams/", "Run an Ethereum Protocol on Starknet", teams_desc,
                  body, GOV_PATH if gov else "",
                  og_image=teams_og, og_alt=f"Run an Ethereum protocol on {net} through vSTRK governance",
                  jsonld=[self.ld_breadcrumbs(teams_crumbs)])

    def licenses_section(self):
        """/how-it-works/#licenses: how the site reads licenses, and the business-licensed contracts."""
        slugs = [s["slug"] for s in self.index["contracts"]]
        tab = self.license_table(slugs, "Business-licensed contracts in the registry")
        return f"""<section class="block" id="licenses">
<h2>Licenses</h2>
<div class="prose" style="max-width:720px">
<p>Each contract page shows the license of the file that defines the deployed contract, read from its SPDX tag in the verified Sourcify source, and the count per license over all its source files (<code>hdreg site</code>). For a business license the page adds the licensor, change date and change license from the project's LICENSE file. Nothing about a license is enforced on-chain.</p>
<p>A business license (Business Source License 1.1, LayerZero Business License 1.2) allows copying, changes and non-production use; Sepolia is a testnet. Production use needs the licensor's grant until the change date, when the code converts to the change license.</p>
</div>
{tab}
</section>"""

    def start(self):
        """/start/: the guide for someone new to Starknet, testnets and these apps."""
        net = self.app_network()
        name = net["name"] if net else "Starknet Sepolia"
        apps = [(p, t, sub) for _, p, t, sub, _, _, _ in self.APP_CARDS if p in self.pages] if net else []
        lc = lambda t: t if t[1:2].isupper() else t[:1].lower() + t[1:]
        app_lis = "".join(f'<li><a href="{p}">{e(t)}</a>: {e(lc(sub))}.</li>' for p, t, sub in apps)
        tusd = bool(self.faucets())
        swap = "/apps/uniswap/" if self.deployment(UNISWAP["poolManager"]) else "/apps/"
        problems = [
            ("The wallet says the balance is too low, or the fee cannot be paid", f'Your account needs Sepolia STRK for the network fee. Get it from the <a href="{STRK_FAUCET}" rel="noopener">Starknet faucet</a>, then send the transaction again.'),
            ("The account is not deployed", "A new Starknet account becomes a contract with its first transaction. The wallet deploys it as part of that transaction, which needs a little Sepolia STRK for the fee."),
            ("The wallet is on another network", "Switch the wallet to Starknet Sepolia (in Ready and Braavos: the network menu of the extension), then reload the page."),
            ("Connect wallet shows no wallet", "No Starknet extension was found. Install Ready or Braavos and reload, or use Cartridge Controller, which signs with a passkey and needs no extension."),
            ("The RPC did not answer", "The page reads Starknet through public RPC endpoints, which sometimes time out. Nothing was sent; try again in a few seconds."),
            ("A buyer cannot pay me in STRK", "Contracts can send native STRK to your account only after you enable it once: the wallet menu at the top right of an app has Enable receiving from contracts (one transaction)."),
        ]
        faq = "".join(f'<details class="rawd"><summary>{e(q)}</summary><p>{a}</p></details>' for q, a in problems)
        body = f"""
<div class="wrap guide">
<section class="block narrow" style="padding-top:56px;padding-bottom:8px">
<p class="kicker">Guide for new users</p>
<h1>Using the apps on {e(name)}</h1>
<p class="lead">The apps on this site are Ethereum protocols (Uniswap v4, Morpho, ENS, Seaport) compiled to Starknet by hyperdrive, plus a governance app. They run on {e(name)}, a test network: the tokens are free and have no value.</p>
<div class="actions"><a class="btn primary" href="#steps">First steps</a><a class="btn" href="/glossary/">Glossary</a><a class="btn" href="/apps/">All apps</a></div>
</section>

<section class="block narrow prose" style="padding-top:8px">
<h2 id="what">This site</h2>
<p>hyperdrive is a compiler: it turns an Ethereum contract's Solidity source into a Starknet contract. The <a href="/contracts/">registry</a> lists {len(self.index["contracts"])} Ethereum contracts and their Starknet builds. The <a href="/apps/">apps</a> are the protocols' usual web pages (ethers.js code) talking to those Starknet contracts through your Starknet wallet.</p>
<h2 id="safe">Safety</h2>
<ul>
<li><strong>No real money.</strong> Everything here runs on a testnet. STRK on Sepolia and tUSD have no value; a mistake costs nothing.</li>
<li><strong>Your keys stay in your wallet.</strong> The site never asks for a recovery phrase or a private key. Every transaction opens in your wallet first, where you approve or decline it.</li>
<li><strong>Testnet only.</strong> These contracts are test deployments. Do not send mainnet funds to their addresses.</li>
<li><strong>Checkable.</strong> The source is open (MIT or Apache-2.0). Each contract page lists how its build differs from Ethereum and how to rebuild it; see the <a href="/how-it-works/">trust model</a>.</li>
</ul>
<h2 id="testnet">Testnets</h2>
<p>A testnet is a separate copy of a blockchain for trying things out. {e(name)} works like Starknet mainnet, but its tokens come free from faucets. Balances do not move between networks: Ethereum and mainnet balances do not appear here, and the contracts here started empty.</p>
<h2 id="tokens">STRK and tUSD</h2>
<ul>
<li><strong>STRK</strong> is Starknet's own token. Your account pays each transaction's network fee in STRK, and contracts see STRK as native value (what Ethereum code calls ETH or msg.value). Get Sepolia STRK from the <a href="{STRK_FAUCET}" rel="noopener">Starknet faucet</a>.</li>
{'<li><strong>tUSD</strong> (hyperdrive Test USD) is a test stablecoin counted as 1 USD. The faucet card at the top of the Uniswap and Morpho apps gives 1,000 tUSD per account per day.</li>' if tusd else ''}
</ul>
<h2 id="steps">First steps</h2>
<ol>
<li><strong>Get a Starknet wallet.</strong> Ready or Braavos are browser extensions. Cartridge Controller needs no extension: it signs with a passkey in a window.</li>
<li><strong>Get Sepolia STRK.</strong> Copy your Starknet address from the wallet and paste it into the <a href="{STRK_FAUCET}" rel="noopener">Starknet faucet</a>.</li>
<li><strong>Connect.</strong> Open an app and press Connect wallet at the top right. Reading needs no wallet; sending does.</li>
{'<li><strong>Claim tUSD.</strong> Press Get test tUSD on the faucet card of the app (one transaction).</li>' if tusd else ''}
<li><strong>Try something.</strong> <a href="{swap}">Swap</a> tUSD for STRK, register a .eth name, supply tUSD to a Morpho vault, or vote on a proposal.</li>
</ol>
<h2 id="tx">Transactions</h2>
<p>Your wallet opens with the calls the app wants to make and the fee in STRK. After you approve, a notice at the bottom right counts the seconds until the transaction is in a block and links to it on Voyager, the Starknet block explorer. When it succeeds, the notice says what changed and suggests a next step. If it fails, it says why and how to fix it.</p>
{('<h2 id="apps">The apps</h2><ul>' + app_lis + '</ul>') if app_lis else ''}
<h2 id="problems">Common problems</h2>
<div class="faq">{faq}</div>
<h2 id="words">Terms</h2>
<p>Each app marks protocol terms (LLTV, health factor, slippage, quorum and more) with a ? button that explains them in one or two sentences. All of them are on the <a href="/glossary/">glossary</a> page.</p>
</section>
</div>"""
        start_desc = (f"First-time guide to hyperdrive apps on {name}: connect a Starknet wallet, "
                      "get free test STRK and tUSD, send your first transaction, and fix common issues.")
        start_og = self.og.add(
            "start", "Guide for new users", f"Getting Started on {name}",
            "Connect Ready, Braavos, or Cartridge Controller, claim free test STRK and tUSD, and try live Ethereum apps.",
            badge_text="Guide",
            footer="Ethereum Solidity -> Native Starknet",
        )
        faq_ld = {
            "@context": "https://schema.org",
            "@type": "FAQPage",
            "mainEntity": [
                {
                    "@type": "Question",
                    "name": q,
                    "acceptedAnswer": {
                        "@type": "Answer",
                        "text": re.sub(r"<[^>]+>", "", a),
                    },
                }
                for q, a in problems
            ],
        }
        self.page("/start/", f"Getting Started on {name}", start_desc, body,
                  og_image=start_og, og_alt=f"Getting started with hyperdrive Ethereum apps on {name}",
                  jsonld=[self.ld_breadcrumbs([("Home", "/"), ("Guide for new users", "/start/")]), faq_ld])

    def glossary_page(self):
        """/glossary/: every term the apps explain with a ? popover (glossary.json)."""
        groups = {}
        for key, t in self.glossary.items():
            groups.setdefault(t["group"], []).append((key, t))
        toc = "".join(f'<a href="#g-{e(g.lower().replace(" ", "-"))}">{e(g)}</a>' for g in groups)
        secs = []
        for g, items in groups.items():
            rows = "".join(f'<div id="{e(k)}"><dt>{e(t["term"])}</dt><dd><p>{inline(t["short"])}</p>'
                           + (f'<p>{inline(t["long"])}</p>' if t.get("long") else "") + '</dd></div>' for k, t in items)
            secs.append(f'<h2 id="g-{e(g.lower().replace(" ", "-"))}">{e(g)}</h2><dl class="gloss">{rows}</dl>')
        body = f"""
<div class="wrap guide">
<section class="block narrow" style="padding-top:56px">
<h1>Glossary</h1>
<p class="lead">The terms the apps use, in one or two sentences each. New to all of this? Start with the <a href="/start/">guide for new users</a>.</p>
<nav class="toc" aria-label="Sections">{toc}</nav>
</section>
<section class="block narrow">{"".join(secs)}</section>
</div>"""
        gloss_desc = ("Plain-language definitions for hyperdrive apps on Starknet: "
                      "testnet, STRK, tUSD, LLTV, health factor, slippage, tick range, vSTRK, quorum, and timelock.")
        gloss_og = self.og.add(
            "glossary", "Reference", "DeFi, Starknet & Governance Glossary",
            f"Plain-language definitions for {len(self.glossary)} terms used across Uniswap v4, Morpho, ENS, Seaport, and governance.",
            badge_text=f"{len(self.glossary)} terms",
            footer="Ethereum Solidity -> Native Starknet",
        )
        self.page("/glossary/", "DeFi, Starknet & Governance Glossary", gloss_desc, body,
                  og_image=gloss_og, og_alt="Plain-language DeFi, Starknet, and governance glossary for hyperdrive",
                  jsonld=[self.ld_breadcrumbs([("Home", "/"), ("Glossary", "/glossary/")])])

    def port_page(self):
        """/port/: paste an Etherscan link or Ethereum address, check, compile and deploy from a Starknet wallet."""
        net = self.app_network()
        if not net:
            return
        cfg = {
            "network": {k: net.get(k) for k in ["key", "name", "chain_id", "rpc", "explorer", "registry", "value_token", "dev"]},
        }
        cfg_json = json.dumps(cfg, separators=(",", ":")).replace("</", "<\\/")
        body = f"""<div class="wrap">
<section class="block narrow" style="padding-top:56px;padding-bottom:16px">
<p class="kicker">Browser porter · {e(net["name"])}</p>
<h1>Port any Ethereum contract to Starknet</h1>
<p class="lead">Paste an Etherscan link or Ethereum address. hyperdrive fetches the verified Solidity from Sourcify, reports every EVM difference, compiles it to Starknet classes, and opens your Starknet wallet to declare and deploy.</p>
</section>
<section class="block" style="padding-top:8px">
<div id="port-app"><noscript><p class="muted">Porting and deploying from the browser requires JavaScript.</p></noscript></div>
</section>
<script type="application/json" id="hd-port">{cfg_json}</script>
</div>"""
        port_desc = (f"Paste any Etherscan link or Ethereum address to check, compile with hyperdrive, "
                     f"and deploy directly to {net['name']} from your Starknet wallet.")
        port_og = self.og.add(
            "port", "Browser porter", "Port Any Ethereum Contract to Starknet",
            "Paste an Etherscan link. Check EVM differences, compile to Cairo, and deploy from your Starknet wallet.",
            badge_text=net["name"],
            footer="Sourcify -> hyperdrive -> Starknet wallet",
        )
        scripts = f'<script type="module" src="/x/port.js?v={self.v}"></script>\n'
        self.page("/port/", "Port Any Ethereum Contract to Starknet", port_desc, body, "/developers/", scripts,
                  og_image=port_og, og_alt="Port any verified Ethereum contract to Starknet from the browser with hyperdrive",
                  jsonld=[self.ld_breadcrumbs([("Home", "/"), ("Port a contract", "/port/")]),
                          {"@context": "https://schema.org", "@type": "WebApplication",
                           "name": "hyperdrive Browser Porter", "url": self.base + "/port/",
                           "applicationCategory": "DeveloperApplication", "operatingSystem": "Web",
                           "description": port_desc}])

    def not_found(self):
        body = """<div class="wrap big404"><h1>404</h1><p>This page is not in the registry. The contract may have been renamed.</p>
<div class="actions"><a class="btn primary" href="/contracts/">Browse contracts</a><a class="btn" href="/">Home</a></div></div>"""
        self.page("/404.html", "Not found", "Page not found.", body, robots="noindex, follow")

    def write_llms_txt(self):
        """Write dist/llms.txt summarizing hyperdrive, live apps, registry, governance, and CLI."""
        net = self.network(self.index.get("network"))["name"]
        cs = self.index["contracts"]
        deployed = [c for c in cs if c.get("status") == "deployed"]
        thm = theorem_count()
        built = set(self.pages)
        lines = [
            "# hyperdrive",
            "",
            f"> hyperdrive compiles unmodified Ethereum Solidity contracts to native Starknet Cairo contract classes, "
            f"proved in Lean 4 ({f'{thm:,} theorems, zero sorry' if thm else 'zero sorry'}) and differential-tested against revm. "
            f"Live deployments on {net} run on native STRK and belong to STRK holders via an on-chain vSTRK timelock.",
            "",
            "## Live Apps",
            "",
            f"- [All live apps]({self.base}/apps/): Ethereum protocols running unmodified on {net} over an EIP-1193 provider.",
        ]
        for _, path, title, sub, verb, _, _ in self.APP_CARDS:
            if path in built:
                lines.append(f"- [{title}]({self.base}{path}): {sub}. {verb}")
        lines += [
            "",
            "## Registry & Verification",
            "",
            f"- [Contract registry]({self.base}/contracts/): {len(cs)} Ethereum contracts ({len(deployed)} deployed on {net}) with check diagnostics, revm diff tests, L2 gas, and reproducible build commands.",
        ]
        if "/protocols/" in built:
            lines.append(f"- [Protocols directory]({self.base}/protocols/): {len(self.protocol_list())} live, attested Ethereum protocols with live owner(), licenses, and governance proposals.")
        if "/teams/" in built:
            lines.append(f"- [For teams and builders]({self.base}/teams/): How original protocol teams or independent builders can propose a governance plan to run and grow a protocol.")
        lines += [
            f"- [Trust model]({self.base}/how-it-works/): Reproducible Sourcify builds, Lean 4 proofs, revm differential tests, assumptions, diagnostic codes, and licenses.",
            "",
            "## Developers & CLI",
            "",
            f"- [Developer workflow]({self.base}/developers/): Install CLI (`{INSTALL}`), `hyperdrive init`, `check`, `test`, `bench`, `deploy`, `verify`, `prove`, and EIP-1193 provider reference.",
            f"- [GitHub repository]({GITHUB}): Open source (MIT or Apache-2.0).",
            f"- [Guide]({DOCS}/guide.md) | [Proofs]({DOCS}/proofs.md) | [Costs]({DOCS}/costs.md) | [Diagnostics]({DOCS}/diagnostics.md)",
            "",
            "## Guides",
            "",
            f"- [Getting started]({self.base}/start/): First-time user guide for wallets, Sepolia STRK, test tUSD, transactions, and common issues.",
            f"- [Glossary]({self.base}/glossary/): Plain-language definitions of {len(self.glossary)} DeFi, Starknet, and governance terms.",
        ]
        if deployed:
            lines += ["", f"## Deployed Contracts ({len(deployed)})", ""]
            for c in self.ordered(deployed):
                cname = METAMORPHO.get(c["slug"]) or c["name"]
                proto = c.get("protocol") or ""
                prefix = f"{proto} - " if proto else ""
                lines.append(f"- [{prefix}{cname}]({self.base}/contracts/{c['slug']}/): {c.get('kind') or 'contract'}, {STATUS_TEXT.get(c.get('status'), c.get('status'))}.")
        (self.out / "llms.txt").write_text("\n".join(lines) + "\n")

    def finish(self):
        for name in ["style.css", "site.js", "og.png", "favicon-32.png", "apple-touch-icon.png", "install.sh"]:
            shutil.copy2(HERE / "static" / name, self.out / name)
        # The explorer bundle (registry/site/js, `npm run bundle`). The dev
        # signer only with --dev-signer: it must never reach production.
        shutil.copytree(HERE / "static" / "x", self.out / "x")
        (self.out / "logos").mkdir()
        for lg in self.logos.values():
            for size in (96, 192):
                shutil.copy2(HERE / "static" / "logos" / f'{lg["id"]}-{size}.webp', self.out / "logos")
        if self.dev_signer:
            shutil.copy2(HERE / "static" / "devsigner.js", self.out / "devsigner.js")
        # The header search's index: apps first (site.js ranks rows with a
        # url "u" above contracts), then every contract.
        rows = []
        if self.app_network():
            built = {p for p in self.pages}
            for key, path, title, sub, verb, logo, _ in self.APP_CARDS:
                if path in built:
                    rows.append({"u": path, "n": title, "p": f"App: {sub}", "q": f"{verb} {key} app".lower(),
                                 "l": "/favicon.svg" if logo == "hyperdrive" else self.logo_src(logo)})
        for s in self.index["contracts"]:
            d = self.contracts.get(s["slug"]) or {}
            sn = d.get("starknet") or s.get("starknet") or {}
            rows.append({"s": s["slug"], "n": METAMORPHO.get(s["slug"]) or s.get("name"),
                         "p": s.get("protocol") + (f", built from {s.get('name')}" if s["slug"] in METAMORPHO else "") if s.get("protocol") else s.get("protocol"),
                         "q": (s.get("name") or "").lower(), "k": s.get("kind"), "st": s.get("status"),
                         "e": (s.get("ethereum") or {}).get("address"), "sn": sn.get("address"), "a": sn.get("alias"),
                         "l": self.logo_src(s["slug"])})
        (self.out / "search.json").write_text(json.dumps(rows, separators=(",", ":")))
        shutil.copy2(REPO / "assets" / "logo.svg", self.out / "favicon.svg")
        day = (self.index.get("generated_at") or "")[:10]
        urls = "".join(f"<url><loc>{e(self.base + p)}</loc>{f'<lastmod>{day}</lastmod>' if day else ''}</url>" for p in self.pages)
        (self.out / "sitemap.xml").write_text(
            f'<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">{urls}</urlset>\n')
        (self.out / "robots.txt").write_text(f"User-agent: *\nAllow: /\nSitemap: {self.base}/sitemap.xml\n")
        self.write_llms_txt()
        self.og_stats = self.og.flush()


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--data", type=Path, default=HERE / "data")
    ap.add_argument("--out", type=Path, default=HERE / "dist")
    ap.add_argument("--base-url", default="https://hyperdrive.mempoolsurfer.com")
    ap.add_argument("--sample", action="store_true", help="show the sample data banner (default: on when --data is a sample-data directory)")
    ap.add_argument("--state", type=Path, default=REPO / "registry" / "state",
                    help="deployments by network (registry/state); the apps take contract addresses not yet in the data from here")
    ap.add_argument("--dev-signer", action="store_true",
                    help="LOCAL TESTING ONLY: include the devnet account signer (static/devsigner.js) on networks marked dev")
    args = ap.parse_args()
    if not (args.data / "index.json").exists():
        sys.exit(f"no {args.data / 'index.json'}; build from the samples with --data {HERE / 'sample-data'}")
    sample = args.sample or args.data.resolve().name == "sample-data"
    index, contracts = load(args.data)
    if args.out.exists():
        shutil.rmtree(args.out)
    args.out.mkdir(parents=True)
    state = {} if sample else load_state(args.state, index.get("network"))
    site = Site(index, contracts, load_diagnostics(), args.out, args.base_url, sample, args.dev_signer, state)
    site.home()
    site.catalog()
    for s in index["contracts"]:
        site.contract(s, contracts.get(s["slug"]))
    site.apps()
    site.trust()
    site.developers()
    site.port_page()
    site.protocols_page()
    site.teams()
    site.start()
    site.glossary_page()
    site.not_found()
    site.finish()
    size = sum(p.stat().st_size for p in args.out.rglob("*") if p.is_file())
    og_total, og_hits, og_rendered = getattr(site, "og_stats", (0, 0, 0))
    og_note = f", {og_total} OG cards ({og_hits} cached, {og_rendered} rendered)" if og_total else ""
    print(f"built {len(site.pages)} pages into {args.out} ({size / 1024:.0f} KiB{og_note}){' from SAMPLE data' if sample else ''}")


if __name__ == "__main__":
    main()
