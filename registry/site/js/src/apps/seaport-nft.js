// NFTs for the Seaport app: collections (the deployment's ENS names,
// wrapped ENS names and Uniswap v4 positions from the page config, and any
// ERC721 or ERC1155 address a user opens), item names read from chain, the
// items an account holds (from Transfer logs, checked with ownerOf or
// balanceOf), and a generated card image per item. No token artwork is
// fetched: tokenURI is not read (the deployment's ENS metadata service and
// v4 position descriptor are placeholders).

import { Contract, getAddress, zeroPadValue, toBeHex, id as topicOf } from "ethers";
import { ethersOf, short, tokenInfo } from "./common.js";
import { ITEM } from "./seaport-orders.js";

export const NFT_ABI = [
  "function name() view returns (string)",
  "function symbol() view returns (string)",
  "function supportsInterface(bytes4) view returns (bool)",
  "function ownerOf(uint256) view returns (address)",
  "function balanceOf(address owner, uint256 id) view returns (uint256)",
  "function isApprovedForAll(address owner, address operator) view returns (bool)",
  "function setApprovalForAll(address operator, bool approved)",
  "function nameExpires(uint256 id) view returns (uint256)",
  "function names(bytes32 node) view returns (bytes)",
  "function getData(uint256 id) view returns (address owner, uint32 fuses, uint64 expiry)",
  "function getPoolAndPositionInfo(uint256 tokenId) view returns (tuple(address currency0, address currency1, uint24 fee, int24 tickSpacing, address hooks) poolKey, uint256 info)",
  "function getPositionLiquidity(uint256 tokenId) view returns (uint128)",
];
const T_TRANSFER = topicOf("Transfer(address,address,uint256)");
const T_SINGLE = topicOf("TransferSingle(address,address,address,uint256,uint256)");
const T_BATCH = topicOf("TransferBatch(address,address,address,uint256[],uint256[])");
const T_NAME_REGISTERED = topicOf("NameRegistered(string,bytes32,address,uint256,uint256,uint256)");
const ZERO = "0x0000000000000000000000000000000000000000";

/// Collections from the page config: [{ evm, name, standard, special, deployBlock, slug }].
export function configCollections(cfg) {
  return (cfg.collections || []).filter((c) => c.evm).map((c) => ({
    evm: getAddress(c.evm), name: c.name, standard: c.standard, special: c.special || null, deployBlock: c.deploy_block || 0, slug: c.slug || null, configured: true,
  }));
}

/// A collection by address: the configured one, else read from the contract
/// (ERC165: ERC1155 0xd9b67a26, ERC721 0x80ac58cd). Cached in env.
export async function collectionOf(env, address) {
  env.nftCols ||= new Map();
  const a = getAddress(address);
  const key = a.toLowerCase();
  const known = (env.seaportCollections || []).find((c) => c.evm.toLowerCase() === key);
  if (known) return known;
  if (!env.nftCols.has(key)) {
    const p = (async () => {
      const c = new Contract(a, NFT_ABI, ethersOf(env));
      const yes = (sel) => c.supportsInterface(sel).catch(() => false);
      const [is1155, is721, name, symbol] = await Promise.all([yes("0xd9b67a26"), yes("0x80ac58cd"), c.name().catch(() => null), c.symbol().catch(() => null)]);
      if (!is1155 && !is721) throw new Error(`${short(a)} does not report ERC721 or ERC1155 through supportsInterface`);
      return { evm: a, name: name || symbol || short(a), standard: is1155 ? "erc1155" : "erc721", special: null, deployBlock: null, slug: null, configured: false };
    })();
    env.nftCols.set(key, p);
    p.catch(() => env.nftCols.delete(key));
  }
  return env.nftCols.get(key);
}

export const itemTypeOf = (col) => (col.standard === "erc1155" ? ITEM.ERC1155 : ITEM.ERC721);
export const contractOf = (env, col) => new Contract(col.evm, NFT_ABI, ethersOf(env));

/// DNS wire format name (NameWrapper.names) -> "alice.eth".
export function dnsName(hex) {
  const b = typeof hex === "string" ? Uint8Array.from(hex.slice(2).match(/../g) || [], (x) => parseInt(x, 16)) : hex;
  const labels = [];
  let i = 0;
  while (i < b.length && b[i] !== 0) {
    const n = b[i];
    labels.push(new TextDecoder().decode(b.slice(i + 1, i + 1 + n)));
    i += 1 + n;
  }
  return labels.join(".");
}

/// Item details: { title, subtitle, facts: [[k, v]], expires } (cached).
export async function itemOf(env, col, id) {
  env.nftItems ||= new Map();
  const key = `${col.evm.toLowerCase()}:${id}`;
  if (!env.nftItems.has(key)) {
    const p = readItem(env, col, BigInt(id)).catch(() => ({ title: `${col.name} #${shortId(id)}`, subtitle: col.name, facts: [] }));
    env.nftItems.set(key, p);
  }
  return env.nftItems.get(key);
}

export function shortId(id) {
  const s = BigInt(id).toString();
  return s.length > 12 ? `${s.slice(0, 5)}…${s.slice(-4)}` : s;
}

async function readItem(env, col, id) {
  const c = contractOf(env, col);
  if (col.special === "ens-registrar") {
    const [label, expires] = await Promise.all([ensLabel(env, id), c.nameExpires(id).catch(() => null)]);
    return { title: label ? `${label}.eth` : `[${toBeHex(id, 32).slice(2, 10)}…].eth`, subtitle: col.name, expires,
      facts: [["label hash", toBeHex(id, 32)], ...(label ? [] : [["name", "not found in the registrar controller's NameRegistered logs"]])] };
  }
  if (col.special === "ens-wrapper") {
    const [raw, data] = await Promise.all([c.names(toBeHex(id, 32)).catch(() => "0x"), c.getData(id).catch(() => null)]);
    const name = raw && raw !== "0x" ? dnsName(raw) : null;
    return { title: name || `[${toBeHex(id, 32).slice(2, 10)}…]`, subtitle: col.name, expires: data ? data.expiry : null, facts: [["namehash", toBeHex(id, 32)], ...(data ? [["fuses", String(data.fuses)]] : [])] };
  }
  if (col.special === "v4-position") {
    const [r, liq] = await Promise.all([c.getPoolAndPositionInfo(id), c.getPositionLiquidity(id).catch(() => null)]);
    const k = r.poolKey;
    const sym = async (a) => (a === ZERO ? env.cfg.valueSymbol || "STRK" : (await tokenInfo(env, a)).symbol);
    const [s0, s1] = await Promise.all([sym(k.currency0), sym(k.currency1)]);
    const fee = `${(Number(k.fee) / 10000).toFixed(2)}%`;
    return { title: `${s0} / ${s1} #${id}`, subtitle: `${col.name}, fee ${fee}`, facts: [["pool", `${s0} / ${s1}`], ["fee", fee], ["tick spacing", String(k.tickSpacing)], ...(liq === null ? [] : [["liquidity", liq.toString()]])] };
  }
  return { title: `${col.name} #${shortId(id)}`, subtitle: col.name, facts: [] };
}

/// The label of a .eth name from the registrar controller's NameRegistered
/// log whose indexed label is the token id; null when there is none.
async function ensLabel(env, id) {
  const ctl = env.cfg.ensController;
  if (!ctl || !ctl.evm) return null;
  const logs = await ethersOf(env).getLogs({ address: ctl.evm, topics: [T_NAME_REGISTERED, toBeHex(id, 32)], fromBlock: ctl.deploy_block || 0, toBlock: "latest" });
  if (!logs.length) return null;
  // NameRegistered's first data word is the offset of `name`; then its length and bytes.
  const d = logs[0].data.slice(2);
  const off = parseInt(d.slice(0, 64), 16) * 2;
  const len = parseInt(d.slice(off, off + 64), 16);
  const hex = d.slice(off + 64, off + 64 + len * 2);
  return new TextDecoder().decode(Uint8Array.from(hex.match(/../g) || [], (x) => parseInt(x, 16)));
}

/// What `who` holds in `col` now: [{ id, amount }]. Candidates from Transfer
/// (ERC721) or TransferSingle/TransferBatch (ERC1155) logs to `who` since the
/// collection's deploy block, then ownerOf / balanceOf. A collection without
/// a known deploy block is not scanned (open its items by token id).
export async function holdings(env, col, who) {
  if (col.deployBlock === null || col.deployBlock === undefined) return [];
  const p = ethersOf(env);
  const c = contractOf(env, col);
  const me = zeroPadValue(who, 32);
  if (col.standard === "erc721") {
    const logs = await p.getLogs({ address: col.evm, topics: [T_TRANSFER, null, me], fromBlock: col.deployBlock, toBlock: "latest" });
    const ids = [...new Set(logs.filter((l) => l.topics.length === 4).map((l) => BigInt(l.topics[3])))];
    const owners = await Promise.all(ids.map((i) => c.ownerOf(i).catch(() => null)));
    return ids.filter((_, k) => owners[k] && owners[k].toLowerCase() === who.toLowerCase()).map((i) => ({ id: i, amount: 1n }));
  }
  const logs = await p.getLogs({ address: col.evm, topics: [[T_SINGLE, T_BATCH], null, null, me], fromBlock: col.deployBlock, toBlock: "latest" });
  const ids = new Set();
  for (const l of logs) {
    const d = l.data.slice(2);
    const w = (k) => BigInt("0x" + d.slice(k * 64, k * 64 + 64));
    if (l.topics[0] === T_SINGLE) ids.add(w(0));
    else {
      const off = Number(w(0)) / 32, n = Number(w(off));
      for (let k = 0; k < n; k++) ids.add(w(off + 1 + k));
    }
  }
  const list = [...ids];
  const bals = await Promise.all(list.map((i) => c.balanceOf(who, i).catch(() => 0n)));
  return list.map((i, k) => ({ id: i, amount: bals[k] })).filter((x) => x.amount > 0n);
}

/// How many of item `id` `who` holds (1 or 0 for ERC721).
export async function heldBy(env, col, id, who) {
  const c = contractOf(env, col);
  if (col.standard === "erc721") {
    const o = await c.ownerOf(id).catch(() => null);
    return o && o.toLowerCase() === who.toLowerCase() ? 1n : 0n;
  }
  return c.balanceOf(who, id).catch(() => 0n);
}

/// The ERC721 owner of `id`, or null (ERC1155 items have holders, not an owner).
export async function ownerOf(env, col, id) {
  if (col.standard !== "erc721") return null;
  return contractOf(env, col).ownerOf(id).catch(() => null);
}

// ---------------------------------------------------------------- card image

function hash32(s) {
  let h = 2166136261 >>> 0;
  for (let i = 0; i < s.length; i++) {
    h ^= s.charCodeAt(i);
    h = Math.imul(h, 16777619) >>> 0;
  }
  return h;
}

/// An SVG card for an item: two hues from the collection and token id, the
/// item's title, and the collection's standard. Generated; no token artwork.
export function cardSvg(col, id, title) {
  const h = hash32(`${col.evm.toLowerCase()}:${id}`);
  const h1 = h % 360, h2 = (h1 + 40 + ((h >>> 9) % 80)) % 360, angle = (h >>> 17) % 360;
  const t = String(title || "");
  const size = t.length > 22 ? 15 : t.length > 14 ? 19 : 24;
  const esc = (s) => s.replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" })[c]);
  const lines = t.length > 26 ? [t.slice(0, 26), t.slice(26, 50) + (t.length > 50 ? "…" : "")] : [t];
  return `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 240 240" role="img" aria-label="${esc(t)}">`
    + `<defs><linearGradient id="g${h}" gradientTransform="rotate(${angle} .5 .5)"><stop offset="0" stop-color="hsl(${h1} 62% 42%)"/><stop offset="1" stop-color="hsl(${h2} 70% 62%)"/></linearGradient></defs>`
    + `<rect width="240" height="240" fill="url(#g${h})"/>`
    + `<circle cx="${60 + (h % 120)}" cy="${50 + ((h >>> 5) % 70)}" r="${40 + ((h >>> 11) % 40)}" fill="#fff" fill-opacity=".09"/>`
    + `<text x="18" y="30" font-family="ui-monospace,Menlo,monospace" font-size="11" fill="#fff" fill-opacity=".8">${col.standard === "erc1155" ? "ERC1155" : "ERC721"}</text>`
    + lines.map((l, i) => `<text x="18" y="${196 + i * (size + 4) - (lines.length - 1) * (size + 4)}" font-family="ui-sans-serif,system-ui,sans-serif" font-weight="700" font-size="${size}" fill="#fff">${esc(l)}</text>`).join("")
    + `</svg>`;
}
