// The governance numbers of the home band and the /governance/ page, read
// live without ethers (the home page loads only apps.js): EVM eth_calls and
// logs through the EIP-1193 provider, vSTRK and STRK with starknet_call.
//
//   vstrk      vSTRK total supply: all locked STRK (votes exist once delegated)
//   quorum     Governor.quorum(clock - 1) and quorumNumerator / quorumDenominator
//   proposals  ProposalCreated logs since the Governor's deploy block; `active`
//              counts state() == Active
//   owners     owner() of each governable contract (build.py governable());
//              `governed` counts those the timelock owns
//   treasury   STRK (the registry's value token) held by the timelock
//
// Each field is null when its read fails, so a page shows what it could read.

import { keccak, toHex } from "../abi.js";
import { group } from "../ui.js";
import * as F from "../felt.js";

const LOW160 = (1n << 160n) - 1n;
const sel = (sig) => toHex(keccak(sig).slice(0, 4));
const word = (v) => BigInt(v).toString(16).padStart(64, "0");
const topic = (sig) => toHex(keccak(sig));
const u256 = (r) => r[0] + ((r[1] ?? 0n) << 128n);
export const PROPOSAL_CREATED = "ProposalCreated(uint256,address,address[],uint256[],string[],bytes[],uint256,uint256,string)";
const ACTIVE = 1n;

/// One eth_call; returns the result words as bigints.
async function call(shim, to, sig, ...args) {
  const out = await shim.request({ method: "eth_call", params: [{ to, data: sel(sig) + args.map(word).join("") }, "latest"] });
  const hex = String(out).slice(2);
  const words = [];
  for (let i = 0; i + 64 <= hex.length; i += 64) words.push(BigInt("0x" + hex.slice(i, i + 64)));
  return words;
}

const lower = (a) => "0x" + (BigInt(a) & LOW160).toString(16).padStart(40, "0");
const ok = (p) => p.then((v) => v, () => null);

/// Owner (lowercase EVM address) of each governable contract, by slug; null where owner() failed.
export async function ownersOf(shim, governable) {
  const out = new Map();
  await Promise.all((governable || []).map(async (g) => {
    out.set(g.slug, await ok(call(shim, g.evm, "owner()").then((w) => lower(w[0]))));
  }));
  return out;
}

/// The vSTRK Starknet address behind VSTRKVotes (its VSTRK() alias, resolved through HdRegistry).
export async function vstrkOf(shim, votesEvm) {
  const [alias] = await call(shim, votesEvm, "VSTRK()");
  const r = await shim.resolve(lower(alias));
  return r ? r.sn : null;
}

export async function govNumbers(shim, cfg) {
  const g = cfg.gov || {};
  const gov = g.governor && g.governor.evm;
  const tl = g.timelock;
  const timelock = tl && tl.evm ? tl.evm.toLowerCase() : null;
  const [vstrk, quorum, proposals, owners, treasury] = await Promise.all([
    g.votes && g.votes.evm ? ok(vstrkOf(shim, g.votes.evm).then((sn) => (sn ? shim.starkCall(sn, F.snSelector("total_supply"), []).then(u256) : null))) : null,
    ok((async () => {
      const [[now], [num], [den]] = await Promise.all([call(shim, gov, "clock()"), call(shim, gov, "quorumNumerator()"), call(shim, gov, "quorumDenominator()")]);
      const [q] = await call(shim, gov, "quorum(uint256)", now - 1n);
      return { votes: q, num, den };
    })()),
    ok((async () => {
      const logs = await shim.request({ method: "eth_getLogs", params: [{ address: gov, fromBlock: "0x" + Number(g.governor.deploy_block || 0).toString(16), toBlock: "latest", topics: [topic(PROPOSAL_CREATED)] }] });
      const ids = logs.map((l) => BigInt(String(l.data).slice(0, 66)));
      const states = await Promise.all(ids.map((id) => ok(call(shim, gov, "state(uint256)", id).then((w) => w[0]))));
      return { total: ids.length, active: states.filter((s) => s === ACTIVE).length };
    })()),
    ownersOf(shim, cfg.governable),
    tl && tl.address ? ok(shim.valueToken().then((vt) => (vt ? shim.starkCall(vt, F.snSelector("balance_of"), [BigInt(tl.address)]).then(u256) : null))) : null,
  ]);
  const governed = timelock ? [...owners.values()].filter((o) => o === timelock).length : null;
  return { vstrk, quorum, proposals, owners, governed, treasury, timelock };
}

/// Whole tokens (18 decimals) as grouped text with at most 2 decimals.
export function tokens(v) {
  const c = BigInt(v) / 10n ** 16n;
  const frac = (c % 100n).toString().padStart(2, "0").replace(/0+$/, "");
  return group(c / 100n) + (frac ? "." + frac : "");
}

/// The [data-k] tiles of a .gstats box: [value text, label] per key, or null to keep it hidden.
/// A number shows only once it is above 0 (no 0 in a headline metric).
export function numberTiles(n) {
  const pctText = (q) => `${(Number(q.num) * 100 / Number(q.den)).toFixed(2).replace(/\.?0+$/, "")}%`;
  return {
    vstrk: n.vstrk ? [tokens(n.vstrk), "vSTRK locked: the STRK that can vote"] : null,
    quorum: n.quorum && n.quorum.votes > 0n && n.quorum.den ? [tokens(n.quorum.votes), `votes for quorum (${pctText(n.quorum)} of vSTRK)`] : null,
    proposals: !n.proposals || !n.proposals.total ? null
      : n.proposals.active ? [group(n.proposals.active), `proposal${n.proposals.active === 1 ? "" : "s"} open for voting, ${group(n.proposals.total)} in all`]
        : [group(n.proposals.total), `proposal${n.proposals.total === 1 ? "" : "s"}, none open for voting`],
    governed: n.governed ? [group(n.governed), `contract${n.governed === 1 ? "" : "s"} owned by the timelock`] : null,
    treasury: n.treasury ? [tokens(n.treasury), "STRK in the treasury (timelock)"] : null,
  };
}

/// Fill a .gstats box ([data-k] children with <b> and <span>).
export function fillNumbers(box, n) {
  if (!box) return;
  const t = numberTiles(n);
  for (const el of box.querySelectorAll("[data-k]")) {
    const v = t[el.dataset.k];
    if (!v) continue;
    el.querySelector("b").textContent = v[0];
    el.querySelector("span").textContent = v[1];
    el.hidden = false;
  }
  box.classList.toggle("filled", !!box.querySelector("[data-k]:not([hidden])"));
}

/// The home page's three steps (build.py home_flow): the [data-flow] numbers of steps 2 and 3,
/// each shown only once it is above 0.
export function fillFlow(box, n) {
  if (!box) return;
  const v = {
    governed: n.governed ? [group(n.governed), `contract${n.governed === 1 ? "" : "s"} owned by the timelock`] : null,
    proposals: n.proposals && n.proposals.total ? [group(n.proposals.total), `proposal${n.proposals.total === 1 ? "" : "s"}${n.proposals.active ? `, ${group(n.proposals.active)} open for voting` : ""}`] : null,
  };
  for (const el of box.querySelectorAll("[data-flow]")) {
    const x = v[el.dataset.flow];
    if (!x) continue;
    el.querySelector("b").textContent = x[0];
    el.querySelector("span").textContent = x[1];
    el.hidden = false;
  }
}
