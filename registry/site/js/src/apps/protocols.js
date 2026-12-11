// The protocol directory (/protocols/, build.py protocols_page), read live
// without ethers: the owner() of each contract that has one, and the
// governance proposals whose targets include one of a protocol's contracts
// (the Governor's ProposalCreated logs, decoded with abi.js; state() for
// each). Pending, Active, Succeeded, Queued and Executed proposals are
// listed; Canceled, Defeated and Expired ones are counted.

import { decode, parseType, keccak, toHex, fromHex } from "../abi.js";
import { h, short } from "../ui.js";
import { ownersOf, PROPOSAL_CREATED } from "./govstats.js";

const STATES = ["Pending", "Active", "Canceled", "Defeated", "Succeeded", "Queued", "Expired", "Executed"];
const LISTED = new Set([0, 1, 4, 5, 7]);
const TYPES = ["uint256", "address", "address[]", "uint256[]", "string[]", "bytes[]", "uint256", "uint256", "string"].map((t) => parseType(t, []));
const sel = (sig) => toHex(keccak(sig).slice(0, 4));
const lc = (a) => String(a).toLowerCase();

/// The title of a proposal description ("# Title\n\nbody"): its first line without the "# ".
export function titleOf(description) {
  const first = String(description || "").split("\n").find((l) => l.trim()) || "";
  return first.replace(/^#+\s*/, "").trim() || "Untitled proposal";
}

/// Proposals by protocol key: { key: [{ id, title, state }] } plus `others` (unlisted states) per key.
/// logs: eth_getLogs results of ProposalCreated; protocols: [{ key, contracts: [{ evm }] }]; stateOf(id) -> number.
export async function proposalsByProtocol(logs, protocols, stateOf) {
  const byAddr = new Map();
  for (const p of protocols) for (const c of p.contracts || []) if (c.evm) byAddr.set(lc(c.evm), p.key);
  const out = Object.fromEntries(protocols.map((p) => [p.key, { listed: [], others: 0 }]));
  await Promise.all(logs.map(async (l) => {
    const [id, , targets, , , , , , description] = decode(TYPES, fromHex(l.data));
    const keys = new Set(targets.map((t) => byAddr.get(lc(t))).filter(Boolean));
    if (!keys.size) return;
    const state = await stateOf(id);
    for (const k of keys) {
      if (LISTED.has(state)) out[k].listed.push({ id, title: titleOf(description), state, block: Number(l.blockNumber) });
      else out[k].others += 1;
    }
  }));
  for (const v of Object.values(out)) v.listed.sort((a, b) => b.block - a.block);
  return out;
}

async function call(shim, to, data) {
  return shim.request({ method: "eth_call", params: [{ to, data }, "latest"] });
}

export async function mountDirectory(cfg, shim) {
  const gov = cfg.gov || {};
  const timelock = gov.timelock && gov.timelock.evm ? lc(gov.timelock.evm) : null;
  const owned = (cfg.protocols || []).flatMap((p) => p.contracts.filter((c) => c.owner).map((c) => ({ ...c, key: p.key })));
  const owners = ownersOf(shim, owned).then((m) => {
    const sum = new Map();
    for (const c of owned) {
      const o = m.get(c.slug);
      const cell = document.querySelector(`[data-owner="${CSS.escape(c.slug)}"]`);
      const s = sum.get(c.key) || { tl: 0, n: 0, other: 0 };
      s.n += 1;
      if (o && o === timelock) s.tl += 1;
      else if (o) s.other += 1;
      sum.set(c.key, s);
      if (!cell) continue;
      cell.classList.remove("faint");
      cell.replaceChildren(!o ? h("span", { class: "faint" }, "owner() could not be read")
        : o === timelock ? h("a", { href: `/governance/#/controls/${c.slug}` }, "GovTimelock")
          : h("span", { class: "mono", title: o }, `${short(o)} (not the timelock)`));
    }
    for (const [key, s] of sum) {
      const el = document.querySelector(`[data-owner-sum="${CSS.escape(key)}"]`);
      if (!el) continue;
      el.textContent = s.tl === s.n ? `GovTimelock owns ${s.n === 1 ? "the contract with an owner" : `all ${s.n} contracts with an owner`}.`
        : `GovTimelock owns ${s.tl} of the ${s.n} contracts with an owner${s.other ? `; ${s.other} ${s.other === 1 ? "has" : "have"} another owner` : ""}.`;
    }
  }, () => {});
  const props = (async () => {
    const g = gov.governor;
    if (!g || !g.evm) return;
    const boxes = [...document.querySelectorAll("[data-proposals]")];
    try {
      const logs = await shim.request({ method: "eth_getLogs", params: [{ address: g.evm, fromBlock: "0x" + Number(g.deploy_block || 0).toString(16), toBlock: "latest", topics: [toHex(keccak(PROPOSAL_CREATED))] }] });
      const stateOf = async (id) => Number(BigInt(await call(shim, g.evm, sel("state(uint256)") + id.toString(16).padStart(64, "0"))));
      const by = await proposalsByProtocol(logs, cfg.protocols || [], stateOf);
      for (const box of boxes) {
        const key = box.dataset.proposals;
        const v = by[key] || { listed: [], others: 0 };
        const plan = h("a", { href: `/governance/#/new?protocol=${encodeURIComponent(key)}` }, "Propose a plan");
        const more = v.others ? ` ${v.others} other${v.others === 1 ? "" : "s"} canceled, defeated or expired.` : "";
        const list = v.listed.length
          ? h("ul", { class: "pplist" }, v.listed.map((p) => h("li", null, h("span", { class: `gstate s-${STATES[p.state].toLowerCase()}` }, STATES[p.state]), " ",
            h("a", { href: `/governance/#/proposal/${p.id}` }, p.title))))
          : h("p", { class: "faint sm" }, "None open or passed yet. ", plan, ".");
        box.replaceChildren(...[list, more ? h("p", { class: "faint sm" }, more.trim()) : null].filter(Boolean));
      }
    } catch (e) {
      for (const box of boxes) box.replaceChildren(h("p", { class: "faint sm" }, "Could not read the Governor's proposals."));
    }
  })();
  await Promise.all([owners, props]);
}
