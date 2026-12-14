// Governance app: the registry's STRK-holder Governor (OpenZeppelin 5.1
// Governor + TimelockController, registry/governance), in ethers v6 over the
// EIP-1193 provider, with vSTRK (Starknet's native locked STRK) read and
// called directly on Starknet:
//
//   #/                 overview (the /governance/ landing): who can vote, parameters, active proposals,
//                      what governance controls, treasury and protocol fees, contracts
//   #/controls[/<slug>] the overview scrolled to "What governance controls" (contract pages' badge links here)
//   #/proposal/<id>    one proposal: description, decoded actions, results, quorum, vote, queue, execute
//   #/new              proposal builder with templates (governance-builder.js)
//   #/delegate         lock STRK and delegate (STRK.lock_and_delegate), change delegate, unlock
//   #/streams          token streams paid by the timelock (governance-streams.js)
//
// Votes come from vSTRK. VSTRKVotes.getVotes read off-chain returns 0 (a
// read-only call has no transaction account to map the alias back to,
// registry/governance/README.md), so voting power is read from vSTRK's own
// `get_votes` / `get_past_votes` with starknet_call. Writes to the Governor
// are EVM calls through the provider; vSTRK and the STRK token's locking
// entry points are Starknet calls sent by the wallet (runStarknet).

import { Contract, Interface, AbiCoder, keccak256, id as textHash, getAddress } from "ethers";
import * as F from "../felt.js";
import {
  h, ethersOf, account, fmt, tiles, emptyState, connectButton, skeleton, panel, dataTable, input, amountInput, runBatch, runStarknet, callOf, action, errText, tokenInfo, short, group, duration, copyBtn,
  addrView, confirmDialog, disabledWhy, help, term,
} from "./common.js";
import { govNumbers, fillNumbers } from "./govstats.js";
import { STATES, SUPPORT, GOVERNOR_ABI, TIMELOCK_ABI, VOTES_ABI, MORPHO_OWNER_ABI, POOL_MANAGER_OWNER_ABI, STREAMS_ABI, ALL_ERRORS, knownTargets, decodeAction, pct } from "./governance-abi.js";

const ERR_ABI = [...GOVERNOR_ABI, ...STREAMS_ABI];
const LOW160 = (1n << 160n) - 1n;
const ZERO = "0x0000000000000000000000000000000000000000";

// ---------------------------------------------------------------- text helpers

/// Unix seconds as "2026-12-08 14:05 UTC".
export function when(t) {
  return new Date(Number(t) * 1000).toISOString().replace("T", " ").slice(0, 16) + " UTC";
}

/// "in 3 min" / "4 h ago".
export function rel(t, now) {
  const d = Number(t) - Number(now);
  return d >= 0 ? `in ${duration(d)}` : `${duration(-d)} ago`;
}

/// A proposal's title (first line, without Markdown heading marks) and body.
export function splitDescription(text) {
  const lines = String(text || "").replace(/\r\n/g, "\n").split("\n");
  const i = lines.findIndex((l) => l.trim());
  if (i < 0) return { title: "Untitled proposal", body: "" };
  return { title: lines[i].replace(/^#+\s*/, "").trim() || "Untitled proposal", body: lines.slice(i + 1).join("\n").trim() };
}

export const proposalIdOf = (targets, values, calldatas, description) =>
  BigInt(keccak256(AbiCoder.defaultAbiCoder().encode(["address[]", "uint256[]", "bytes[]", "bytes32"], [targets, values, calldatas, textHash(description)])));

const shortId = (id) => { const s = id.toString(); return s.length > 12 ? `${s.slice(0, 6)}…${s.slice(-4)}` : s; };

function statePill(state) {
  const name = STATES[state] || `state ${state}`;
  return h("span", { class: `gstate s-${name.toLowerCase()}` }, name);
}

/// A number of votes (18 decimals) as text.
export const votesText = (v, max = 4) => `${fmt(v, 18, max)} ${BigInt(v) === 10n ** 18n ? "vote" : "votes"}`;

// ---------------------------------------------------------------- setup

/// Everything the views share: contracts, parameters, the vSTRK and STRK
/// Starknet addresses, the proposals. ctx.refresh() re-reads what changes.
async function setup(env) {
  const cfg = env.cfg;
  const p = ethersOf(env);
  const g = cfg.gov;
  const governor = new Contract(g.governor.evm, GOVERNOR_ABI, p);
  const ctx = { env, governor, provider: p, iface: new Interface(ERR_ABI), proposals: new Map(), streams: null };
  const [name, token, timelock, votingDelay, votingPeriod, threshold, qNum, qDen, clockMode] = await Promise.all([
    governor.name(), governor.token(), governor.timelock(), governor.votingDelay(), governor.votingPeriod(), governor.proposalThreshold(),
    governor.quorumNumerator(), governor.quorumDenominator(), governor.CLOCK_MODE().catch(() => null),
  ]);
  Object.assign(ctx, { name, votingDelay, votingPeriod, threshold, qNum, qDen, clockMode });
  ctx.votesEvm = getAddress(token);
  ctx.timelockEvm = getAddress(timelock);
  ctx.timelock = new Contract(ctx.timelockEvm, TIMELOCK_ABI, p);
  ctx.minDelay = await ctx.timelock.getMinDelay().catch(() => null);
  // vSTRK: the alias VSTRKVotes reads, resolved to its Starknet address through HdRegistry.
  try {
    const alias = await new Contract(ctx.votesEvm, VOTES_ABI, p).VSTRK();
    const r = await env.shim.resolve(alias);
    ctx.vstrk = r ? r.sn : null;
  } catch (e) {
    ctx.vstrk = null;
  }
  // STRK: the registry's value token (native STRK), used as an ERC20 at its alias.
  const vt = await env.shim.valueToken().catch(() => null);
  ctx.strkSn = vt || null;
  ctx.strk = vt ? await tokenInfo(env, "0x" + (vt & LOW160).toString(16).padStart(40, "0")).catch(() => null) : null;
  // Treasury tokens: STRK, then the configured ones (tUSD).
  const extra = await Promise.all((cfg.tokens || []).filter(Boolean).map((t) => tokenInfo(env, t.evm).catch(() => null)));
  ctx.treasury = [ctx.strk, ...extra].filter(Boolean);
  ctx.tokens = new Map(ctx.treasury.map((t) => [t.address.toLowerCase(), t]));
  ctx.streamsC = g.streams && g.streams.evm ? new Contract(g.streams.evm, STREAMS_ABI, p) : null;
  ctx.morpho = cfg.owned && cfg.owned.morpho ? new Contract(cfg.owned.morpho.evm, MORPHO_OWNER_ABI, p) : null;
  ctx.poolManager = cfg.owned && cfg.owned.poolManager ? new Contract(cfg.owned.poolManager.evm, POOL_MANAGER_OWNER_ABI, p) : null;
  ctx.known = knownTargets({
    morpho: ctx.morpho && ctx.morpho.target, poolManager: ctx.poolManager && ctx.poolManager.target, streams: ctx.streamsC && ctx.streamsC.target,
    timelock: ctx.timelockEvm, governor: governor.target, tokens: ctx.treasury.map((t) => ({ address: t.address, symbol: t.symbol })),
    protocols: cfg.protocols || [],
  });
  ctx.nameOf = (a) => { const k = ctx.known.get(String(a).toLowerCase()); return k ? k.name : short(String(a)); };
  ctx.markets = null;
  // The page's headline numbers and the owner() of every governable contract (govstats.js).
  ctx.numbers = govNumbers(env.shim, cfg).catch(() => null);
  ctx.now = await governor.clock();
  ctx.refreshClock = async () => { ctx.now = await governor.clock(); return ctx.now; };
  return ctx;
}

// ---------------------------------------------------------------- vSTRK and STRK on Starknet

const u256 = (r) => r[0] + ((r[1] ?? 0n) << 128n);

/// The connected account's Starknet address (bigint), or null.
const meSn = (env) => (env.shim.signer ? BigInt(env.shim.signer.address) : null);

async function nativeRead(ctx, to, entry, calldata) {
  return ctx.env.shim.starkCall(to, F.snSelector(entry), calldata);
}

/// { votes, locked, delegate, strk } of the connected account (bigints; delegate a Starknet address, 0n for none).
async function myVotes(ctx) {
  const sn = meSn(ctx.env);
  if (!sn) return null;
  const [votes, locked, delegate, strk] = await Promise.all([
    ctx.vstrk ? nativeRead(ctx, ctx.vstrk, "get_votes", [sn]).then(u256) : null,
    ctx.vstrk ? nativeRead(ctx, ctx.vstrk, "balance_of", [sn]).then(u256) : null,
    ctx.vstrk ? nativeRead(ctx, ctx.vstrk, "delegates", [sn]).then((r) => r[0]) : null,
    ctx.strkSn ? nativeRead(ctx, ctx.strkSn, "balance_of", [sn]).then(u256) : null,
  ]);
  return { sn, votes, locked, delegate, strk };
}

/// Votes of the connected account at a past timepoint (vSTRK get_past_votes).
async function myPastVotes(ctx, t) {
  const sn = meSn(ctx.env);
  if (!sn || !ctx.vstrk) return null;
  return u256(await nativeRead(ctx, ctx.vstrk, "get_past_votes", [sn, BigInt(t)]));
}

function delegateText(env, d) {
  if (d === null || d === undefined) return "unavailable";
  if (d === 0n) return h("span", { class: "vbad sm" }, "not delegated: locked vSTRK counts only once delegated");
  if (d === meSn(env)) return "yourself";
  return h("span", { class: "mono", title: F.hex64(d) }, short(F.hex64(d)));
}

// ---------------------------------------------------------------- proposals

async function loadProposals(ctx) {
  const g = ctx.governor;
  const from = ctx.env.cfg.gov.governor.deploy_block || 0;
  const logs = await g.queryFilter(g.filters.ProposalCreated(), from, "latest");
  await ctx.refreshClock();
  const list = await Promise.all(logs.map(async (l) => {
    // Positional: ethers Results have a values() method that shadows the `values` field.
    const [id, proposer, targets, values, signatures, calldatas, voteStart, voteEnd, description] = l.args;
    const pr = {
      id, proposer, targets: [...targets], values: [...values], calldatas: [...calldatas], signatures: [...signatures],
      description, voteStart, voteEnd, block: l.blockNumber, tx: l.transactionHash, ...splitDescription(description),
    };
    await readProposal(ctx, pr);
    return pr;
  }));
  list.sort((x, y) => y.block - x.block || (x.id < y.id ? 1 : -1));
  // "Proposal N": numbered in creation order, oldest first. The id stays one click away.
  list.forEach((pr, i) => { pr.num = list.length - i; });
  ctx.proposals = new Map(list.map((pr) => [pr.id.toString(), pr]));
  return list;
}

async function readProposal(ctx, pr) {
  const g = ctx.governor;
  const [state, votes, eta] = await Promise.all([g.state(pr.id), g.proposalVotes(pr.id), g.proposalEta(pr.id).catch(() => 0n)]);
  pr.state = Number(state);
  pr.against = votes[0];
  pr.for = votes[1];
  pr.abstain = votes[2];
  pr.eta = eta;
  // The quorum is read at the snapshot; before it, the timepoint is in the future (ERC5805FutureLookup).
  pr.quorum = pr.voteStart < ctx.now ? await g.quorum(pr.voteStart).catch(() => null) : null;
  return pr;
}

function timeText(ctx, pr) {
  const now = ctx.now;
  switch (STATES[pr.state]) {
    case "Pending": return `Voting starts ${rel(pr.voteStart, now)}`;
    case "Active": return `Voting ends ${rel(pr.voteEnd, now)}`;
    case "Succeeded": return "Passed: ready to queue";
    case "Queued": return pr.eta > now ? `Queued: executable ${rel(pr.eta, now)}` : "Queued: ready to execute";
    case "Defeated": return `Defeated ${rel(pr.voteEnd, now)}: ${defeatReason(pr)}`;
    case "Executed": return "Executed";
    case "Canceled": return "Canceled";
    case "Expired": return "Expired";
    default: return "";
  }
}

function defeatReason(pr) {
  const noQuorum = pr.quorum !== null && pr.for + pr.abstain < pr.quorum;
  const lost = pr.for <= pr.against;
  return [noQuorum && "quorum not reached", lost && "not more For than Against"].filter(Boolean).join(", ") || "vote failed";
}

function voteBar(pr) {
  const total = pr.for + pr.against + pr.abstain;
  const w = (v) => (total === 0n ? 0 : Number((v * 10000n) / total) / 100);
  return h("div", { class: "gbar", role: "img", "aria-label": `For ${fmt(pr.for, 18, 2)}, Against ${fmt(pr.against, 18, 2)}, Abstain ${fmt(pr.abstain, 18, 2)}` },
    h("span", { class: "f", style: `width:${w(pr.for)}%` }), h("span", { class: "a", style: `width:${w(pr.against)}%` }), h("span", { class: "x", style: `width:${w(pr.abstain)}%` }));
}

function proposalCard(ctx, pr) {
  return h("a", { class: "gprop", href: `#/proposal/${pr.id}` },
    h("div", { class: "gp-main" },
      h("div", { class: "gp-head" }, statePill(pr.state), h("b", null, pr.title)),
      h("div", { class: "faint sm" }, `Proposal ${pr.num} · by ${ctx.nameOf(pr.proposer)} · ${pr.targets.length} action${pr.targets.length === 1 ? "" : "s"} · ${timeText(ctx, pr)}`)),
    h("div", { class: "gp-votes" }, voteBar(pr),
      h("div", { class: "faint sm num" }, `For ${fmt(pr.for, 18, 2)} · Against ${fmt(pr.against, 18, 2)} · Abstain ${fmt(pr.abstain, 18, 2)}`)));
}

function proposalList(ctx, list) {
  if (!list.length) {
    return emptyState({ icon: "vote", title: "No proposals yet",
      text: `Anyone with ${votesText(ctx.threshold)} can propose: a proposal is a list of calls the timelock makes if the vote passes.`,
      action: { label: "Create the first proposal", href: "#/new" } });
  }
  return h("div", { class: "gprops" }, list.map((pr) => proposalCard(ctx, pr)));
}

// ---------------------------------------------------------------- views

// [route, label, shorter label for phones]
const TABS = [["", "Overview"], ["proposals", "Proposals"], ["new", "New proposal", "New"], ["delegate", "Lock and delegate", "Delegate"], ["streams", "Streams"]];

export async function mount(box, env) {
  if (!env.cfg.gov || !env.cfg.gov.governor) {
    box.replaceChildren(h("p", { class: "note err" }, "The Governor is not deployed on this network yet."));
    return;
  }
  box.replaceChildren(skeleton("tiles", 4));
  let ctx;
  try {
    ctx = await setup(env);
  } catch (e) {
    box.replaceChildren(h("p", { class: "note err" }, `Could not read the Governor: ${errText(e, ERR_ABI)}`));
    return;
  }
  const out = h("div", { class: "txlist" });
  const nav = h("nav", { class: "xtabs gtabs", "aria-label": "Governance", role: "tablist" });
  const view = h("div", { class: "gview" });
  const txPanel = panel("Transactions", out);
  txPanel.classList.add("app-txs");
  box.replaceChildren(nav, view, txPanel);
  ctx.out = out;
  let seq = 0;
  const render = async () => {
    const my = ++seq;
    const [path, query] = (location.hash.replace(/^#\/?/, "") || "").split("?");
    const params = new URLSearchParams(query || "");
    const [route, arg] = path.split("/");
    const tab = route === "proposal" ? "proposals" : route === "controls" ? "" : route;
    // The page's numbers and calls to action belong to the overview; other tabs start at their content.
    const hero = document.querySelector(".ghero");
    if (hero) hero.hidden = !!tab;
    nav.replaceChildren(...TABS.map(([r, t, s]) => h("a", { href: `#/${r}`, role: "tab", "aria-selected": String(r === (tab || "")) }, s ? [h("span", { class: "tl" }, t), h("span", { class: "ts" }, s)] : t,
      r === "proposals" && ctx.proposals.size ? h("span", { class: "c" }, String(ctx.proposals.size)) : null)));
    // On a phone the tab row scrolls: keep the open tab in view.
    const sel = nav.querySelector("[aria-selected=true]");
    nav.classList.toggle("scrolls", nav.scrollWidth > nav.clientWidth + 1);
    if (sel && nav.scrollWidth > nav.clientWidth) nav.scrollLeft = Math.max(0, sel.offsetLeft - nav.offsetLeft - 16);
    view.replaceChildren(skeleton("lines", 4));
    let el;
    try {
      if (route === "proposal") el = await proposalView(ctx, arg, rerender);
      else if (route === "proposals") el = await proposalsView(ctx);
      else if (route === "new") el = await (await import("./governance-builder.js")).builderView(ctx, params, rerender);
      else if (route === "delegate") el = await delegateView(ctx, rerender);
      else if (route === "streams") el = await (await import("./governance-streams.js")).streamsView(ctx, rerender);
      else el = await overview(ctx, route === "controls" ? arg || "" : null);
    } catch (e) {
      el = h("p", { class: "note err" }, errText(e, ERR_ABI));
    }
    if (my === seq) view.replaceChildren(el);
    if (my === seq && route === "controls") {
      const row = (arg && view.querySelector(`#gc-${CSS.escape(arg)}`)) || view.querySelector("#gcontrols");
      if (row) row.scrollIntoView({ block: "start" });
    }
    // The tab counter, once proposals are known.
    if (my === seq) {
      const c = nav.querySelector("a[href='#/proposals']");
      if (c && ctx.proposals.size && !c.querySelector(".c")) c.append(h("span", { class: "c" }, String(ctx.proposals.size)));
    }
  };
  // After a transaction: re-read everything. The short wait lets ethers'
  // request cache (250 ms for identical requests) expire, so logs are re-read.
  const rerender = (hash) => setTimeout(() => {
    ctx.proposalsLoaded = false;
    if (hash && location.hash !== hash) location.hash = hash;
    else render();
  }, 300);
  ctx.go = rerender;
  window.addEventListener("hashchange", render);
  env.onAccount(render);
  await render();
}

async function ensureProposals(ctx) {
  if (!ctx.proposalsLoaded) {
    await loadProposals(ctx);
    ctx.proposalsLoaded = true;
  }
  return [...ctx.proposals.values()];
}

// ---------------------------------------------------------------- overview

async function overview(ctx, focus = null) {
  const env = ctx.env;
  const [list, my, quorumNow, treasury, numbers, streamCount, fees] = await Promise.all([
    ensureProposals(ctx).catch((e) => e),
    myVotes(ctx).catch(() => null),
    ctx.governor.quorum(ctx.now - 1n).catch(() => null),
    treasuryBalances(ctx),
    ctx.numbers,
    ctx.streamsC ? ctx.streamsC.count().catch(() => null) : null,
    feesView(ctx),
  ]);
  fillNumbers(document.getElementById("gov-numbers"), numbers || {});
  const active = list instanceof Error ? [] : list.filter((pr) => STATES[pr.state] === "Active");
  const steps = h("ol", { class: "gsteps" },
    h("li", null, h("b", null, "Lock STRK"), h("span", null, "STRK.lock_and_delegate moves STRK into vSTRK, Starknet's voting token. It stays yours: unlock returns it.")),
    h("li", null, h("b", null, "Delegate"), h("span", null, "To yourself or to someone who votes for you. A proposal counts the votes delegated when its voting starts.")),
    h("li", null, h("b", null, "Vote"), h("span", null, `For, Against or Abstain while a proposal is Active. ${votesText(ctx.threshold)} lets you propose.`)));
  const you = my
    ? tiles([
      ["Your voting power", votesText(my.votes ?? 0n)],
      ["Delegated to", delegateText(env, my.delegate)],
      ["Locked (vSTRK)", my.locked === null ? "unavailable" : `${fmt(my.locked, 18, 4)} vSTRK`],
      ["STRK in wallet", my.strk === null ? "unavailable" : `${fmt(my.strk, 18, 4)} STRK`],
      ["Can propose", (my.votes ?? 0n) >= ctx.threshold ? h("span", { class: "vok sm" }, "Yes") : `needs ${votesText(ctx.threshold)}`],
    ])
    : null;
  const youActions = my ? h("div", { class: "factions gacts" },
    h("a", { class: "btn primary sm", href: "#/delegate" }, my.locked ? "Lock more STRK" : "Lock STRK and delegate"),
    h("a", { class: "btn sm", href: "#/new" }, "New proposal"))
    : h("div", { class: "factions gacts" }, connectButton("Connect wallet to see your votes", "btn sm"));
  return h("div", null,
    h("div", { class: "grid2 gtop" },
      my ? panel("Your votes", you, youActions) : panel("Who can vote", h("p", { class: "sm" }, "Anyone with delegated vSTRK. Three steps:"), steps, youActions),
      panel("Parameters", tiles([
        ["vSTRK supply", numbers && numbers.vstrk !== null ? `${fmt(numbers.vstrk, 18, 2)} vSTRK` : "unavailable"],
        ["Quorum", quorumText(ctx, quorumNow)],
        ["Proposal threshold", votesText(ctx.threshold)],
        ["Voting delay", duration(ctx.votingDelay)],
        ["Voting period", duration(ctx.votingPeriod)],
        ["Timelock delay", ctx.minDelay === null ? "unavailable" : duration(ctx.minDelay)],
      ], { cols: 3 }), h("p", { class: "faint sm" }, "Votes are vSTRK checkpoints by timestamp (VSTRKVotes). A proposal passes with more For than Against and For plus Abstain at or above the quorum."))),
    panel("Active proposals", list instanceof Error ? h("p", { class: "note err" }, `Could not read ProposalCreated logs: ${errText(list)}`)
      : active.length ? proposalList(ctx, active) : h("p", { class: "faint sm" }, "No proposal is open for voting.", list.length ? [" ", h("a", { href: "#/proposals" }, `All ${list.length} proposals`), "."] : [" ", h("a", { href: "#/new" }, "Make the first one"), "."])),
    controlsPanel(ctx, numbers, focus),
    h("div", { class: "grid2" },
      panel("Treasury (timelock)", treasury,
        h("p", { class: "faint sm" }, "The timelock holds the treasury and makes every call of a passed proposal: transfers, approvals and token streams. ",
          streamCount === null ? null : [`${group(streamCount)} token stream${streamCount === 1n ? "" : "s"} created. `, h("a", { href: "#/streams" }, "Streams"), "."])),
      panel("Protocol fees", fees)),
    panel("Contracts", contractsTable(ctx)),
  );
}

// The Governor's and timelock's own settings: changed only by a proposal (onlyGovernance, and the timelock calling itself).
const SELF_ROWS = [
  ["governor", "HyperGovernor", [["setVotingDelay, setVotingPeriod", "voting delay and period"], ["setProposalThreshold", "votes needed to propose"], ["updateQuorumNumerator", "quorum, as a share of the vSTRK supply"]], "the timelock: changes need a proposal"],
  ["timelock", "GovTimelock (treasury)", [["updateDelay", "the delay between queue and execute"], ["grantRole, revokeRole", "who proposes, cancels and executes"], ["transfer, approve", "pay or approve treasury tokens, start and stop token streams"]], "itself: changes need a proposal"],
];

/// "What governance controls": the governable contracts (build.py governable()) the timelock owns, by live
/// owner(); the GOVERNED ones are listed even before the handover. Then the Governor's and timelock's own settings.
function controlsPanel(ctx, numbers, focus) {
  const env = ctx.env;
  const owners = numbers ? numbers.owners : new Map();
  const tl = ctx.timelockEvm.toLowerCase();
  const rows = [];
  for (const g of env.cfg.governable || []) {
    const owner = owners.get(g.slug);
    const byTl = owner === tl;
    if (!byTl && !g.known) continue;
    const params = g.params.length ? h("ul", { class: "govfns" }, g.params.map(([fn, t]) => h("li", null, h("code", null, fn), `: ${t}`)))
      : h("span", { class: "sm" }, "Every owner-only function. ", g.page ? h("a", { href: `${g.page}#write` }, "Write tab") : null);
    rows.push(h("tr", { id: `gc-${g.slug}`, class: focus === g.slug ? "sel" : null },
      h("td", null, g.page ? h("a", { href: g.page }, g.name) : g.name, g.app ? h("div", { class: "faint sm gapp" }, h("a", { href: g.app }, "Open the app")) : null),
      h("td", null, params),
      h("td", null, owner ? addrView(env, owner, `${g.name} owner`) : h("span", { class: "faint" }, "unavailable"),
        owner === undefined || owner === null ? null : h("div", null, byTl ? h("span", { class: "vok sm" }, "the timelock: changes need a proposal") : h("span", { class: "faint sm" }, "not the timelock yet")))));
  }
  for (const [k, name, params, who] of SELF_ROWS) {
    const part = env.cfg.gov[k];
    rows.push(h("tr", { id: `gc-${part ? part.slug : k}`, class: focus && part && focus === part.slug ? "sel" : null },
      h("td", null, name),
      h("td", null, h("ul", { class: "govfns" }, params.map(([fn, t]) => h("li", null, h("code", null, fn), `: ${t}`)))),
      h("td", null, h("span", { class: "vok sm" }, who))));
  }
  const p = panel("What governance controls",
    h("p", { class: "faint sm" }, "Contracts whose owner() is the timelock, read live, and what a passed proposal can change on each. The list grows as more contracts move to the timelock."),
    dataTable([{ label: "Contract", role: "pri" }, { label: "What a proposal can change", role: "wide" }, "Owner"], rows),
    h("div", { class: "factions gacts" }, h("a", { class: "btn sm", href: "#/new" }, "Propose a change")));
  p.id = "gcontrols";
  return p;
}

/// Protocol fees: Morpho Blue's fee recipient, each market's fee and what the timelock holds in it; the
/// PoolManager's protocol fee controller and the fees accrued for it.
async function feesView(ctx) {
  const env = ctx.env;
  const tl = ctx.timelockEvm;
  const isTl = (a) => a && getAddress(a) === tl;
  const who = (a, label) => h("span", null, addrView(env, a, label), isTl(a) ? h("span", { class: "vok sm" }, " the timelock") : null);
  const out = [];
  if (ctx.morpho) {
    const [recipient, markets] = await Promise.all([ctx.morpho.feeRecipient().catch(() => null), marketNames(ctx)]);
    const rows = await Promise.all(markets.map(async (m) => {
      try {
        const [mk, pos] = await Promise.all([ctx.morpho.market(m.id), recipient ? ctx.morpho.position(m.id, recipient) : null]);
        const loan = m.loan;
        const assets = pos && mk.totalSupplyShares > 0n ? (pos.supplyShares * mk.totalSupplyAssets) / mk.totalSupplyShares : 0n;
        return h("tr", null, h("td", null, m.name), h("td", { class: "num" }, pct(mk.fee, 2)),
          h("td", { class: "num" }, loan ? `${fmt(assets, loan.decimals, 4)} ${loan.symbol}` : group(assets)));
      } catch (e) {
        return h("tr", null, h("td", null, m.name), h("td", { colspan: "2" }, h("span", { class: "faint" }, "unavailable")));
      }
    }));
    out.push(h("div", { class: "gfee" }, h("p", { class: "sm" }, h("b", null, "Morpho Blue"), " fee recipient: ", recipient === null ? h("span", { class: "faint" }, "unavailable") : BigInt(recipient) === 0n ? h("span", { class: "faint" }, "not set (address 0)") : who(recipient, "fee recipient")),
      rows.length ? dataTable([{ label: "Market", role: "pri" }, { label: "Fee", num: true }, { label: "Fees held by the recipient", num: true }], rows) : null));
  }
  if (ctx.poolManager) {
    const ctrl = await ctx.poolManager.protocolFeeController().catch(() => null);
    const currencies = [{ address: ZERO, symbol: "STRK", decimals: 18 }, ...ctx.treasury.filter((t) => ctx.strk !== t)];
    const accrued = await Promise.all(currencies.map((c) => ctx.poolManager.protocolFeesAccrued(c.address).catch(() => null)));
    const acc = currencies.map((c, i) => (accrued[i] ? `${fmt(accrued[i], c.decimals, 4)} ${c.symbol}` : null)).filter(Boolean);
    out.push(h("div", { class: "gfee" }, h("p", { class: "sm" }, h("b", null, "Uniswap v4 PoolManager"), " protocol fee controller: ",
      ctrl === null ? h("span", { class: "faint" }, "unavailable") : BigInt(ctrl) === 0n ? h("span", { class: "faint" }, "not set (no protocol fee can be set)") : who(ctrl, "protocol fee controller")),
    acc.length ? h("p", { class: "faint sm" }, `Accrued, collectable by the controller: ${acc.join(", ")}.`) : null));
  }
  if (!out.length) return h("p", { class: "faint sm" }, "No fee-charging contract is deployed on this network.");
  out.push(h("p", { class: "faint sm" }, "A proposal that calls setFeeRecipient (Morpho Blue) or setProtocolFeeController (PoolManager) with the timelock's address makes these fees treasury income."));
  return h("div", null, out);
}

function quorumText(ctx, q) {
  const share = ctx.qDen ? `${(Number(ctx.qNum) * 100 / Number(ctx.qDen)).toFixed(2).replace(/\.?0+$/, "")}% of vSTRK supply` : "";
  return q === null ? share : `${fmt(q, 18, 2)} votes now (${share})`;
}

async function treasuryBalances(ctx) {
  if (!ctx.treasury.length) return h("p", { class: "faint sm" }, "No treasury tokens configured.");
  const rows = await Promise.all(ctx.treasury.map(async (t) => {
    try {
      return [t.symbol, `${fmt(await t.contract.balanceOf(ctx.timelockEvm), t.decimals, 4)} ${t.symbol}`];
    } catch (e) {
      return [t.symbol, "unavailable"];
    }
  }));
  return tiles(rows);
}

function contractsTable(ctx) {
  const env = ctx.env;
  const g = env.cfg.gov;
  const ex = env.net.explorer;
  const row = (label, evm, sn) => h("tr", null, h("td", null, label),
    h("td", { class: "nowrap" }, h("span", { class: "mono", title: evm }, short(evm)), copyBtn(evm, `${label} EVM address`)),
    h("td", { class: "nowrap" }, sn ? [ex ? h("a", { class: "mono", href: `${ex}/contract/${F.hex64(sn)}`, target: "_blank", rel: "noopener" }, short(F.hex64(sn))) : h("span", { class: "mono" }, short(F.hex64(sn))), copyBtn(F.hex64(sn), `${label} Starknet address`)] : h("span", { class: "faint" }, "-")));
  const rows = [
    row(`Governor (${ctx.name})`, g.governor.evm, g.governor.address),
    row("Timelock", ctx.timelockEvm, g.timelock && g.timelock.address),
    row("Votes (VSTRKVotes)", ctx.votesEvm, g.votes && g.votes.address),
    ...(g.streams ? [row("TokenStreams", g.streams.evm, g.streams.address)] : []),
    ...(ctx.vstrk ? [row("vSTRK (native)", "0x" + (ctx.vstrk & LOW160).toString(16).padStart(40, "0"), ctx.vstrk)] : []),
  ];
  return dataTable([{ label: "Contract", role: "pri" }, "EVM address", "Starknet address"], rows);
}

async function proposalsView(ctx) {
  const list = await ensureProposals(ctx);
  const counts = {};
  for (const pr of list) counts[STATES[pr.state]] = (counts[STATES[pr.state]] || 0) + 1;
  return h("div", null, panel("Proposals",
    h("div", { class: "factions gacts" }, h("a", { class: "btn primary sm", href: "#/new" }, "New proposal"),
      h("span", { class: "faint sm" }, list.length ? Object.entries(counts).map(([k, v]) => `${v} ${k}`).join(" · ") : "")),
    proposalList(ctx, list)));
}

// ---------------------------------------------------------------- one proposal

async function proposalView(ctx, idText, rerender) {
  const env = ctx.env;
  let id;
  try {
    id = BigInt(idText);
  } catch (e) {
    return h("p", { class: "note err" }, "Not a proposal id.");
  }
  await ensureProposals(ctx);
  const pr = ctx.proposals.get(id.toString());
  if (!pr) return emptyState({ icon: "alert", title: "Proposal not found", text: `No proposal ${shortId(id)} in the Governor's ProposalCreated logs.`, action: { label: "All proposals", href: "#/proposals" } });
  await ctx.refreshClock();
  await readProposal(ctx, pr);
  const g = ctx.governor;
  const from = env.cfg.gov.governor.deploy_block || 0;
  const me = account(env);
  const [votesLogs, lifeLogs, hasVoted, myPower, markets] = await Promise.all([
    g.queryFilter(g.filters.VoteCast(), from, "latest").then((ls) => ls.filter((l) => l.args.proposalId === id)).catch(() => null),
    Promise.all(["ProposalQueued", "ProposalExecuted", "ProposalCanceled"].map((n) => g.queryFilter(g.filters[n](), from, "latest").then((ls) => ls.find((l) => l.args.proposalId === id) || null).catch(() => null))),
    me ? g.hasVoted(id, me).catch(() => null) : null,
    me ? (pr.voteStart < ctx.now ? myPastVotes(ctx, pr.voteStart) : myVotes(ctx).then((v) => v && v.votes)).catch(() => null) : null,
    marketNames(ctx),
  ]);
  const st = STATES[pr.state];
  const descHash = textHash(pr.description);
  const args = [pr.targets, pr.values, pr.calldatas, descHash];

  // Results and quorum.
  const total = pr.for + pr.against + pr.abstain;
  const share = (v) => (total === 0n ? "0%" : `${(Number((v * 1000000n) / total) / 10000).toFixed(2)}%`);
  const resRow = (label, v, cls) => h("div", { class: "gres-row" },
    h("div", { class: "gres-h" }, h("span", null, label), h("span", { class: "num" }, `${fmt(v, 18, 4)} · ${share(v)}`)),
    h("div", { class: "gbar one" }, h("span", { class: cls, style: `width:${total === 0n ? 0 : Number((v * 10000n) / total) / 100}%` })));
  const qCount = pr.for + pr.abstain;
  const qPct = pr.quorum ? Math.min(100, Number((qCount * 10000n) / (pr.quorum || 1n)) / 100) : 0;
  const results = panel("Results",
    resRow("For", pr.for, "f"), resRow("Against", pr.against, "a"), resRow("Abstain", pr.abstain, "x"),
    h("div", { class: "gquorum" },
      h("div", { class: "gres-h" }, h("b", { class: "gq-line" }, pr.quorum === null ? "Quorum: set when voting starts"
        : `Quorum: ${fmt(qCount, 18, 2)} of ${fmt(pr.quorum, 18, 2)} votes (${qCount >= pr.quorum ? "reached" : "not reached"})`)),
      h("div", { class: "gbar one" }, h("span", { class: qCount >= (pr.quorum ?? 1n << 255n) ? "f" : "q", style: `width:${qPct}%` })),
      pr.quorum === null ? null : h("p", { class: "faint sm" }, qCount >= pr.quorum ? "For and Abstain votes count toward the quorum." : `${fmt(pr.quorum - qCount, 18, 2)} more For or Abstain votes needed.`)));

  // Your vote.
  const vote = voteBox(ctx, pr, { hasVoted, myPower, votesLogs, me }, rerender);

  // Lifecycle actions.
  const acts = h("div", { class: "factions" });
  const runGov = async (label, fn, callLabel) => {
    const rc = await runBatch(env, ctx.out, label, [await callOf(g, fn, args, callLabel)], ctx.iface);
    if (rc) rerender();
  };
  if (st === "Succeeded") {
    acts.append(action("Queue", ctx.out, () => runGov(`queue proposal ${pr.num}`, "queue", `Governor.queue(${pr.targets.length} actions, descriptionHash)`)));
    acts.append(h("span", { class: "faint sm" }, `Queuing schedules the actions on the timelock; they can run ${duration(ctx.minDelay ?? 0n)} later.`));
  }
  if (st === "Queued") {
    const ready = pr.eta <= ctx.now;
    const b = action("Execute", ctx.out, () => runGov(`execute proposal ${pr.num}`, "execute", `Governor.execute(${pr.targets.length} actions, descriptionHash)`));
    b.disabled = !ready;
    acts.append(b, h("span", { class: "faint sm" }, ready ? "The timelock delay has passed: anyone can execute." : `Executable ${rel(pr.eta, ctx.now)} (${when(pr.eta)}).`));
  }
  if (st === "Pending" && me && getAddress(pr.proposer) === getAddress(me)) {
    acts.append(action("Cancel proposal", ctx.out, () => runGov(`cancel proposal ${pr.num}`, "cancel", "Governor.cancel(...)"), "btn sm"),
      h("span", { class: "faint sm" }, "The proposer can cancel until voting starts."));
  }

  // Timeline: created, voting, outcome, queued, executed; each with its time and, once it happened, the transaction.
  const [queued, executed, canceled] = lifeLogs;
  const tsOf = async (l) => {
    if (!l) return null;
    try { const b = await ctx.provider.getBlock(l.blockNumber); return b ? BigInt(b.timestamp) : null; } catch (e) { return null; }
  };
  const [tCreated, tQueued, tExecuted, tCanceled] = await Promise.all([{ blockNumber: pr.block }, queued, executed, canceled].map(tsOf));
  const txLink = (l) => (l && env.net.explorer ? h("a", { class: "mono sm", href: `${env.net.explorer}/tx/${l.transactionHash}`, target: "_blank", rel: "noopener" }, `tx ${short(l.transactionHash)}`) : null);
  const at = (t) => `${when(t)} (${rel(t, ctx.now)})`;
  const passed = ["Succeeded", "Queued", "Executed"].includes(st);
  const steps = [
    ["Created", tCreated ? `${when(tCreated)}, block ${group(pr.block)}` : `block ${group(pr.block)}`, "done", pr.tx ? txLink({ transactionHash: pr.tx }) : null],
    [ctx.now >= pr.voteStart ? "Voting opened" : "Voting opens", at(pr.voteStart), ctx.now >= pr.voteStart ? "done" : st === "Pending" ? "cur" : null],
    ...(st === "Canceled" ? [["Canceled", tCanceled ? when(tCanceled) : "", "bad", txLink(canceled)]]
      : st === "Active" ? [["Voting closes", at(pr.voteEnd), "cur"]]
        : st === "Pending" ? [["Voting closes", at(pr.voteEnd), null]]
          : passed ? [["Succeeded", `voting closed ${at(pr.voteEnd)}`, "done"]]
            : [[st, `${at(pr.voteEnd)}: ${defeatReason(pr)}`, "bad"]]),
    ...(st === "Canceled" || st === "Defeated" || st === "Expired" ? []
      : [["Queued", queued ? (tQueued ? when(tQueued) : "") : st === "Succeeded" ? "ready to queue: anyone can" : "after the vote passes", queued ? "done" : st === "Succeeded" ? "cur" : null, txLink(queued)],
        ["Executed", executed ? (tExecuted ? when(tExecuted) : "") : queued && pr.eta ? `${pr.eta <= ctx.now ? "executable since" : "executable"} ${when(pr.eta)} (${rel(pr.eta, ctx.now)})` : `${duration(ctx.minDelay ?? 0n)} after queuing`,
          executed ? "done" : st === "Queued" ? "cur" : null, txLink(executed)]]),
  ];
  const timeline = h("ol", { class: "gtime" }, steps.map(([t, d, cls, link]) => h("li", { class: cls }, h("b", null, t), d ? h("span", { class: "faint sm" }, d) : null, link)));

  // Actions decoded.
  const tokens = ctx.tokens;
  const actionsList = h("ol", { class: "gactions" }, pr.targets.map((t, i) => actionItem(ctx, tokens, t, pr.values[i], pr.calldatas[i], markets)));

  // Votes cast.
  const voters = votesLogs === null ? h("p", { class: "note err" }, "Could not read VoteCast logs.")
    : !votesLogs.length ? h("p", { class: "faint sm" }, "No votes yet.")
      : dataTable([{ label: "Voter", role: "pri" }, { label: "Vote", role: "tag" }, { label: "Votes", num: true }, { label: "Reason", role: "wide" }], [...votesLogs].sort((a, b) => (b.args.weight > a.args.weight ? 1 : -1)).map((l) => h("tr", null,
          h("td", null, h("span", { class: "mono", title: l.args.voter }, short(l.args.voter)), me && getAddress(l.args.voter) === getAddress(me) ? h("span", { class: "faint sm" }, " (you)") : null),
          h("td", null, h("span", { class: `gsup s${l.args.support}` }, SUPPORT[Number(l.args.support)] || String(l.args.support))),
          h("td", { class: "num" }, fmt(l.args.weight, 18, 4)),
          h("td", { class: "greason" }, l.args.reason || h("span", { class: "faint" }, "-")))));

  return h("div", { class: "gdetail-wrap" },
    h("p", { class: "sm" }, h("a", { href: "#/proposals" }, "All proposals")),
    h("div", { class: "gphead" },
      h("div", { class: "gp-head" }, statePill(pr.state), h("span", { class: "faint sm" }, timeText(ctx, pr))),
      h("h2", { class: "gptitle" }, pr.title),
      h("p", { class: "faint sm" }, `Proposal ${pr.num} · proposed by `, h("span", { class: "mono", title: pr.proposer }, ctx.nameOf(pr.proposer)),
        me && getAddress(pr.proposer) === getAddress(me) ? " (you)" : null, " · ", `${pr.targets.length} action${pr.targets.length === 1 ? "" : "s"}`),
      h("details", { class: "gid" }, h("summary", null, "Proposal id"),
        h("p", { class: "mono sm" }, id.toString(), copyBtn(id.toString(), "proposal id")),
        h("p", { class: "faint sm" }, "The Governor's id: keccak256 of the targets, values, calldatas and description hash."))),
    h("div", { class: "gdetail" },
      h("div", { class: "gcol" },
        cls(panel("Description", pr.body ? h("div", { class: "gdesc" }, pr.body) : h("p", { class: "faint sm" }, "No description beyond the title.")), "g-desc"),
        cls(panel("Actions", h("p", { class: "faint sm" }, "Calls the timelock makes, in order, when the proposal is executed."), actionsList), "g-acts"),
        cls(panel("Votes", voters), "g-votes")),
      h("div", { class: "gcol gside" },
        cls(vote, "g-vote"), cls(results, "g-results"),
        cls(panel("Status", timeline, acts), "g-status"))));
}

/// Add a class to a panel (the proposal page orders its panels by class on phones).
const cls = (el, c) => { el.classList.add(c); return el; };

/// Morpho market names by params, for setFee.
async function marketNames(ctx) {
  if (ctx.markets) return ctx.markets;
  ctx.markets = [];
  if (!ctx.morpho) return ctx.markets;
  try {
    const from = (ctx.env.cfg.owned.morpho || {}).deploy_block || 0;
    const logs = await ctx.morpho.queryFilter(ctx.morpho.filters.CreateMarket(), from, "latest");
    ctx.markets = await Promise.all(logs.map(async (l) => {
      const mp = l.args.marketParams;
      const [loan, coll] = await Promise.all([tokenInfo(ctx.env, mp.loanToken).catch(() => null), tokenInfo(ctx.env, mp.collateralToken).catch(() => null)]);
      const params = [mp.loanToken, mp.collateralToken, mp.oracle, mp.irm, mp.lltv];
      return { id: l.args.id, params, loan, name: `${coll ? coll.symbol : short(mp.collateralToken)} / ${loan ? loan.symbol : short(mp.loanToken)} (LLTV ${pct(mp.lltv, 2)})` };
    }));
  } catch (e) { /* no market names */ }
  return ctx.markets;
}

/// The governed contract's name, linked to its app or registry page (else Voyager) when the site knows it.
function targetLink(env, target, name) {
  const k = (env.cfg.known || {})[String(target).toLowerCase()];
  const url = k && (k.url || k.app);
  return url ? h("a", { href: url }, name) : h("span", null, name);
}

export function actionItem(ctx, tokens, target, value, data, markets) {
  const marketName = (mp) => {
    const m = (markets || []).find((x) => x.params.every((v, i) => String(v).toLowerCase() === String(mp[i]).toLowerCase()));
    return m ? m.name : null;
  };
  const d = decodeAction(ctx.known, tokens, target, value, data, { marketName, nameOf: ctx.nameOf });
  const fnName = d.fn ? d.name.replace(/\(.*$/, "") : null;
  const headline = d.note || (d.fn ? `Call ${fnName} on ${d.targetName || short(d.target)}` : `Call ${d.targetName || short(d.target)} with undecoded calldata`);
  return h("li", { class: "gaction" },
    h("p", { class: "gact-t" }, headline),
    h("div", { class: "gact-h faint sm" },
      targetLink(ctx.env, d.target, d.targetName || "Contract"), h("span", { class: "mono", title: d.target }, short(d.target)),
      d.fn ? h("code", { class: "gfn" }, fnName) : h("span", null, "calldata not decoded"),
      d.value ? h("span", null, `+ ${fmt(d.value, 18)} STRK`) : null),
    h("details", { class: "rawd" }, h("summary", null, d.fn ? "Arguments and calldata" : "Calldata"),
      d.fn ? h("dl", { class: "tup gargs" }, d.args.flatMap(([k, v]) => [h("dt", null, k), h("dd", { class: "mono sm" }, v)])) : null,
      h("code", { class: "raw" }, d.raw)));
}

function voteBox(ctx, pr, { hasVoted, myPower, votesLogs, me }, rerender) {
  const env = ctx.env;
  const st = STATES[pr.state];
  const mine = votesLogs && me ? votesLogs.find((l) => getAddress(l.args.voter) === getAddress(me)) : null;
  if (!me) return panel("Your vote", emptyState({ icon: "wallet", text: st === "Active" ? "Connect a Starknet wallet to vote." : "Connect a Starknet wallet to see your votes.", action: connectButton(st === "Active" ? "Connect wallet to vote" : "Connect wallet") }));
  const power = myPower === null || myPower === undefined ? null : myPower;
  const powerLine = h("p", { class: "sm" }, pr.voteStart < ctx.now ? "Your votes at the snapshot: " : "Your votes now (counted at the snapshot): ",
    h("b", { class: "num" }, power === null ? "unavailable" : fmt(power, 18, 4)));
  if (hasVoted || mine) {
    return panel("Your vote", h("p", { class: "vok sm" }, mine ? `You voted ${SUPPORT[Number(mine.args.support)]} with ${fmt(mine.args.weight, 18, 4)} votes.` : "You have voted."),
      mine && mine.args.reason ? h("p", { class: "sm greason" }, mine.args.reason) : null);
  }
  if (st === "Pending") {
    return panel("Your vote", powerLine, h("p", { class: "faint sm" }, `Voting opens ${rel(pr.voteStart, ctx.now)}. Votes count as delegated at that moment: `, h("a", { href: "#/delegate" }, "lock STRK and delegate"), " before then."));
  }
  if (st !== "Active") return panel("Your vote", powerLine, h("p", { class: "faint sm" }, "Voting is closed."));
  const choice = h("div", { class: "gchoices", role: "radiogroup", "aria-label": "Vote" });
  const name = `v${pr.id.toString().slice(0, 8)}`;
  [[1, "For"], [0, "Against"], [2, "Abstain"]].forEach(([v, t], i) => {
    choice.append(h("label", { class: `gchoice s${v}` }, h("input", { type: "radio", name, value: String(v), checked: i === 0 ? true : null }), h("span", null, t)));
  });
  const reason = h("textarea", { class: "gta", rows: "3", placeholder: "Reason (optional, stored on-chain in the VoteCast event)", "aria-label": "Reason" });
  const btn = action("Cast vote", ctx.out, async () => {
    const support = Number(choice.querySelector("input:checked").value);
    const r = reason.value.trim();
    const call = r
      ? await callOf(ctx.governor, "castVoteWithReason", [pr.id, support, r], `Governor.castVoteWithReason(${shortId(pr.id)}, ${SUPPORT[support]}, "${r.length > 40 ? r.slice(0, 40) + "…" : r}")`)
      : await callOf(ctx.governor, "castVote", [pr.id, support], `Governor.castVote(${shortId(pr.id)}, ${SUPPORT[support]})`);
    if (!(await confirmDialog({ title: `Vote ${SUPPORT[support]} on proposal ${pr.num}?`, confirm: `Vote ${SUPPORT[support]}`,
      body: [h("p", null, "A vote is final: it cannot be changed or withdrawn once it is in a block."), r ? h("p", { class: "faint sm" }, `Reason, stored on-chain: "${r}"`) : null] }))) return;
    const rc = await runBatch(env, ctx.out, `vote ${SUPPORT[support]} on proposal ${pr.num}`, [call], ctx.iface,
      { done: `Your ${SUPPORT[support]} vote is counted.` });
    if (rc) rerender();
  });
  if (power === 0n) {
    return panel("Your vote", powerLine, h("p", { class: "faint sm" }, "You had no delegated vSTRK at the snapshot, so a vote would count 0. Lock and delegate now to vote on later proposals: ", h("a", { href: "#/delegate" }, "Lock and delegate"), "."),
      choice, reason, h("div", { class: "factions" }, btn));
  }
  return panel("Your vote", powerLine, choice, reason, h("div", { class: "factions" }, btn));
}

// ---------------------------------------------------------------- lock and delegate

/// A Starknet address field (felt): vSTRK delegates are Starknet accounts.
function starknetInput(label) {
  const f = input({ label, hint: "Starknet address", placeholder: "0x...", mono: true });
  f.get = () => {
    const t = f.el.value.trim();
    if (!/^0x[0-9a-fA-F]{1,64}$/.test(t) || BigInt(t) >= F.P) {
      f.el.setAttribute("aria-invalid", "true");
      throw new Error(`${label}: enter a Starknet address (0x and up to 64 hex digits)`);
    }
    return BigInt(t);
  };
  f.el.addEventListener("input", () => f.el.removeAttribute("aria-invalid"));
  return f;
}

async function delegateView(ctx, rerender) {
  const env = ctx.env;
  if (!ctx.vstrk || !ctx.strkSn) return h("p", { class: "note err" }, "vSTRK or STRK could not be resolved on this network: VSTRKVotes.VSTRK() or the registry's value token is missing.");
  const my = await myVotes(ctx).catch(() => null);
  const stats = my
    ? tiles([
      ["STRK in wallet", `${fmt(my.strk ?? 0n, 18, 4)} STRK`],
      ["Locked (vSTRK)", `${fmt(my.locked ?? 0n, 18, 4)} vSTRK`],
      ["Voting power", votesText(my.votes ?? 0n)],
      ["Delegated to", delegateText(env, my.delegate)],
    ])
    : emptyState({ icon: "wallet", text: "Connect a Starknet wallet to lock STRK and delegate.", action: connectButton() });
  const strkHex = F.hex64(ctx.strkSn), vHex = F.hex64(ctx.vstrk);
  const who = (d) => (d === meSn(env) ? "you" : short(F.hex64(d)));

  // Lock and delegate.
  const amt = amountInput("Amount", async () => 18, async () => (my ? my.strk : null));
  const to = h("select", { "aria-label": "Delegate to" }, h("option", { value: "self" }, "Myself"), h("option", { value: "other" }, "Another Starknet address"));
  const toWrap = h("div", { class: "fld" }, h("label", null, h("span", { class: "pn" }, "Delegate to")), to);
  const other = starknetInput("delegate");
  other.wrap.hidden = true;
  to.addEventListener("change", () => { other.wrap.hidden = to.value !== "other"; });
  const delegateeOf = (sel, field) => (sel.value === "self" ? meSn(env) : field.get());
  const lockBtn = action("Lock and delegate", ctx.out, async () => {
    if (!meSn(env)) throw new Error("connect a Starknet wallet first");
    const v = await amt.get();
    if (v === 0n) throw new Error("amount: enter more than 0");
    const d = delegateeOf(to, other);
    const rc = await runStarknet(env, ctx.out, `lock ${fmt(v, 18)} STRK and delegate to ${who(d)}`, [{
      contract_address: strkHex, entry_point: "lock_and_delegate", calldata: [d, v & ((1n << 128n) - 1n), v >> 128n].map(F.hex),
      label: `STRK.lock_and_delegate(${who(d)}, ${fmt(v, 18)} STRK)`,
    }], { done: `${fmt(v, 18)} STRK locked as vSTRK; its votes go to ${who(d)} from the next proposal on.`, next: { label: "See proposals", href: "#/proposals" } });
    if (rc) rerender();
  });

  // Change delegate (vSTRK delegate).
  const to2 = h("select", { "aria-label": "New delegate" }, h("option", { value: "self" }, "Myself"), h("option", { value: "other" }, "Another Starknet address"));
  const other2 = starknetInput("delegate");
  other2.wrap.hidden = true;
  to2.addEventListener("change", () => { other2.wrap.hidden = to2.value !== "other"; });
  const delBtn = action("Delegate", ctx.out, async () => {
    if (!meSn(env)) throw new Error("connect a Starknet wallet first");
    const d = delegateeOf(to2, other2);
    const rc = await runStarknet(env, ctx.out, `delegate vSTRK votes to ${who(d)}`, [{ contract_address: vHex, entry_point: "delegate", calldata: [F.hex(d)], label: `vSTRK.delegate(${who(d)})` }]);
    if (rc) rerender();
  }, "btn sm");

  // Unlock.
  const un = amountInput("Amount", async () => 18, async () => (my ? my.locked : null));
  const unBtn = action("Unlock", ctx.out, async () => {
    const v = await un.get();
    if (v === 0n) throw new Error("amount: enter more than 0");
    const rc = await runStarknet(env, ctx.out, `unlock ${fmt(v, 18)} vSTRK`, [{ contract_address: vHex, entry_point: "unlock", calldata: [v & ((1n << 128n) - 1n), v >> 128n].map(F.hex), label: `vSTRK.unlock(${fmt(v, 18)} STRK)` }]);
    if (rc) rerender();
  }, "btn sm");

  const form = (title, kids, note) => panel(title, h("div", { class: "fform" }, ...kids), note ? h("p", { class: "faint sm" }, note) : null);
  return h("div", null,
    panel("Your vSTRK", stats,
      h("p", { class: "faint sm" }, "Votes are locked STRK (vSTRK, Starknet's native voting token) that is delegated: to yourself or to someone who votes for you. A proposal counts the votes delegated at its snapshot, when voting starts.")),
    h("div", { class: "grid2 aforms" },
      form("Lock STRK and delegate", [amt.wrap, toWrap, other.wrap, h("div", { class: "factions" }, lockBtn)],
        "One Starknet transaction: STRK.lock_and_delegate(delegate, amount) on the STRK token. The STRK moves into vSTRK and stays yours; unlock returns it."),
      h("div", null,
        form("Change delegate", [h("div", { class: "fld" }, h("label", null, h("span", { class: "pn" }, "Delegate to")), to2), other2.wrap, h("div", { class: "factions" }, delBtn)],
          "vSTRK.delegate(delegate): moves the votes of all your locked STRK."),
        form("Unlock", [un.wrap, h("div", { class: "factions" }, unBtn)],
          "vSTRK.unlock(amount): returns STRK to your wallet and removes its votes."))));
}

export { ERR_ABI, ALL_ERRORS, myVotes, marketNames, ensureProposals, ZERO };
