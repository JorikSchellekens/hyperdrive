// ENS app: search .eth names with availability and yearly rent (value token
// and USD), the commit, wait, register flow of ETHRegistrarController, "My
// names" with expiry and renewal, and a name page (profile, records,
// ownership, permissions) with record editing through the PublicResolver and
// the primary name through the ReverseRegistrar. ethers v6 over the EIP-1193
// provider. Routes live in the URL hash: #/, #/my, #/name/<name>[/<tab>],
// #/register/<name>.
//
// Contracts come from the page config (build.py: site data, else registry
// state). Without a PublicResolver, names register with resolver 0 and no
// records, and the page says records need the resolver.

import { Contract, Interface, getAddress, ZeroAddress, ZeroHash } from "ethers";
import {
  h, ethersOf, account, fmt, tiles, emptyState, connectButton, skeleton, panel, stackTable, input, addressInput, runBatch, callOf, action, errText, addrView, short, group, copyBtn, duration,
} from "./common.js";
import {
  YEAR, TEXT_KEYS, round18, usdText, parseName, strlen, labelhash, namehash, reverseNode, dnsDecode, fuseList, nameStatus, withMargin, usdOf, phase, dateText, randomSecret, PendingStore, MARGIN_BPS,
  affordability, clockText, avatarSvg,
} from "./ens-lib.js";

const ERRORS = [
  "error CommitmentTooNew(bytes32 commitment)", "error CommitmentTooOld(bytes32 commitment)", "error DurationTooShort(uint256 duration)", "error InsufficientValue()",
  "error NameNotAvailable(string name)", "error ResolverRequiredWhenDataSupplied()", "error UnexpiredCommitmentExists(bytes32 commitment)",
  "error Unauthorised(bytes32 node, address addr)", "error OperationProhibited(bytes32 node)", "error IncorrectTargetOwner(address owner)",
];
const REG_ARGS = "string name, address owner, uint256 duration, bytes32 secret, address resolver, bytes[] data, bool reverseRecord, uint16 ownerControlledFuses";
const CONTROLLER_ABI = [
  "function available(string name) view returns (bool)",
  "function rentPrice(string name, uint256 duration) view returns (tuple(uint256 base, uint256 premium))",
  `function makeCommitment(${REG_ARGS}) pure returns (bytes32)`,
  "function commit(bytes32 commitment)",
  "function commitments(bytes32) view returns (uint256)",
  `function register(${REG_ARGS}) payable`,
  "function renew(string name, uint256 duration) payable",
  "function minCommitmentAge() view returns (uint256)",
  "function maxCommitmentAge() view returns (uint256)",
  "function MIN_REGISTRATION_DURATION() view returns (uint256)",
  "function prices() view returns (address)",
  "event NameRegistered(string name, bytes32 indexed label, address indexed owner, uint256 baseCost, uint256 premium, uint256 expires)",
  "event NameRenewed(string name, bytes32 indexed label, uint256 cost, uint256 expires)",
  ...ERRORS,
];
const ORACLE_ABI = [
  "function usdOracle() view returns (address)",
  "function price1Letter() view returns (uint256)", "function price2Letter() view returns (uint256)", "function price3Letter() view returns (uint256)",
  "function price4Letter() view returns (uint256)", "function price5Letter() view returns (uint256)",
];
const AGG_ABI = ["function latestAnswer() view returns (int256)"];
const BASE_ABI = [
  "function nameExpires(uint256 id) view returns (uint256)", "function GRACE_PERIOD() view returns (uint256)", "function ownerOf(uint256 id) view returns (address)",
  "event Transfer(address indexed from, address indexed to, uint256 indexed tokenId)",
];
const WRAPPER_ABI = [
  "function ownerOf(uint256 id) view returns (address)", "function getData(uint256 id) view returns (address owner, uint32 fuses, uint64 expiry)",
  "function names(bytes32 node) view returns (bytes)", "function setResolver(bytes32 node, address resolver)",
  "event TransferSingle(address indexed operator, address indexed from, address indexed to, uint256 id, uint256 value)",
  ...ERRORS,
];
const REGISTRY_ABI = ["function owner(bytes32 node) view returns (address)", "function resolver(bytes32 node) view returns (address)", "function setResolver(bytes32 node, address resolver)"];
const REVERSE_ABI = ["function setNameForAddr(address addr, address owner, address resolver, string name) returns (bytes32)", "function defaultResolver() view returns (address)"];
const RESOLVER_ABI = [
  "function addr(bytes32 node) view returns (address)", "function text(bytes32 node, string key) view returns (string)", "function name(bytes32 node) view returns (string)",
  "function setAddr(bytes32 node, address a)", "function setText(bytes32 node, string key, string value)", "function multicall(bytes[] data) returns (bytes[])",
  "event TextChanged(bytes32 indexed node, string indexed indexedKey, string key, string value)",
];
const IFACE = new Interface([...CONTROLLER_ABI, ...WRAPPER_ABI.filter((x) => x.startsWith("function"))]);
const RIFACE = new Interface(RESOLVER_ABI);
// The Starknet Foundation's Sepolia faucet (STRK for gas and rent).
const STRK_FAUCET = "https://faucet.starknet.io";

/// A name's deterministic avatar (ens-lib avatarSvg).
const av = (name, size = 40, cls = "ens-av") => h("span", { class: cls, style: `width:${size}px;height:${size}px`, html: avatarSvg(name, size) });

/// Text records shown as links: [key, href(value)].
const LINKS = {
  url: (v) => (/^https?:\/\//i.test(v) ? v : null),
  "com.twitter": (v) => `https://x.com/${encodeURIComponent(v.replace(/^@/, ""))}`,
  "com.github": (v) => `https://github.com/${encodeURIComponent(v)}`,
  email: (v) => (/^[^@\s]+@[^@\s]+$/.test(v) ? `mailto:${v}` : null),
};

export async function mount(box, env) {
  const C = env.cfg.ens || {};
  const p = ethersOf(env);
  const sym = env.cfg.value_symbol || "STRK";
  const at = (k, abi) => (C[k] && C[k].evm ? new Contract(C[k].evm, abi, p) : null);
  const k = {
    controller: at("controller", CONTROLLER_ABI), registry: at("registry", REGISTRY_ABI), base: at("baseRegistrar", BASE_ABI),
    wrapper: at("nameWrapper", WRAPPER_ABI), reverse: at("reverseRegistrar", REVERSE_ABI), resolver: at("publicResolver", RESOLVER_ABI),
  };
  const missing = [["registry", "ENSRegistry"], ["baseRegistrar", "BaseRegistrarImplementation"], ["nameWrapper", "NameWrapper"]].filter(([x]) => !(C[x] && C[x].evm));
  if (missing.length) {
    box.replaceChildren(panel("ENS", h("p", { class: "note err" }, `Not deployed on this network yet: ${missing.map((x) => x[1]).join(", ")}. The app needs them to register and read names.`)));
    return;
  }
  const PR = k.resolver ? getAddress(C.publicResolver.evm) : null;
  const store = new PendingStore(window.localStorage, `hd-ens-pending:${env.net.chain_id}:${C.controller.evm.toLowerCase()}`);
  const fromBlock = C.controller.deploy_block || 0;

  // ------------------------------------------------------------ shared reads

  let infoP = null;
  /// Constants and the oracle: commitment ages, minimum duration, grace period, rent table, STRK/USD.
  const info = () => (infoP ||= (async () => {
    const [minAge, maxAge, minDuration, grace, oracleAddr] = await Promise.all([
      k.controller.minCommitmentAge(), k.controller.maxCommitmentAge(), k.controller.MIN_REGISTRATION_DURATION(),
      k.base ? k.base.GRACE_PERIOD().catch(() => null) : null, k.controller.prices().catch(() => null)]);
    const r = { minAge, maxAge, minDuration, grace, rents: null, answer: null, oracleErr: null, oracle: oracleAddr };
    if (oracleAddr) {
      const o = new Contract(oracleAddr, ORACLE_ABI, p);
      try {
        r.rents = await Promise.all([o.price1Letter(), o.price2Letter(), o.price3Letter(), o.price4Letter(), o.price5Letter()]);
      } catch (e) { /* shown as unavailable */ }
      try {
        r.aggregator = await o.usdOracle();
        r.answer = await new Contract(r.aggregator, AGG_ABI, p).latestAnswer();
        if (r.answer <= 0n) { r.oracleErr = `latestAnswer() is ${r.answer}`; r.answer = null; }
      } catch (e) {
        r.oracleErr = errText(e);
      }
    }
    return r;
  })());
  info().catch(() => { infoP = null; });

  let clock = null;
  /// Chain time: the latest block's timestamp, advanced by the local clock since it was read.
  const now = async (fresh) => {
    if (fresh || !clock || Date.now() - clock.at > 30000) {
      const b = await p.getBlock("latest");
      clock = { ts: BigInt(b.timestamp), at: Date.now() };
    }
    return clock.ts + BigInt(Math.floor((Date.now() - clock.at) / 1000));
  };

  let regsP = null;
  /// Every NameRegistered log of the controller, oldest first: { name, label, owner, expires, block, tx }.
  const regs = () => {
    if (!regsP) {
      regsP = k.controller.queryFilter(k.controller.filters.NameRegistered(), fromBlock, "latest").then((logs) =>
        logs.map((l) => ({ name: l.args.name, label: l.args.label, owner: l.args.owner, baseCost: l.args.baseCost, premium: l.args.premium, expires: l.args.expires, block: l.blockNumber, tx: l.transactionHash })));
      regsP.catch(() => { regsP = null; });
    }
    return regsP;
  };
  const refresh = () => { regsP = null; };

  const usd = (wei, i) => (i.answer ? usdText(usdOf(wei, i.answer)) : null);
  /// Value token amounts as the user reads them: 4 decimals, rounded.
  const tok = (wei) => `${fmt(round18(wei, 4), 18, 4)} ${sym}`;
  const money = (wei, i) => h("span", { class: "num" }, tok(wei), usd(wei, i) ? h("span", { class: "faint" }, ` (${usd(wei, i)})`) : null);
  const oracleNote = (i) => (i.answer ? null : h("p", { class: "note err" }, `The ${sym}/USD price feed did not answer${i.oracleErr ? ` (${i.oracleErr})` : ""}. Rent is priced in USD and converted at that feed, so prices and registration are unavailable until it answers.`));
  const me = () => account(env);
  /// Time spans for expiries: whole days above 2 days.
  const span = (s) => (s >= 172800n ? `${group(s / 86400n)} d` : duration(s));
  const wrapperAddr = C.nameWrapper && C.nameWrapper.evm ? getAddress(C.nameWrapper.evm) : null;

  /// One .eth name's chain state. `n` from parseName.
  const loadName = async (n) => {
    const node = namehash(n.name);
    const r = { ...n, node, owner: null, resolver: ZeroAddress, wrapped: false, fuses: 0n, records: null };
    const [i, t] = await Promise.all([info(), now()]);
    if (k.registry) {
      const [o, res] = await Promise.all([k.registry.owner(node), k.registry.resolver(node)]);
      r.regOwner = o;
      r.resolver = res;
      r.wrapped = wrapperAddr !== null && o === wrapperAddr;
    }
    if (r.wrapped) {
      const d = await k.wrapper.getData(BigInt(node));
      r.owner = d.owner === ZeroAddress ? null : d.owner;
      r.fuses = d.fuses;
      r.wrapExpiry = d.expiry;
    } else if (r.regOwner && r.regOwner !== ZeroAddress) r.owner = r.regOwner;
    if (n.eth2ld && k.base) {
      const id = BigInt(labelhash(n.label));
      r.expires = await k.base.nameExpires(id);
      r.registrant = await k.base.ownerOf(id).catch(() => null);
      r.status = nameStatus(r.expires, i.grace ?? 0n, t);
      r.available = await k.controller.available(n.label);
    } else {
      r.status = r.owner ? "registered" : "unregistered";
    }
    r.manager = r.owner;
    r.mine = !!(me() && r.owner && r.owner.toLowerCase() === me().toLowerCase());
    if (r.resolver !== ZeroAddress) r.records = await readRecords(r.resolver, node);
    return r;
  };

  const readRecords = async (resolverAddr, node) => {
    const res = new Contract(resolverAddr, RESOLVER_ABI, p);
    const keys = TEXT_KEYS.map(([key]) => key);
    try {
      const logs = await res.queryFilter(res.filters.TextChanged(node), fromBlock, "latest");
      for (const l of logs) if (l.args && !keys.includes(l.args.key)) keys.push(l.args.key);
    } catch (e) { /* the standard keys only */ }
    const [addr, texts] = await Promise.all([
      res.getFunction("addr").staticCall(node).catch(() => null),
      Promise.all(keys.map((key) => res.text(node, key).catch(() => ""))),
    ]);
    return { addr: addr && addr !== ZeroAddress ? addr : null, texts: keys.map((key, j) => [key, texts[j]]).filter(([, v]) => v) };
  };

  /// The account's primary name (reverse record), checked against the forward address record.
  const primaryOf = async (a) => {
    if (!k.registry) return null;
    const rn = reverseNode(a);
    const res = await k.registry.resolver(rn);
    if (res === ZeroAddress) return null;
    const nm = await new Contract(res, RESOLVER_ABI, p).getFunction("name").staticCall(rn).catch(() => "");
    if (!nm) return null;
    let forward = null;
    try {
      const fr = await k.registry.resolver(namehash(nm));
      if (fr !== ZeroAddress) forward = await new Contract(fr, RESOLVER_ABI, p).getFunction("addr").staticCall(namehash(nm));
    } catch (e) { /* unverified */ }
    return { name: nm, verified: !!forward && forward.toLowerCase() === a.toLowerCase() };
  };

  // ------------------------------------------------------------ routing

  const navEl = h("nav", { class: "xtabs ens-nav", "aria-label": "ENS app", role: "tablist" });
  const view = h("div", { class: "ens" });
  const out = h("div", { class: "txlist" });
  const txPanel = panel("Transactions", out);
  txPanel.classList.add("app-txs");
  box.replaceChildren(navEl, view, txPanel);
  let gen = 0;
  let timers = [];
  let restoreTitle = () => {};
  const go = (path) => { location.hash = path; };
  const route = async () => {
    gen++;
    timers.forEach(clearInterval);
    timers = [];
    restoreTitle();
    restoreTitle = () => {};
    const my = gen;
    const alive = () => my === gen;
    const path = decodeURIComponent(location.hash.replace(/^#/, "")) || "/";
    const parts = path.split("/").filter(Boolean);
    const tab = parts[0] === "my" ? "my" : parts[0] === "name" || parts[0] === "register" ? "name" : "search";
    navEl.replaceChildren(
      h("a", { href: "#/", role: "tab", "aria-selected": tab === "search" ? "true" : "false" }, "Search"),
      h("a", { href: "#/my", role: "tab", "aria-selected": tab === "my" ? "true" : "false" }, "My names"),
      ...(tab === "name" && parts[1] ? [h("a", { href: `#/name/${encodeURIComponent(parts[1])}`, role: "tab", "aria-selected": "true" }, parts[1])] : []),
    );
    view.replaceChildren(h("p", { class: "faint" }, "Loading…"));
    try {
      if (parts[0] === "my") await myNames(view, alive);
      else if (parts[0] === "name" && parts[1]) await namePage(view, alive, parts[1], parts[2] || "profile");
      else if (parts[0] === "register" && parts[1]) await registerPage(view, alive, parts[1]);
      else await home(view, alive);
    } catch (e) {
      if (alive()) view.replaceChildren(h("p", { class: "note err" }, `Could not read ENS: ${errText(e, IFACE)}`));
    }
  };
  const every = (ms, fn) => { const t = setInterval(fn, ms); timers.push(t); return t; };
  window.addEventListener("hashchange", route);
  env.onAccount(route);

  // ------------------------------------------------------------ search (home)

  async function home(v, alive) {
    const q = h("input", { type: "search", class: "ens-q", placeholder: "Search for a name", "aria-label": "Search for a name", autocomplete: "off", spellcheck: "false", autocapitalize: "off" });
    const result = h("div", { class: "ens-result", "aria-live": "polite" });
    let seq = 0, timer, current = null;
    const check = async () => {
      const my = ++seq;
      const t = q.value.trim();
      current = null;
      if (!t) { result.replaceChildren(); return; }
      const n = parseName(t);
      if (n.error) { result.replaceChildren(h("div", { class: "ens-row" }, h("span", { class: "ens-name" }, t), h("span", { class: "pill bad" }, "Invalid"), h("span", { class: "faint sm" }, n.error))); return; }
      result.replaceChildren(h("div", { class: "ens-row" }, av(n.name, 36), h("span", { class: "ens-name" }, n.name), h("span", { class: "pill pending" }, "Checking")));
      try {
        const row = await searchRow(n);
        if (my !== seq || !alive()) return;
        current = row.href;
        result.replaceChildren(row.el);
      } catch (e) {
        if (my === seq) result.replaceChildren(h("p", { class: "note err" }, errText(e, IFACE)));
      }
    };
    q.addEventListener("input", () => { clearTimeout(timer); timer = setTimeout(check, 300); });
    q.addEventListener("keydown", (e) => {
      if (e.key !== "Enter") return;
      const n = parseName(q.value);
      if (!n.error) go(current || `/name/${encodeURIComponent(n.name)}`);
    });

    const stats = h("div", null, skeleton("tiles", 6));
    const rents = h("div", null, skeleton("table", 3));
    const recent = h("div", null, skeleton("table", 4));
    const steps = (i) => h("ol", { class: "ens-steps" },
      h("li", null, h("b", null, "Request. "), "A transaction commits to the name with a secret (commit). Nobody can see which name it is."),
      h("li", null, h("b", null, `Wait ${i ? duration(i.minAge) : "a short time"}. `), "The controller accepts the registration only after this wait, so nobody can take the name first."),
      h("li", null, h("b", null, "Register. "), `A second transaction reveals the name and pays the rent in ${sym}; any amount above the price is refunded in the same transaction.`));
    const stepsBox = h("div", null, steps(null));
    v.replaceChildren(
      h("section", { class: "ens-hero" }, h("h2", null, "Search for a .eth name"), q, result,
        h("p", { class: "faint sm" }, `Names are registered on ${env.net.name} through the unmodified ETHRegistrarController, paid in ${sym}.`)),
      panel("Registry", stats),
      h("div", { class: "grid2 aforms" }, panel("Yearly rent", rents), panel("Registration steps", stepsBox)),
      panel("Recent registrations", recent),
    );
    q.focus();

    let i;
    try {
      i = await info();
    } catch (e) {
      stats.replaceChildren(h("p", { class: "note err" }, `Could not read the controller: ${errText(e, IFACE)}`));
      return;
    }
    if (!alive()) return;
    stepsBox.replaceChildren(steps(i));
    stats.replaceChildren(tiles([
      [`${sym}/USD (price feed)`, i.answer ? `$${fmt(i.answer, 8, 4)}` : h("span", { class: "vbad sm" }, "no answer")],
      ["Wait between request and register", duration(i.minAge)],
      ["Request valid for", duration(i.maxAge)],
      ["Minimum registration", duration(i.minDuration)],
      i.grace !== null ? ["Grace period after expiry", duration(i.grace)] : null,
      ["Public resolver", PR ? addrView(env, PR) : h("span", { class: "faint" }, "not deployed")],
    ]), oracleNote(i) || "");
    if (i.rents) {
      const lens = [[1, "1 character"], [2, "2 characters"], [3, "3 characters"], [4, "4 characters"], [5, "5 or more"]];
      rents.replaceChildren(h("div", { class: "table" }, h("table", null,
        h("thead", null, h("tr", null, h("th", null, "Length"), h("th", { class: "num" }, "USD per year"), h("th", { class: "num" }, `${sym} per year`))),
        h("tbody", null, lens.filter(([n]) => n >= 3 || i.rents[n - 1] > 0n).map(([n, t]) => {
          const usdYear = i.rents[n - 1] * YEAR; // attoUSD
          return h("tr", null, h("td", null, t), h("td", { class: "num" }, usdText(usdYear)),
            h("td", { class: "num" }, i.answer ? tok((usdYear * 10n ** 8n) / i.answer) : h("span", { class: "faint" }, "unavailable")));
        })))),
      h("p", { class: "faint sm" }, `From the price oracle's per-second rent (price1Letter to price5Letter), 1 year = 365 days. Names shorter than 3 characters cannot be registered. Recently expired names carry a premium that decays to 0.`));
      stackTable(rents.firstChild, { 0: "pri" });
    } else rents.replaceChildren(h("p", { class: "note err" }, "Could not read the rent table from the price oracle."));

    try {
      const all = await regs();
      if (!alive()) return;
      // A 0 counter stays hidden.
      const grid = stats.querySelector(".tiles");
      if (all.length && grid) {
        grid.prepend(h("div", { class: "tile" }, h("div", { class: "k" }, "Names registered"), h("div", { class: "v num" }, group(all.length))));
        const n = grid.children.length;
        grid.style.setProperty("--cols", String(n % 4 === 0 ? 4 : n % 3 === 0 ? 3 : 4));
      }
      if (!all.length) {
        recent.replaceChildren(emptyState({ icon: av("first.eth", 40), title: "No names registered yet",
          text: `Search above to register the first .eth name on ${env.net.name}. 5 characters or more cost the least.`,
          action: { label: "Search for a name", onclick: () => { q.focus(); q.scrollIntoView({ block: "center" }); } } }));
        return;
      }
      // The owner now, not the registrant: a name may have been transferred
      // or sold since (NameWrapper owner when wrapped, else the registrar's).
      const last = all.slice(-8).reverse();
      const owners = await Promise.all(last.map(async (r) => {
        const [w, b] = await Promise.all([
          k.wrapper ? k.wrapper.ownerOf(BigInt(namehash(`${r.name}.eth`))).catch(() => ZeroAddress) : ZeroAddress,
          k.base ? k.base.ownerOf(BigInt(labelhash(r.name))).catch(() => ZeroAddress) : ZeroAddress]);
        return w !== ZeroAddress ? w : b !== ZeroAddress ? b : r.owner;
      }));
      if (!alive()) return;
      recent.replaceChildren(h("div", { class: "table rtable" }, h("table", null,
        h("thead", null, h("tr", null, ["Name", "Owner", "Paid", "Expires"].map((t) => h("th", null, t)))),
        h("tbody", null, last.map((r, j) => h("tr", null,
          h("td", { class: "cname" }, h("a", { class: "ens-nl", href: `#/name/${encodeURIComponent(r.name + ".eth")}` }, av(`${r.name}.eth`, 24), `${r.name}.eth`)),
          h("td", { "data-label": "Owner" }, addrView(env, owners[j]),
            owners[j].toLowerCase() !== r.owner.toLowerCase() ? h("div", { class: "faint sm" }, "registered by ", h("span", { class: "mono", title: r.owner }, short(r.owner))) : null),
          h("td", { class: "num", "data-label": "Paid" }, tok(r.baseCost + r.premium)),
          h("td", { "data-label": "Expires" }, dateText(r.expires).replace(/, .*$/, ""))))))));
      stackTable(recent.firstChild, { 0: "pri" });
    } catch (e) {
      recent.replaceChildren(h("p", { class: "note err" }, `Could not read NameRegistered logs: ${errText(e)}`));
    }
  }

  /// A search result: { el, href }.
  async function searchRow(n) {
    const link = (href, text, cls = "btn sm") => h("a", { class: cls, href: `#${href}` }, text);
    if (!n.eth2ld) {
      const r = await loadName(n);
      const href = `/name/${encodeURIComponent(n.name)}`;
      return { href, el: h("div", { class: "ens-row" }, av(n.name, 36), h("span", { class: "ens-name" }, n.name), r.owner ? h("span", { class: "pill" }, "Registered") : h("span", { class: "pill" }, "No owner"),
        h("span", { class: "faint sm" }, "Only second-level .eth names can be registered here."), link(href, "View")) };
    }
    if (strlen(n.label) < 3) return { href: null, el: h("div", { class: "ens-row" }, av(n.name, 36), h("span", { class: "ens-name" }, n.name), h("span", { class: "pill bad" }, "Too short"), h("span", { class: "faint sm" }, ".eth names have at least 3 characters.")) };
    const [i, avail] = await Promise.all([info(), k.controller.available(n.label)]);
    if (avail) {
      const href = `/register/${encodeURIComponent(n.name)}`;
      let price = null;
      try {
        const pr = await k.controller.rentPrice(n.label, YEAR);
        price = h("span", { class: "sm" }, money(pr.base + pr.premium, i), h("span", { class: "faint" }, " for 1 year"), pr.premium > 0n ? h("span", { class: "faint" }, ", includes a premium") : null);
      } catch (e) {
        price = h("span", { class: "note err" }, `price unavailable: ${errText(e, IFACE)}`);
      }
      return { href, el: h("div", { class: "ens-row" }, av(n.name, 36), h("span", { class: "ens-name" }, n.name), h("span", { class: "pill ok" }, "Available"), price, link(href, "Register", "btn primary sm")) };
    }
    const id = BigInt(labelhash(n.label));
    const exp = k.base ? await k.base.nameExpires(id) : 0n;
    const t = await now();
    const href = `/name/${encodeURIComponent(n.name)}`;
    const st = nameStatus(exp, i.grace ?? 0n, t);
    return { href, el: h("div", { class: "ens-row" }, av(n.name, 36), h("span", { class: "ens-name" }, n.name),
      h("span", { class: st === "grace" ? "pill pending" : "pill" }, st === "grace" ? "Grace period" : "Registered"),
      exp ? h("span", { class: "faint sm" }, `${st === "grace" ? "Expired" : "Expires"} ${dateText(exp)}`) : null, link(href, "View")) };
  }

  // ------------------------------------------------------------ my names

  async function myNames(v, alive) {
    const a = me();
    if (!a) {
      v.replaceChildren(panel("My names", emptyState({ icon: "wallet", title: "Your .eth names",
        text: "Connect a Starknet wallet to see the names your account owns, renew them and pick a primary name.", action: connectButton() })));
      return;
    }
    const primary = h("div", null, skeleton("lines", 1));
    const list = h("div", null, skeleton("table", 3));
    v.replaceChildren(panel("Primary name", primary), panel("My names", list));

    primaryOf(a).then((pn) => {
      if (!alive()) return;
      primary.replaceChildren(pn
        ? h("div", { class: "ens-nl" }, av(pn.name, 36), h("a", { class: "ens-name", href: `#/name/${encodeURIComponent(pn.name)}` }, pn.name), " ",
          pn.verified ? h("span", { class: "vok sm" }, "address record matches") : h("span", { class: "vbad sm" }, "address record does not point to this account"))
        : h("p", { class: "faint sm" }, "No primary name set. A primary name is what apps show instead of your address; set one from a name you own (\"Set as primary\")."));
    }).catch((e) => { if (alive()) primary.replaceChildren(h("p", { class: "note err" }, errText(e))); });

    const [i, all, t] = await Promise.all([info(), regs(), now()]);
    // Candidates: registered to the account, or transferred to it on the NameWrapper or the base registrar.
    const byLabel = new Map(all.map((r) => [r.label.toLowerCase(), r.name]));
    const names = new Set(all.filter((r) => r.owner.toLowerCase() === a.toLowerCase()).map((r) => r.name));
    try {
      if (k.wrapper) {
        const ls = await k.wrapper.queryFilter(k.wrapper.filters.TransferSingle(null, null, a), fromBlock, "latest");
        for (const l of ls) {
          const nm = dnsDecode(await k.wrapper.names("0x" + l.args.id.toString(16).padStart(64, "0")));
          if (nm && /^[^.]+\.eth$/.test(nm)) names.add(nm.slice(0, -4));
        }
      }
      if (k.base) {
        const ls = await k.base.queryFilter(k.base.filters.Transfer(null, a), fromBlock, "latest");
        for (const l of ls) {
          const nm = byLabel.get("0x" + l.args.tokenId.toString(16).padStart(64, "0"));
          if (nm) names.add(nm);
        }
      }
    } catch (e) { /* names from NameRegistered only */ }
    const rows = [];
    await Promise.all([...names].map(async (label) => {
      const id = BigInt(labelhash(label));
      const node = namehash(`${label}.eth`);
      const [wOwner, bOwner, exp] = await Promise.all([
        k.wrapper ? k.wrapper.ownerOf(BigInt(node)).catch(() => ZeroAddress) : ZeroAddress,
        k.base.ownerOf(id).catch(() => ZeroAddress), k.base.nameExpires(id)]);
      const owner = wOwner !== ZeroAddress ? wOwner : bOwner;
      if (owner.toLowerCase() !== a.toLowerCase()) return;
      rows.push({ label, exp, wrapped: wOwner !== ZeroAddress, status: nameStatus(exp, i.grace ?? 0n, t) });
    }));
    if (!alive()) return;
    if (!rows.length) {
      list.replaceChildren(emptyState({ icon: av(a, 40), title: "No names yet",
        text: "This account owns no .eth names on this deployment.", action: { label: "Register a name", href: "#/" } }));
      return;
    }
    rows.sort((x, y) => (x.exp < y.exp ? -1 : x.exp > y.exp ? 1 : 0));
    const ext = h("div");
    list.replaceChildren(h("div", { class: "table rtable" }, h("table", null,
      h("thead", null, h("tr", null, ["Name", "Expires", "Status", ""].map((x) => h("th", null, x)))),
      h("tbody", null, rows.map((r) => h("tr", null,
        h("td", { class: "cname" }, h("span", { class: "ens-nl" }, av(`${r.label}.eth`, 28), h("a", { class: "ens-name", href: `#/name/${encodeURIComponent(r.label + ".eth")}` }, `${r.label}.eth`)), r.wrapped ? null : h("span", { class: "faint sm" }, " unwrapped")),
        h("td", { "data-label": "Expires" }, dateText(r.exp), h("div", { class: "faint sm" }, r.exp > t ? `in ${span(r.exp - t)}` : `${span(t - r.exp)} ago`)),
        h("td", { "data-label": "Status" }, statusPill(r.status)),
        h("td", { "data-label": "" }, h("span", { class: "factions" },
          h("a", { class: "btn sm", href: `#/name/${encodeURIComponent(r.label + ".eth")}` }, "Manage"),
          h("button", { type: "button", class: "btn sm", onclick: () => ext.replaceChildren(panel(`Extend ${r.label}.eth`, extendForm(r.label, out, () => route()))) }, "Extend"))))))),
    ), ext);
    stackTable(list.firstChild, { 0: "pri", 2: "tag", 3: "act" });
  }

  const statusPill = (s) => h("span", { class: s === "registered" || s === "free" ? "pill ok" : s === "grace" ? "pill pending" : "pill" },
    { registered: "Active", grace: "Grace period", available: "Expired", free: "Available", unregistered: "Not registered" }[s] || s);

  // ------------------------------------------------------------ duration picker and extend

  function yearsPicker(onChange, initial = 1) {
    let years = initial;
    const val = h("span", { class: "ens-years num", "aria-live": "polite" });
    const minus = h("button", { type: "button", class: "btn sm", "aria-label": "One year less" }, "-");
    const plus = h("button", { type: "button", class: "btn sm", "aria-label": "One year more" }, "+");
    const set = (y) => {
      years = Math.max(1, Math.min(100, y));
      val.textContent = `${years} year${years === 1 ? "" : "s"}`;
      minus.disabled = years <= 1;
      onChange(BigInt(years) * YEAR);
    };
    minus.addEventListener("click", () => set(years - 1));
    plus.addEventListener("click", () => set(years + 1));
    const el = h("div", { class: "ens-picker" }, minus, val, plus);
    queueMicrotask(() => set(years));
    return { el, get duration() { return BigInt(years) * YEAR; } };
  }

  /// Renewal of a .eth label: duration, price, balance, and the renew transaction.
  function extendForm(label, out, done) {
    const price = h("div", { class: "ens-fees" });
    const btn = h("button", { type: "button", class: "btn primary sm" }, "Extend");
    let quote = null;
    const picker = yearsPicker(async (dur) => {
      quote = null;
      btn.disabled = true;
      price.replaceChildren(h("p", { class: "faint sm" }, "Reading the price…"));
      try {
        const [i, pr, bal] = await Promise.all([info(), k.controller.rentPrice(label, dur), me() ? p.getBalance(me()) : null]);
        if (dur !== picker.duration) return;
        quote = { dur, value: withMargin(pr.base), base: pr.base };
        price.replaceChildren(fees(i, [[`${dur / YEAR} year extension`, pr.base]], pr.base, bal));
        btn.disabled = !me() || (bal !== null && bal < quote.value);
      } catch (e) {
        price.replaceChildren(h("p", { class: "note err" }, `Price unavailable: ${errText(e, IFACE)}`));
      }
    });
    btn.addEventListener("click", async () => {
      if (!quote) return;
      btn.disabled = true;
      const rc = await runBatch(env, out, `extend ${label}.eth by ${quote.dur / YEAR} year${quote.dur === YEAR ? "" : "s"}`,
        [await callOf(k.controller, "renew", [label, quote.dur], `ETHRegistrarController.renew("${label}", ${quote.dur / YEAR} y) with ${tok(quote.value)}`, quote.value)], IFACE);
      btn.disabled = false;
      if (rc) { refresh(); done && done(); }
    });
    return h("div", { class: "fform" }, picker.el, price, h("div", { class: "factions" }, btn,
      h("span", { class: "faint sm" }, me() ? "Anyone can extend any name; the expiry moves for the owner." : "Connect a wallet to extend.")));
  }

  /// The price breakdown: [label, wei] lines, the total, the amount sent, and the account's balance.
  /// The element has `.affordable`: true, false, or null (no wallet).
  function fees(i, lines, total, bal) {
    const send = withMargin(total);
    const aff = affordability(send, bal);
    const el = h("div", null,
      h("dl", { class: "ens-dl" },
        ...lines.flatMap(([t, v]) => [h("dt", null, t), h("dd", null, money(v, i))]),
        h("dt", null, h("b", null, "Total")), h("dd", null, h("b", null, money(total, i))),
        h("dt", { class: "faint" }, "Sent with the transaction"), h("dd", { class: "faint" }, `${tok(send)}, ${Number(MARGIN_BPS) / 100}% above the price; the excess is refunded`),
        ...(aff.ok !== null ? [h("dt", { class: "faint" }, "Your balance"), h("dd", { class: aff.ok ? "faint" : "vbad" }, `${tok(bal)}${aff.ok ? "" : ", not enough"}`)] : []),
        h("dt", { class: "faint" }, "Network fee"), h("dd", { class: "faint" }, "shown by your wallet")),
      affordNote(send, bal, aff),
      oracleNote(i) || "");
    el.affordable = aff.ok;
    return el;
  }

  /// "You need X; your balance is Y" with the faucet when it is short.
  function affordNote(send, bal, aff = affordability(send, bal)) {
    if (aff.ok === null) return h("p", { class: "ens-afford faint sm" }, `You need ${tok(send)} (price + ${Number(MARGIN_BPS) / 100}% buffer) plus the network fee. Connect a wallet to check your balance.`);
    if (aff.ok) return h("p", { class: "ens-afford vok sm" }, `You need ${tok(send)} including the ${Number(MARGIN_BPS) / 100}% buffer; your balance of ${tok(bal)} covers it.`);
    return h("div", { class: "ens-afford ens-short", role: "status" },
      h("b", null, `You need ${tok(aff.short)} more`),
      h("p", { class: "sm" }, `The transaction sends ${tok(send)} (price + ${Number(MARGIN_BPS) / 100}% buffer, refunded above the price) and your balance is ${tok(bal)}. Keep a little extra for the network fee.`),
      h("a", { class: "btn sm", href: STRK_FAUCET, target: "_blank", rel: "noopener" }, `Get Sepolia ${sym} from the Starknet faucet`));
  }

  // ------------------------------------------------------------ name page

  async function namePage(v, alive, raw, tab) {
    const n = parseName(raw);
    if (n.error) {
      v.replaceChildren(panel(raw, h("p", { class: "note err" }, n.error)));
      return;
    }
    const r = await loadName(n);
    if (!alive()) return;
    const base = `#/name/${encodeURIComponent(n.name)}`;
    const t = await now();
    const meta = h("p", { class: "faint sm" },
      r.expires && r.expires > 0n ? (r.status === "grace" ? `Expired ${dateText(r.expires)}; the owner can renew until ${dateText(r.expires + (await info()).grace)}.`
        : r.status === "registered" ? `Expires ${dateText(r.expires)} (in ${span(r.expires - t)}).` : `Expired ${dateText(r.expires)}.`) : null);
    const actions = h("div", { class: "factions ens-actions" });
    const desc = r.records && (r.records.texts.find(([key]) => key === "description") || [])[1];
    // The profile card: a banner in the avatar's hues, the avatar, the name, its state and the actions.
    const hx = namehash(n.name);
    const hue = Math.round((parseInt(hx.slice(2, 4), 16) / 255) * 360);
    const badges = h("span", { class: "ens-badges" });
    if (me() && r.mine) primaryOf(me()).then((pn) => { if (pn && pn.name === n.name) { badges.append(h("span", { class: "pill ok" }, "Your primary name")); [...actions.querySelectorAll("button")].find((b) => b.textContent === "Set as primary name")?.remove(); } }).catch(() => {});
    const head = h("section", { class: "ens-card" },
      h("div", { class: "ens-banner", style: `background:linear-gradient(120deg, hsl(${hue} 85% 70%), hsl(${(hue + 70) % 360} 70% 55%))` }),
      h("div", { class: "ens-cbody" }, av(n.name, 84, "ens-av ens-av-lg"),
        h("div", { class: "ens-cmain" },
          h("div", { class: "ens-head" }, h("h2", { class: "ens-title" }, n.name), copyBtn(n.name, "name"), statusPill(r.available ? (r.expires > 0n ? "available" : "free") : r.status), badges),
          meta, desc ? h("p", { class: "ens-desc" }, desc) : null),
        actions));
    if (n.eth2ld && r.available) {
      const pending = store.get(n.label);
      actions.append(h("a", { class: "btn primary sm", href: `#/register/${encodeURIComponent(n.name)}` }, pending ? "Continue registration" : "Register"));
      v.replaceChildren(head, emptyState({ icon: "check", title: `${n.name} is available`,
        text: `${r.expires > 0n ? "The previous registration has ended. " : ""}Registering takes two transactions a short wait apart; the rent is paid in ${sym}.`,
        action: { label: pending ? "Continue registration" : `Register ${n.name}`, href: `#/register/${encodeURIComponent(n.name)}` } }));
      return;
    }
    if (!r.owner && !r.expires) {
      v.replaceChildren(head, emptyState({ icon: "alert", title: "No owner", text: "This name has no owner in the registry." }));
      return;
    }
    const tabs = [["profile", "Profile"], ["records", "Records"], ["ownership", "Ownership"], ...(r.wrapped ? [["permissions", "Permissions"]] : []), ["more", "More"]];
    if (!tabs.some(([id]) => id === tab)) tab = "profile";
    const tabBar = h("nav", { class: "xtabs ens-tabs", "aria-label": "Name sections", role: "tablist" }, tabs.map(([id, text]) => h("a", { href: `${base}/${id}`, role: "tab", "aria-selected": id === tab ? "true" : "false" }, text)));
    const body = h("div");
    v.replaceChildren(head, tabBar, body);
    const reload = () => route();

    if (n.eth2ld) {
      const ext = h("div");
      actions.append(h("button", { type: "button", class: "btn sm", onclick: () => ext.replaceChildren(panel(`Extend ${n.name}`, extendForm(n.label, out, reload))) }, "Extend"));
      actions.after(ext);
    }
    if (r.mine) actions.append(primaryButton(r, out, reload));
    // The name is an NFT: its card on the marketplace (sell it, or see offers).
    const E = env.cfg.ens || {};
    const col = r.wrapped ? E.nameWrapper : E.baseRegistrar;
    if (env.cfg.seaport && n.eth2ld && col && col.evm) {
      const id = r.wrapped ? BigInt(r.node) : BigInt(labelhash(n.label));
      actions.append(h("a", { class: "btn sm", href: `${env.cfg.seaport}#/item/${getAddress(col.evm)}/${id}` }, r.mine ? "Sell on Seaport" : "View on Seaport"));
    }

    if (tab === "profile") body.replaceChildren(profileTab(r));
    else if (tab === "records") body.replaceChildren(recordsTab(r, out, reload));
    else if (tab === "ownership") body.replaceChildren(ownershipTab(r, t));
    else if (tab === "permissions") body.replaceChildren(permissionsTab(r));
    else body.replaceChildren(moreTab(r));
  }

  const noResolver = (r) => h("div", { class: "empty" }, PR
    ? "No resolver is set for this name, so it has no records. The owner can set the PublicResolver under Records."
    : "No resolver is set for this name, so it has no records. Records need the ENS PublicResolver, which is not deployed on this network yet.");

  function profileTab(r) {
    if (r.resolver === ZeroAddress) return panel("Profile", noResolver(r));
    const rec = r.records || { addr: null, texts: [] };
    const label = (key) => (TEXT_KEYS.find(([k0]) => k0 === key) || [key, key])[1];
    const desc = rec.texts.find(([key]) => key === "description");
    const others = rec.texts.filter(([key]) => key !== "description" && key !== "avatar");
    const value = (key, val) => {
      const href = LINKS[key] ? LINKS[key](val) : null;
      return href ? h("a", { href, target: "_blank", rel: "noopener nofollow" }, val) : val;
    };
    const editHint = r.mine ? h("a", { class: "btn sm", href: `#/name/${encodeURIComponent(r.name)}/records` }, "Edit records") : null;
    return h("div", null,

      panel("Address", rec.addr
        ? h("div", { class: "ens-rec" }, h("span", { class: "ens-rk" }, "ETH address"), addrView(env, rec.addr))
        : h("p", { class: "faint sm" }, "No ETH address record: apps cannot send to this name yet.", r.mine ? " Set it under Records." : "")),
      panel("Text records", others.length
        ? h("div", { class: "ens-recs" }, others.map(([key, val]) => h("div", { class: "ens-rec" }, h("span", { class: "ens-rk" }, label(key)), h("span", { class: "ens-rv" }, value(key, val)))))
        : h("p", { class: "faint sm" }, desc ? "No other text records." : "No text records."), editHint ? h("div", { class: "factions" }, editHint) : null));
  }

  /// "Set as primary": ReverseRegistrar.setNameForAddr(you, you, resolver, name), with
  /// setAddr(name, you) first when the address record points elsewhere and the account can set it.
  function primaryButton(r, out, reload) {
    const b = h("button", { type: "button", class: "btn sm" }, "Set as primary name");
    b.addEventListener("click", async () => {
      b.disabled = true;
      try {
        const a = me();
        if (!k.reverse) throw new Error("the ReverseRegistrar is not deployed on this network");
        const res = PR || (await k.reverse.defaultResolver());
        if (!res || res === ZeroAddress) throw new Error("a primary name needs a resolver for the reverse record; the PublicResolver is not deployed on this network yet");
        const calls = [];
        if ((!r.records || !r.records.addr || r.records.addr.toLowerCase() !== a.toLowerCase()) && r.resolver !== ZeroAddress) {
          const rr = new Contract(r.resolver, RESOLVER_ABI, p);
          calls.push(await callOf(rr, "setAddr", [r.node, a], `Resolver.setAddr(${r.name}, you)`));
        }
        calls.push(await callOf(k.reverse, "setNameForAddr", [a, a, res, r.name], `ReverseRegistrar.setNameForAddr(you, you, ${res === PR ? "PublicResolver" : short(res)}, "${r.name}")`));
        const rc = await runBatch(env, out, `set ${r.name} as the primary name`, calls, IFACE);
        if (rc) reload();
      } catch (e) {
        out.prepend(h("div", { class: "res bad" }, h("span", { class: "rv" }, "Not sent"), h("span", null, errText(e, IFACE))));
      } finally {
        b.disabled = false;
      }
    });
    return b;
  }

  function recordsTab(r, out, reload) {
    const rec = r.records || { addr: null, texts: [] };
    const canEdit = r.mine;
    const list = r.resolver === ZeroAddress ? noResolver(r) : h("div", { class: "table" }, h("table", null,
      h("thead", null, h("tr", null, h("th", null, "Record"), h("th", null, "Value"))),
      h("tbody", null,
        h("tr", null, h("td", null, "ETH address", h("div", { class: "faint sm mono" }, "addr, coin type 60")), h("td", null, rec.addr ? addrView(env, rec.addr) : h("span", { class: "faint" }, "not set"))),
        rec.texts.map(([key, val]) => h("tr", null, h("td", null, (TEXT_KEYS.find(([k0]) => k0 === key) || [key, key])[1], h("div", { class: "faint sm mono" }, `text: ${key}`)), h("td", { class: "str" }, val))))));
    if (list.classList.contains("table")) stackTable(list, { 0: "pri", 1: "wide" });
    const view = panel("Records", list, r.resolver !== ZeroAddress ? h("p", { class: "faint sm" }, "Resolver ", addrView(env, r.resolver)) : null);
    if (!canEdit) return h("div", null, view, h("p", { class: "faint sm" }, me() ? "Only the owner can edit the records." : "Connect the owner's wallet to edit the records."));
    const resolverAddr = r.resolver !== ZeroAddress ? r.resolver : PR;
    if (!resolverAddr) return view;
    // The edit form: the address record and the text records, saved in one transaction.
    const addrF = addressInput(env, "ETH address", "addr(node), coin type 60");
    addrF.value = rec.addr || "";
    const useMe = h("button", { type: "button", class: "lnk sm" }, "Use my account");
    useMe.addEventListener("click", () => { addrF.value = me(); });
    addrF.wrap.querySelector("label").append(useMe);
    const current = new Map(rec.texts);
    const keys = [...new Set([...TEXT_KEYS.map(([key]) => key), ...current.keys()])];
    const fields = keys.map((key) => {
      const f = input({ label: (TEXT_KEYS.find(([k0]) => k0 === key) || [key, key])[1], hint: key, value: current.get(key) || "" });
      return { key, f };
    });
    const extraKey = input({ label: "Other record key", hint: "text key", placeholder: "e.g. location" });
    const extraVal = input({ label: "Value" });
    const save = action("Save records", out, async () => {
      const calls = [];
      const rr = new Contract(resolverAddr, RESOLVER_ABI, p);
      const inner = [];
      const a = addrF.value.trim();
      if (a !== (rec.addr || "")) {
        const evm = a ? await addrF.get() : ZeroAddress;
        if (evm.toLowerCase() !== (rec.addr || ZeroAddress).toLowerCase()) inner.push([RIFACE.encodeFunctionData("setAddr", [r.node, evm]), `setAddr(${short(evm)})`]);
      }
      for (const { key, f } of fields) {
        const val = f.value.trim();
        if (val !== (current.get(key) || "")) inner.push([RIFACE.encodeFunctionData("setText", [r.node, key, val]), `setText(${key})`]);
      }
      if (extraKey.value.trim()) inner.push([RIFACE.encodeFunctionData("setText", [r.node, extraKey.value.trim(), extraVal.value.trim()]), `setText(${extraKey.value.trim()})`]);
      if (!inner.length) throw new Error("nothing changed");
      if (r.resolver === ZeroAddress) {
        calls.push(r.wrapped
          ? await callOf(k.wrapper, "setResolver", [r.node, PR], `NameWrapper.setResolver(${r.name}, PublicResolver)`)
          : await callOf(k.registry, "setResolver", [r.node, PR], `ENSRegistry.setResolver(${r.name}, PublicResolver)`));
      }
      const rname = resolverAddr === PR ? "PublicResolver" : "Resolver";
      calls.push(inner.length === 1
        ? { to: resolverAddr, data: inner[0][0], value: 0n, label: `${rname}.${inner[0][1].replace("(", `(${r.name}, `)}` }
        : await callOf(rr, "multicall", [inner.map((x) => x[0])], `${rname}.multicall(${inner.map((x) => x[1]).join(", ")})`));
      const rc = await runBatch(env, out, `update ${inner.length} record${inner.length === 1 ? "" : "s"} of ${r.name}`, calls, IFACE);
      if (rc) reload();
    });
    return h("div", null, view, panel("Edit records",
      r.resolver === ZeroAddress ? h("p", { class: "faint sm" }, "The name has no resolver yet: saving sets the PublicResolver first, in the same transaction.") : null,
      h("div", { class: "fform ens-form" }, addrF.wrap, ...fields.map(({ f }) => f.wrap), extraKey.wrap, extraVal.wrap),
      h("div", { class: "factions" }, save, h("span", { class: "faint sm" }, "Only changed records are sent, as one wallet transaction."))));
  }

  function ownershipTab(r, t) {
    return panel("Ownership", tiles([
      ["Owner", r.owner ? addrView(env, r.owner) : h("span", { class: "faint" }, "none")],
      r.wrapped ? ["Wrapped by", addrView(env, wrapperAddr)] : ["Manager (registry owner)", r.regOwner ? addrView(env, r.regOwner) : "none"],
      r.registrant ? ["Registrant (ERC-721 holder)", addrView(env, r.registrant)] : null,
      r.expires ? ["Expiry", dateText(r.expires)] : null,
      r.expires && r.expires > t ? ["Time left", span(r.expires - t)] : null,
      r.wrapExpiry ? ["NameWrapper expiry (with grace)", dateText(r.wrapExpiry)] : null,
      ["Parent", r.labels.slice(1).join(".") || "root"],
    ]));
  }

  function permissionsTab(r) {
    return panel("Permissions", h("p", { class: "faint sm" }, `NameWrapper fuses: ${group(r.fuses)}. A burned fuse cannot be restored until the name expires.`),
      stackTable(h("div", { class: "table" }, h("table", null,
        h("thead", null, h("tr", null, h("th", null, "Fuse"), h("th", null, "Meaning"), h("th", null, "State"))),
        h("tbody", null, fuseList(r.fuses).map((f) => h("tr", null, h("td", { class: "mono sm" }, f.name), h("td", null, f.text),
          h("td", null, f.burned ? h("span", { class: "pill" }, "burned") : h("span", { class: "faint" }, "not burned"))))))), { 0: "pri", 1: "wide", 2: "tag" }));
  }

  function moreTab(r) {
    const hex = (x) => h("span", { class: "mono sm str" }, x, " ", copyBtn(x, "value"));
    return panel("Token and resolver", tiles([
      ["Namehash (NameWrapper ERC-1155 id)", hex(r.node)],
      r.label ? ["Labelhash (ERC-721 id)", hex(labelhash(r.label))] : null,
      ["Resolver", r.resolver === ZeroAddress ? h("span", { class: "faint" }, "none") : addrView(env, r.resolver)],
      ["Registry", addrView(env, C.registry.evm)],
      r.label ? ["Registrar", addrView(env, C.baseRegistrar.evm)] : null,
      ["Wrapped", r.wrapped ? "yes (ERC-1155 on the NameWrapper)" : "no"],
    ]));
  }

  // ------------------------------------------------------------ register

  async function registerPage(v, alive, raw) {
    const n = parseName(raw);
    if (n.error || !n.eth2ld) {
      v.replaceChildren(panel(raw, h("p", { class: "note err" }, n.error || "Only second-level .eth names (name.eth) can be registered.")));
      return;
    }
    const label = n.label;
    const stepBox = h("div", { class: "ens-flow" });
    const head = h("div", { class: "ens-head" }, av(n.name, 48), h("h2", { class: "ens-title" }, n.name), copyBtn(n.name, "name"));
    const stepper = h("ol", { class: "ens-stepper" });
    v.replaceChildren(head, stepper, stepBox);
    const i = await info();
    const showSteps = (cur) => {
      const names = ["Duration", ...(PR ? ["Profile"] : []), "Request", "Wait", "Register"];
      stepper.replaceChildren(...names.map((s, j) => h("li", { class: j < names.indexOf(cur) ? "done" : s === cur ? "cur" : null, "aria-current": s === cur ? "step" : null }, h("span", { class: "num" }, String(j + 1)), s)));
    };

    let pending = store.get(label);
    if (!pending) {
      if (strlen(label) < 3) {
        stepBox.replaceChildren(panel("Not available", h("p", { class: "note err" }, ".eth names have at least 3 characters.")));
        return;
      }
      if (!(await k.controller.available(label))) {
        stepBox.replaceChildren(panel("Not available", h("p", null, `${n.name} is registered. `, h("a", { href: `#/name/${encodeURIComponent(n.name)}` }, "View the name"), ".")));
        return;
      }
    }
    if (!alive()) return;

    // Step 1: duration and price.
    const draft = { duration: YEAR, reverseRecord: !!(PR && k.reverse), addr: true, texts: {} };
    const durationStep = () => {
      showSteps("Duration");
      const price = h("div", { class: "ens-fees" }, h("p", { class: "faint sm" }, "Reading the price…"));
      const next = h("button", { type: "button", class: "btn primary sm", disabled: true }, "Next");
      const why = h("span", { class: "ens-why" });
      const picker = yearsPicker(async (dur) => {
        draft.duration = dur;
        next.disabled = true;
        try {
          const [pr, bal] = await Promise.all([k.controller.rentPrice(label, dur), me() ? p.getBalance(me()) : null]);
          if (dur !== picker.duration || !alive()) return;
          const lines = [[`${dur / YEAR} year registration`, pr.base]];
          if (pr.premium > 0n) lines.push(["Temporary premium (recently expired name)", pr.premium]);
          const f = fees(i, lines, pr.base + pr.premium, bal);
          price.replaceChildren(f);
          next.disabled = !me() || f.affordable === false;
          why.replaceChildren(!me() ? connectButton("Connect wallet to register") : f.affordable === false ? h("span", { class: "faint sm" }, `Next opens once your balance covers ${tok(withMargin(pr.base + pr.premium))}.`) : "");
        } catch (e) {
          price.replaceChildren(h("p", { class: "note err" }, `Price unavailable: ${errText(e, IFACE)}`), oracleNote(i) || "");
        }
      }, Number(draft.duration / YEAR));
      const primary = h("label", { class: "chk" }, h("input", { type: "checkbox", checked: draft.reverseRecord, disabled: !(PR && k.reverse), onchange: (e) => { draft.reverseRecord = e.target.checked; } }), "Use as primary name");
      next.addEventListener("click", () => (PR ? profileStep() : startStep()));
      stepBox.replaceChildren(panel("Registration", h("div", { class: "fform" }, picker.el, price,
        primary, PR ? h("p", { class: "faint sm" }, "The primary name is the reverse record of your account: apps show it instead of your address.")
          : h("p", { class: "faint sm" }, "The ENS PublicResolver is not deployed on this network yet, so the name is registered with no resolver: no address or text records, and it cannot be a primary name until a resolver is set."),
        h("div", { class: "factions" }, next, why))));
    };

    // Step 2: records to set at registration (PublicResolver only).
    const profileStep = () => {
      showSteps("Profile");
      const useAddr = h("label", { class: "chk" }, h("input", { type: "checkbox", checked: draft.addr, onchange: (e) => { draft.addr = e.target.checked; } }), "Set the ETH address record to my account");
      const fs = TEXT_KEYS.slice(0, 5).map(([key, text]) => {
        const f = input({ label: text, hint: key, value: draft.texts[key] || "" });
        f.el.addEventListener("input", () => { draft.texts[key] = f.value.trim(); });
        return f;
      });
      stepBox.replaceChildren(panel("Profile", h("p", { class: "faint sm" }, "Optional. These records are written by the registration transaction itself; you can change them later under Records."),
        h("div", { class: "fform ens-form" }, useAddr, ...fs.map((f) => f.wrap)),
        h("div", { class: "factions" }, h("button", { type: "button", class: "btn sm", onclick: durationStep }, "Back"), h("button", { type: "button", class: "btn primary sm", onclick: startStep }, "Next"))));
    };

    // Step 3: commit.
    const startStep = () => {
      showSteps("Request");
      const go1 = action("Start timer", out, async () => {
        const a = me();
        if (!a) throw new Error("connect a wallet first");
        const node = namehash(n.name);
        const data = [];
        if (PR) {
          if (draft.addr) data.push(RIFACE.encodeFunctionData("setAddr", [node, a]));
          for (const [key, val] of Object.entries(draft.texts)) if (val) data.push(RIFACE.encodeFunctionData("setText", [node, key, val]));
        }
        const req = { owner: a, duration: draft.duration, secret: randomSecret(), resolver: PR || ZeroAddress, data, reverseRecord: !!(PR && draft.reverseRecord), fuses: 0 };
        req.commitment = await k.controller.makeCommitment(label, req.owner, req.duration, req.secret, req.resolver, req.data, req.reverseRecord, req.fuses);
        // Kept before sending: the secret is needed to register after the wait.
        store.put(label, req);
        const rc = await runBatch(env, out, `request ${n.name} (commit)`, [await callOf(k.controller, "commit", [req.commitment], `ETHRegistrarController.commit(${short(req.commitment)})`)], IFACE);
        if (!rc) return;
        pending = store.get(label);
        await waitStep();
      });
      // Checked again here: the rent is paid in the second transaction, after the wait.
      go1.disabled = true;
      const check = h("div", { class: "ens-fees" }, h("p", { class: "faint sm" }, "Checking your balance…"));
      Promise.all([k.controller.rentPrice(label, draft.duration), me() ? p.getBalance(me()) : null]).then(([pr, bal]) => {
        if (!alive()) return;
        const f = fees(i, [[`${draft.duration / YEAR} year registration`, pr.base], ...(pr.premium > 0n ? [["Temporary premium", pr.premium]] : [])], pr.base + pr.premium, bal);
        check.replaceChildren(f);
        go1.disabled = !me() || f.affordable === false;
      }).catch((e) => { check.replaceChildren(h("p", { class: "note err" }, `Price unavailable: ${errText(e, IFACE)}`)); });
      stepBox.replaceChildren(panel("Before you start", h("p", null, "Registering takes two transactions:"),
        h("ol", { class: "ens-steps" },
          h("li", null, h("b", null, "Request: "), "a transaction that commits to the name and starts the timer. It pays only the network fee."),
          h("li", null, h("b", null, `Wait ${duration(i.minAge)}: `), "the controller accepts the registration only after this wait, so nobody can take the name first."),
          h("li", null, h("b", null, "Register: "), `a second transaction that registers the name and pays the rent in ${sym}.`)),
        check,
        h("p", { class: "faint sm" }, `The request's secret stays in this browser until the name is registered. The request is valid for ${duration(i.maxAge)}.`),
        h("div", { class: "factions" }, h("button", { type: "button", class: "btn sm", onclick: PR ? profileStep : durationStep }, "Back"), me() ? go1 : connectButton("Connect wallet to start"))));
    };

    // Step 4 and 5: the countdown, then register.
    const waitStep = async () => {
      showSteps("Wait");
      const committed = await k.controller.commitments(pending.commitment);
      if (!alive()) return;
      const t0 = await now(true);
      let ph = phase(committed, t0, i.minAge, i.maxAge);
      if (ph === "commit") {
        // Not on chain (the commit was not sent, reverted, or is not in a block yet).
        stepBox.replaceChildren(panel("Request", h("p", null, "The request for this name is not on chain yet."),
          h("div", { class: "factions" }, h("button", { type: "button", class: "btn sm", onclick: () => waitStep() }, "Check again"),
            h("button", { type: "button", class: "btn sm", onclick: () => { store.drop(label); pending = null; durationStep(); } }, "Start over"))));
        return;
      }
      if (ph === "expired") {
        stepBox.replaceChildren(panel("Request expired", h("p", null, `The request is older than ${duration(i.maxAge)} (maxCommitmentAge), so the controller no longer accepts it.`),
          h("div", { class: "factions" }, h("button", { type: "button", class: "btn primary sm", onclick: () => { store.drop(label); pending = null; durationStep(); } }, "Start again"))));
        return;
      }
      const ready = committed + i.minAge;
      const count = h("div", { class: "ens-count num", role: "timer", "aria-live": "off" });
      // A ring that fills as the wait passes (stroke-dashoffset, 1 s linear transitions between ticks).
      const C = 2 * Math.PI * 54;
      const ring = h("div", { class: "ens-ring", html: `<svg viewBox="0 0 120 120" aria-hidden="true"><circle class="trk" cx="60" cy="60" r="54"/><circle class="arc" cx="60" cy="60" r="54" stroke-dasharray="${C.toFixed(1)}" stroke-dashoffset="${C.toFixed(1)}"/></svg>` }, count);
      const arc = () => ring.querySelector(".arc");
      const status = h("p", { class: "faint sm", "aria-live": "polite" });
      const reg = h("button", { type: "button", class: "btn primary sm", disabled: true }, "Register");
      const cancel = h("button", { type: "button", class: "btn sm", onclick: () => { store.drop(label); pending = null; route(); } }, "Cancel request");
      const price = h("div", { class: "ens-fees" });
      const waitNote = h("p", { class: "faint sm" }, "You can leave this page: the request is kept in this browser and the timer continues on chain.");
      stepBox.replaceChildren(panel(ph === "ready" ? "Ready to register" : "Wait for the timer",
        h("div", { class: "ens-wait" }, ring, h("div", { class: "ens-wtext" }, status, waitNote)), price, h("div", { class: "factions" }, reg, cancel)));
      const baseTitle = document.title;
      const setTitle = (t) => { document.title = t ? `${t} · ${baseTitle}` : baseTitle; };
      restoreTitle = () => setTitle(null);
      let quote = null;
      const loadPrice = async () => {
        try {
          const [pr, bal] = await Promise.all([k.controller.rentPrice(label, pending.duration), p.getBalance(pending.owner)]);
          quote = { total: pr.base + pr.premium, bal };
          const lines = [[`${pending.duration / YEAR} year registration`, pr.base]];
          if (pr.premium > 0n) lines.push(["Temporary premium", pr.premium]);
          price.replaceChildren(fees(i, lines, quote.total, me() ? bal : null));
        } catch (e) {
          quote = null;
          price.replaceChildren(h("p", { class: "note err" }, `Price unavailable: ${errText(e, IFACE)}`));
        }
      };
      loadPrice();
      let ticks = 0;
      // The local clock counts down; the chain's clock is read again every 5 s (blocks are what the controller checks).
      let busy = false;
      const tick = async () => {
        if (busy) return;
        busy = true;
        try {
          await step();
        } catch (e) { /* the next tick tries again */ } finally {
          busy = false;
        }
      };
      const step = async () => {
        const t = await now(ph === "wait" && ++ticks % 5 === 0);
        const left = ready > t ? ready - t : 0n;
        const frac = Math.min(1, Number(i.minAge - left) / Number(i.minAge || 1n));
        arc().style.strokeDashoffset = (C * (1 - frac)).toFixed(1);
        if (ph === "wait") {
          count.textContent = left > 0n ? `${left} s` : "0 s";
          ring.classList.toggle("blocking", left === 0n);
          status.textContent = left > 0n ? `The controller accepts the registration after ${dateText(ready)} (block time).` : "Waiting for a block at or after the end of the wait…";
          setTitle(left > 0n ? `${clockText(left)} to register ${n.name}` : `Ready soon: ${n.name}`);
          if (left === 0n) ph = phase(committed, await now(true), i.minAge, i.maxAge);
        }
        if (ph === "ready") {
          count.textContent = "Ready";
          ring.classList.remove("blocking");
          ring.classList.add("ready");
          arc().style.strokeDashoffset = "0";
          status.textContent = `Register before ${dateText(committed + i.maxAge)}, when the request expires.`;
          waitNote.textContent = "Registering pays the rent; anything above the price is refunded in the same transaction.";
          stepBox.querySelector("h2").textContent = "Ready to register";
          setTitle(`Ready: register ${n.name}`);
          showSteps("Register");
          const own = me() && me().toLowerCase() === pending.owner.toLowerCase();
          const okBal = !quote || affordability(withMargin(quote.total), quote.bal).ok !== false;
          reg.disabled = !own || !quote || !okBal;
          reg.title = !me() ? "Connect the wallet that made the request" : !own ? `The request was made by ${short(pending.owner)}` : !okBal ? `Not enough ${sym}` : "";
        }
      };
      await tick();
      every(1000, tick);
      reg.addEventListener("click", async () => {
        reg.disabled = true;
        try {
          if (!quote) await loadPrice();
          if (!quote) throw new Error("the price is unavailable");
          const value = withMargin(quote.total);
          const rc = await runBatch(env, out, `register ${n.name} for ${pending.duration / YEAR} year${pending.duration === YEAR ? "" : "s"}`,
            [await callOf(k.controller, "register", [label, pending.owner, pending.duration, pending.secret, pending.resolver, pending.data, pending.reverseRecord, pending.fuses],
              `ETHRegistrarController.register("${label}", you, ${pending.duration / YEAR} y, secret, ${pending.resolver === ZeroAddress ? "no resolver" : "PublicResolver"}, ${pending.data.length} records, primary: ${pending.reverseRecord ? "yes" : "no"}) with ${tok(value)}`, value)], IFACE);
          if (!rc) { reg.disabled = false; return; }
          store.drop(label);
          refresh();
          timers.forEach(clearInterval);
          done(rc);
        } catch (e) {
          out.prepend(h("div", { class: "res bad" }, h("span", { class: "rv" }, "Not sent"), h("span", null, errText(e, IFACE))));
          reg.disabled = false;
        }
      });
    };

    const done = (rc) => {
      stepper.replaceChildren();
      restoreTitle();
      head.hidden = true;
      const yrs = pending ? Number(pending.duration / YEAR) : null;
      stepBox.replaceChildren(h("section", { class: "apanel ens-done" }, av(n.name, 88),
        h("h2", null, `${n.name} is registered`),
        h("p", { class: "faint" }, `You own ${n.name}${yrs ? ` for ${yrs} year${yrs === 1 ? "" : "s"}` : ""}.`, rc && rc.hash && env.net.explorer ? [" ", h("a", { href: `${env.net.explorer}/tx/${rc.hash}`, target: "_blank", rel: "noopener" }, "View the transaction")] : null),
        h("div", { class: "factions" }, h("a", { class: "btn primary sm", href: `#/name/${encodeURIComponent(n.name)}` }, "View name"),
          PR ? h("a", { class: "btn sm", href: `#/name/${encodeURIComponent(n.name)}/records` }, "Edit records") : null,
          h("a", { class: "btn sm", href: "#/" }, "Register another"))));
    };

    if (pending) {
      if (me() && pending.owner.toLowerCase() !== me().toLowerCase()) {
        stepBox.replaceChildren(panel("Registration in progress", h("p", null, `This browser has a request for ${n.name} made by another account (${short(pending.owner)}). Connect that account to finish it, or start over.`),
          h("div", { class: "factions" }, h("button", { type: "button", class: "btn sm", onclick: () => { store.drop(label); pending = null; durationStep(); } }, "Start over"))));
        return;
      }
      await waitStep();
    } else durationStep();
  }

  await route();
}
