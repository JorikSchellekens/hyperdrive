// Curate (#curate, #curate/<vault>): create a Morpho Vault V2 and set it up
// the way Morpho's curator app does, step by step, each step one wallet
// transaction:
//   create    VaultV2Factory.createVaultV2(you, asset, random salt)
//   1 name    vault.setName, vault.setSymbol                          (owner)
//   2 curator vault.setCurator(address)                               (owner)
//   3 allocator  submit(setIsAllocator(a, true)) [+ setIsAllocator]   (curator, timelocked)
//   4 adapter MorphoMarketV1AdapterV2Factory.createMorphoMarketV1AdapterV2(vault),
//             then submit(addAdapter(adapter)) [+ addAdapter]         (curator, timelocked)
//   5 caps    submit(increaseAbsoluteCap / increaseRelativeCap) on the adapter,
//             collateral and market ids [+ the same calls]            (curator, timelocked)
//   6 allocate  vault.allocate(adapter, marketParams, assets) and/or
//             setLiquidityAdapterAndData(adapter, marketParams)       (allocator)
// A timelocked change with a timelock of 0 is submitted and executed in the
// same transaction; otherwise it waits under Pending actions, where anyone
// executes it once its time has come and the curator can revoke it.

import { ZeroAddress, hexlify, getAddress } from "ethers";
import { h, account, fmt, parseAmount, panel, input, select, addressInput, runBatch, callOf, errText, addrView, duration, connectButton, help, short, disabledWhy, confirmDialog } from "./common.js";
import { pct, amt, lltvPct, marketName } from "./morpho-data.js";
import { stats, amountField, preview, linkRow, table, actionForm, skel, empty, tokenMark } from "./morpho-ui.js";
import { V2_IFACE, v2Name, idData, capId, marketData, timelockOf, TIMELOCKED, selectorOf, WAD } from "./morpho-v2.js";
import { rolesOf, describeOf, capText, relText, whenText, dateOf } from "./morpho-vault2.js";
import { side, title } from "./morpho.js";

const lc = (a) => String(a || "").toLowerCase();
const same = (a, b) => lc(a) === lc(b);

export async function curateView(ctx, el, arg, fresh) {
  if (arg && /^0x[0-9a-f]{40}$/.test(arg)) return setupView(ctx, el, arg, fresh);
  return listView(ctx, el, fresh);
}

// ---------------------------------------------------------------- your vaults, create

async function listView(ctx, el, fresh) {
  const { env, v2 } = ctx;
  el.append(title("Curate", "Create a Morpho Vault V2 and set it up: the owner names a curator; the curator adds an adapter and caps, each through a timelocked submit and execute; an allocator then allocates deposits to Morpho Blue markets within those caps."));
  if (!v2 || !v2.factory) {
    el.append(empty("VaultV2Factory is not deployed on this network yet, so vaults cannot be created here. Earn lists the MetaMorpho vaults.", h("a", { class: "btn sm", href: "#earn" }, "Open Earn")));
    return;
  }
  const me = account(env);
  const body = h("div", null, skel(2, "Reading your vaults"));
  el.append(h("div", { class: "mgrid" }, h("div", { class: "mmain" }, body), side(ctx, createCard(ctx))));
  if (!me) {
    body.replaceChildren(panel("Your vaults", empty("Connect a wallet to see the vaults you own, curate or allocate for.", connectButton())));
    return;
  }
  const list = await v2.list(fresh);
  const vs = (await Promise.all(list.map((c) => v2.vault(c.address, fresh).catch(() => null)))).filter(Boolean);
  const mine = vs.filter((v) => rolesOf(v, me).length);
  const rows = mine.map((v) => {
    const href = `#curate/${lc(v.address)}`;
    return linkRow(href, [
      h("td", { class: "cname" }, h("a", { class: "mname", href }, tokenMark(v.asset, 26), h("span", null, h("b", null, v2Name(v)), h("span", { class: "faint sm" }, short(v.address))))),
      h("td", null, rolesOf(v, me).join(", ")),
      h("td", null, amt(v.totalAssets, v.asset)),
      h("td", null, String(v.adapters.length)),
      h("td", null, v.pending.length ? h("span", { class: "pill pending" }, String(v.pending.length)) : "0"),
    ]);
  });
  body.replaceChildren(panel("Your vaults", rows.length ? table(["Vault", "Your roles", "Total deposits", "Adapters", "Pending actions"], rows, [2, 3, 4])
    : empty(`You hold no role on the ${list.length} Vault V2 vault${list.length === 1 ? "" : "s"} on this network. Create one with the card on the right.`)));
}

function createCard(ctx) {
  const { env, v2 } = ctx;
  const me = account(env);
  const tusd = v2.cfg.tusd && v2.cfg.tusd.evm;
  const assetSel = select("Asset", [...(tusd ? [[tusd, "tUSD (hyperdrive Test USD)"]] : []), ["other", "Another ERC20 (address)"]]);
  const other = addressInput(env, "Token address", "ERC20");
  other.wrap.hidden = !!tusd;
  assetSel.el.addEventListener("change", () => { other.wrap.hidden = assetSel.el.value !== "other"; });
  const assetOf = async () => (assetSel.el.value === "other" ? other.get() : getAddress(assetSel.el.value));
  const form = actionForm({
    fields: [{ el: assetSel.el, wrap: assetSel.wrap }, other], noWallet: !me, errOf: (e) => errText(e, V2_IFACE),
    render: async () => {
      if (assetSel.el.value === "other" && !other.el.value.trim()) return { label: "Create vault", block: "Enter the token's address." };
      return { label: "Create vault", block: null,
        preview: preview([["Owner", "you"], ["Curator", "none yet (step 2)"], ["Timelocks", "0 for every function until the curator lengthens them"]]) };
    },
    submit: async () => {
      const asset = await assetOf();
      const salt = hexlify(crypto.getRandomValues(new Uint8Array(32)));
      const rc = await runBatch(env, ctx.out, "create a Vault V2", [await callOf(v2.factory, "createVaultV2", [me, asset, salt], `VaultV2Factory.createVaultV2(you, ${short(asset)}, ${salt.slice(0, 10)}…)`)], V2_IFACE,
        { done: "Vault created. Set it up in the steps that open now." });
      if (!rc) return;
      const addr = await v2.factory.vaultV2(me, asset, salt);
      await v2.list(true);
      location.hash = `#curate/${lc(addr)}`;
    },
  });
  return h("section", { class: "mcard mcreate", "aria-labelledby": "mcreate-h" }, h("h2", { id: "mcreate-h", class: "mcardh" }, "Create a vault"),
    h("p", { class: "muted sm" }, "You become its owner. Name it, pick a curator and an allocator, add a market adapter and caps in the steps that follow."), form);
}

// ---------------------------------------------------------------- set up one vault

async function setupView(ctx, el, addr, fresh) {
  const { env, v2, store } = ctx;
  el.append(skel(3, "Reading the vault"));
  const v = await v2.vault(addr, fresh);
  const me = account(env);
  const roles = rolesOf(v, me);
  const isOwner = roles.includes("owner"), isCurator = roles.includes("curator"), isAllocator = roles.includes("allocator");
  const now = await store.clock();
  const tok = v.asset;
  const sym = v.symbol || "vault";
  const say = describeOf(v, store);
  const [adapterAddr, irm, all] = await Promise.all([
    v2.af ? v2.af.morphoMarketV1AdapterV2(v.address).then(getAddress).catch(() => ZeroAddress) : ZeroAddress,
    v2.irm(),
    store.allMarkets(fresh).catch(() => []),
  ]);
  const added = adapterAddr !== ZeroAddress && v.adapters.some((a) => same(a.address, adapterAddr));
  const eligible = all.filter((mk) => !mk.idle && same(mk.mp.loanToken, tok.address) && (!irm || same(mk.mp.irm, irm)));
  const send = async (label, calls, opts) => {
    const rc = await runBatch(env, ctx.out, label, calls, V2_IFACE, opts);
    if (rc) ctx.render(true);
    return rc;
  };
  const who = (role, a) => (a && a !== ZeroAddress ? `${role}: ${short(a)}` : `no ${role} yet`);
  const notOwner = !me ? null : isOwner ? null : `Only the owner can do this (${who("owner", v.owner)}).`;
  const notCurator = !me ? null : isCurator ? null : `Only the curator can submit this (${who("curator", v.curator)}).`;
  const notAllocator = !me ? null : isAllocator ? null : "Only an allocator can do this. The curator adds allocators in step 3.";
  const ex = (data) => ({ to: v.address, data, value: 0n, label: `${sym}: ${say(data)}` });

  /// The calls of timelocked changes: submit each, and execute those whose timelock is 0.
  /// Data already submitted is executed when ready (else it is waiting).
  const timelocked = (datas) => {
    const subs = [], execs = [];
    let waiting = 0, wait = 0n;
    for (const d of datas) {
      const p = v.pending.find((x) => x.data === lc(d));
      if (p) {
        if (p.ready) execs.push(ex(d)); else { waiting++; wait = p.executableAt - now > wait ? p.executableAt - now : wait; }
        continue;
      }
      subs.push({ to: v.address, data: V2_IFACE.encodeFunctionData("submit", [d]), value: 0n, label: `${sym}.submit(${say(d)})` });
      const t = timelockOf(d, v.timelocks);
      if (t === 0n) execs.push(ex(d)); else { waiting++; wait = t > wait ? t : wait; }
    }
    return { calls: [...subs, ...execs], waiting, wait };
  };
  const tlDone = (r, what) => (r.waiting ? `${what} submitted. It waits out its timelock (${duration(r.wait)}); execute it under Pending actions after that.` : `${what} done.`);
  const abdicated = (fn) => v.abdicated.has(lc(selectorOf(fn))) ? `The curator gave up ${fn} for good (abdicate).` : null;

  const head = h("div", { class: "mtitle" },
    h("nav", { class: "crumbs sm", "aria-label": "Breadcrumb" }, h("a", { href: "#curate" }, "Curate"), " / ", v2Name(v)),
    h("div", { class: "mhrow" }, tokenMark({ symbol: v.symbol || tok.symbol, address: v.address }, 32), h("h2", null, v2Name(v)), h("span", { class: "mchip mv2" }, "Vault V2", help("vault-v2")),
      ...(roles.length ? roles.map((r) => h("span", { class: "mchip" }, `you: ${r}`)) : [h("span", { class: "mchip" }, me ? "you: no role" : "read only")]),
      h("span", { class: "grow" }), h("a", { class: "btn sm", href: `#vault/${lc(v.address)}` }, "Open the vault page")),
    h("p", { class: "muted sm" }, "Set up in order. Steps that change risk (allocators, adapters, caps) are timelocked: the curator submits them, and they run once their timelock has passed. A timelock of 0 runs them in the same transaction."));
  const top = stats([
    ["Total deposits", amt(v.totalAssets, tok)],
    ["Idle", v.idle === null ? "-" : amt(v.idle, tok)],
    ["Allocated", amt(v.markets.reduce((s, m) => s + m.assets, 0n), tok)],
    ["Pending actions", String(v.pending.length)],
  ]);

  const step = (n, name, done, text, body) => h("section", { class: "apanel mstep", "data-step": String(n) },
    h("h2", null, h("span", { class: "mstepn", "aria-hidden": "true" }, String(n)), name, " ", h("span", { class: `pill ${done ? "ok" : "pending"}` }, done ? "done" : "to do")),
    text ? h("p", { class: "muted sm" }, text) : null, body);

  // 1. name and symbol (owner)
  const nameF = input({ label: "Name", placeholder: "hyperdrive tUSD Vault V2", value: v.name || "" });
  const symF = input({ label: "Symbol", placeholder: "hdtUSDv2", value: v.symbol || "" });
  const s1 = step(1, "Name and symbol", !!v.name, "Shown in Earn and in wallets. The owner can change them at any time.", actionForm({
    fields: [nameF, symF], noWallet: !me, errOf: (e) => errText(e, V2_IFACE),
    render: () => {
      const n = nameF.el.value.trim(), s = symF.el.value.trim();
      if (notOwner) return { label: "Set name and symbol", block: notOwner };
      if (!n && !s) return { label: "Set name and symbol", block: true, keep: true };
      if (n === v.name && s === v.symbol) return { label: "Set name and symbol", block: true, keep: true };
      return { label: "Set name and symbol", block: null };
    },
    submit: async () => {
      const n = nameF.el.value.trim(), s = symF.el.value.trim();
      const calls = [];
      if (n && n !== v.name) calls.push(await callOf(v.contract, "setName", [n], `${sym}.setName("${n}")`));
      if (s && s !== v.symbol) calls.push(await callOf(v.contract, "setSymbol", [s], `${sym}.setSymbol("${s}")`));
      await send("name the vault", calls, { done: "Name and symbol set." });
    },
  }));

  // 2. curator (owner)
  const curF = addressInput(env, "Curator");
  if (me && v.curator === ZeroAddress) curF.el.value = me;
  const s2 = step(2, "Curator", v.curator !== ZeroAddress, v.curator !== ZeroAddress ? h("span", null, "Curator: ", addrView(env, v.curator, "curator address"), ". The curator submits adapters, caps and allocators.") : "The curator submits adapters, caps and allocators. Usually you, for a demo.", actionForm({
    fields: [curF], noWallet: !me, errOf: (e) => errText(e, V2_IFACE),
    render: () => {
      if (notOwner) return { label: "Set curator", block: notOwner };
      if (!curF.el.value.trim()) return { label: "Set curator", block: true, keep: true };
      return { label: "Set curator", block: null };
    },
    submit: async () => {
      const a = await curF.get();
      await send("set the curator", [await callOf(v.contract, "setCurator", [a], `${sym}.setCurator(${same(a, me) ? "you" : short(a)})`)], { done: `Curator set to ${same(a, me) ? "you" : short(a)}. Next: an allocator (step 3).` });
    },
  }));

  // 3. allocator (curator, timelocked)
  const alF = addressInput(env, "Allocator");
  if (me && !isAllocator) alF.el.value = me;
  const s3 = step(3, "Allocator", v.allocators.length > 0, h("span", null, v.allocators.length ? h("span", null, "Allocators: ", v.allocators.map((a, i) => [i ? ", " : "", addrView(env, a, "allocator address")])) : "No allocator yet. ",
    " Allocators move deposits into markets and out again. ", help("allocator")), actionForm({
    fields: [alF], noWallet: !me, errOf: (e) => errText(e, V2_IFACE),
    render: async () => {
      if (notCurator) return { label: "Add allocator", block: notCurator };
      if (abdicated("setIsAllocator")) return { label: "Add allocator", block: abdicated("setIsAllocator") };
      if (!alF.el.value.trim()) return { label: "Add allocator", block: true, keep: true };
      let a;
      try { a = await alF.get(); } catch (e) { return { label: "Add allocator", block: e.message }; }
      if (v.allocators.some((x) => same(x, a))) return { label: "Add allocator", block: "Already an allocator." };
      const r = timelocked([V2_IFACE.encodeFunctionData("setIsAllocator", [a, true])]);
      return { label: r.waiting ? "Submit" : "Submit and execute", block: null, preview: preview([["Timelock", r.waiting ? duration(r.wait) : "0: runs now"]]) };
    },
    submit: async () => {
      const a = await alF.get();
      const r = timelocked([V2_IFACE.encodeFunctionData("setIsAllocator", [a, true])]);
      await send("add an allocator", r.calls, { done: tlDone(r, "Allocator") });
    },
  }));

  // 4. adapter
  let s4;
  if (!v2.af) {
    s4 = step(4, "Market adapter", added, null, h("p", { class: "note" }, "MorphoMarketV1AdapterV2Factory is not deployed on this network, so no market adapter can be created here."));
  } else if (adapterAddr === ZeroAddress) {
    const b = h("button", { type: "button", class: "btn primary" }, "Create the market adapter");
    b.addEventListener("click", async () => {
      b.disabled = true;
      try {
        await send("create the market adapter", [await callOf(v2.af, "createMorphoMarketV1AdapterV2", [v.address], `MorphoMarketV1AdapterV2Factory.createMorphoMarketV1AdapterV2(${sym})`)],
          { done: "Adapter created. Next: add it to the vault (this step again)." });
      } finally { b.disabled = false; }
    });
    const acts = h("div", { class: "mstepacts" }, b);
    if (!me) disabledWhy(b, "Connect a wallet first.");
    s4 = step(4, "Market adapter", false, h("span", null, "A MorphoMarketV1AdapterV2 lets the vault supply to Morpho Blue markets that use the AdaptiveCurveIrm. Anyone can create it; the curator then adds it to the vault. ", help("adapter")), acts);
  } else {
    const b = h("button", { type: "button", class: "btn primary" }, "Add the adapter");
    const r = timelocked([V2_IFACE.encodeFunctionData("addAdapter", [adapterAddr])]);
    const acts = h("div", { class: "mstepacts" }, b);
    if (!added) {
      b.textContent = r.waiting ? (r.calls.length ? "Submit adding the adapter" : "Waiting out the timelock") : "Add the adapter (submit and execute)";
      b.addEventListener("click", async () => {
        b.disabled = true;
        try { await send("add the adapter", r.calls, { done: tlDone(r, "Adding the adapter") }); } finally { b.disabled = false; }
      });
      disabledWhy(b, !me ? "Connect a wallet first." : notCurator || abdicated("addAdapter") || (r.calls.length ? null : `Submitted; executable ${whenText(v.pending.find((p) => p.data === lc(V2_IFACE.encodeFunctionData("addAdapter", [adapterAddr])))?.executableAt ?? now, now)}.`));
    }
    s4 = step(4, "Market adapter", added, h("span", null, "Adapter: ", addrView(env, adapterAddr, "adapter address"), added ? ". Added to the vault." : ". Created; the curator adds it to the vault (timelocked). ", help("adapter")),
      added ? null : acts);
  }

  // 5. caps (curator, timelocked)
  const capRows = v.caps.filter((c) => c.absoluteCap > 0n || c.relativeCap > 0n).map((c) => h("tr", null,
    h("td", { class: "cname" }, c.what.kind === "adapter" ? h("span", null, "Adapter ", h("span", { class: "mono" }, short(c.what.adapter)))
      : c.what.kind === "collateral" ? h("span", null, "Collateral ", (v.markets.find((m) => m.mk && same(m.mk.coll.address, c.what.token)) || {}).mk?.coll.symbol || short(c.what.token))
        : c.what.kind === "market" ? h("span", null, "Market ", (() => { const m = v.markets.find((x) => x.id === c.id); return m && m.mk ? `${marketName(m.mk)} (LLTV ${lltvPct(m.mk.mp.lltv)})` : short(c.id); })())
          : h("span", { class: "mono" }, short(c.id))),
    h("td", null, amt(c.allocation, tok)), h("td", null, capText(c.absoluteCap, tok)), h("td", null, relText(c.relativeCap))));
  const mkSel = select("Market", eligible.length ? eligible.map((mk) => [mk.id, `${marketName(mk)} · LLTV ${lltvPct(mk.mp.lltv)}`]) : [["", "No eligible market"]]);
  const absF = amountField("Absolute cap", tok, null, "The most the vault may have in this market");
  const relF = input({ label: "Relative cap (%)", value: "100", inputmode: "decimal", hint: "share of the vault's assets" });
  const capDatas = (mk, abs, relW) => {
    const ids = [["adapter", idData.adapter(adapterAddr)], ["collateral", idData.collateral(mk.mp.collateralToken)], ["market", idData.market(adapterAddr, mk.mp)]];
    const datas = [], direct = [];
    for (const [kind, d] of ids) {
      const cur = v.caps.find((c) => c.id === lc(capId(d))) || { absoluteCap: 0n, relativeCap: 0n };
      // The adapter and collateral caps are shared with other markets: only raised here.
      if (abs > cur.absoluteCap) datas.push(V2_IFACE.encodeFunctionData("increaseAbsoluteCap", [d, abs]));
      else if (kind === "market" && abs < cur.absoluteCap) direct.push(d);
      if (relW > cur.relativeCap) datas.push(V2_IFACE.encodeFunctionData("increaseRelativeCap", [d, relW]));
    }
    return { datas, direct };
  };
  const capForm = actionForm({
    fields: [{ el: mkSel.el, wrap: mkSel.wrap }, absF, relF], noWallet: !me, errOf: (e) => errText(e, V2_IFACE),
    render: () => {
      const L = "Set caps";
      if (notCurator) return { label: L, block: notCurator };
      if (!added) return { label: L, block: "Add the market adapter first (step 4)." };
      const mk = eligible.find((m) => m.id === mkSel.el.value);
      if (!mk) return { label: L, block: `No Morpho Blue market lends ${tok.symbol} with the AdaptiveCurveIrm the adapter accepts.` };
      let abs, rel;
      try { abs = absF.el.value.trim() ? parseAmount(absF.el.value, tok.decimals) : null; } catch (e) { return { label: L, block: "Enter a number, like 1000." }; }
      if (abs === null) return { label: L, block: true, keep: true };
      rel = Number(relF.el.value);
      if (!(rel > 0 && rel <= 100)) return { label: L, block: "The relative cap is a percentage above 0 and at most 100." };
      const relW = rel >= 100 ? WAD : BigInt(Math.round(rel * 1e4)) * 10n ** 12n;
      const { datas, direct } = capDatas(mk, abs, relW);
      if (!datas.length && !direct.length) return { label: L, block: "These caps are already set." };
      const r = timelocked(datas);
      return {
        label: r.waiting ? "Submit caps" : "Submit and execute caps", block: abdicated("increaseAbsoluteCap") || abdicated("increaseRelativeCap"),
        preview: preview([["Market", marketName(mk)], ["Absolute cap", amt(abs, tok)], ["Relative cap", relText(relW)], ["Changes", `${datas.length + direct.length} (adapter, collateral and market ids)`],
          ["Timelock", r.waiting ? duration(r.wait) : "0: runs now"]]),
      };
    },
    submit: async () => {
      const mk = eligible.find((m) => m.id === mkSel.el.value);
      const abs = parseAmount(absF.el.value, tok.decimals);
      const rel = Number(relF.el.value);
      const relW = rel >= 100 ? WAD : BigInt(Math.round(rel * 1e4)) * 10n ** 12n;
      const { datas, direct } = capDatas(mk, abs, relW);
      const r = timelocked(datas);
      const dec = await Promise.all(direct.map((d) => callOf(v.contract, "decreaseAbsoluteCap", [d, abs], `${sym}.decreaseAbsoluteCap(market ${marketName(mk)}, ${fmt(abs, tok.decimals)} ${tok.symbol})`)));
      await send(`caps for ${marketName(mk)}`, [...r.calls, ...dec], { done: tlDone(r, "Caps") });
    },
  });
  const s5 = step(5, "Caps", v.markets.some((m) => m.absoluteCap > 0n), h("span", null, "A market allocation counts against three caps: the adapter's, the collateral token's and the market's. Each has an absolute cap (an amount) and a relative cap (a share of the vault). Raising a cap is timelocked; lowering is not. ", help("absolute-cap")),
    h("div", null, capRows.length ? table(["Cap on", "Allocation", "Absolute cap", "Relative cap"], capRows, [1, 2, 3]) : null, capForm));

  // 6. allocate (allocator)
  const capped = v.markets.filter((m) => m.mk && m.absoluteCap > 0n);
  const alSel = select("Market", capped.length ? capped.map((m) => [m.id, `${marketName(m.mk)} · ${amt(m.assets, tok)} now`]) : [["", "No market with caps yet"]]);
  const amtF = amountField("Allocate", tok, async () => v.idle, v.idle === null ? "" : `Idle: ${amt(v.idle, tok, 6)}`);
  const liqId = h("input", { type: "checkbox", id: `mliq${Date.now()}` });
  liqId.checked = v.liquidityAdapter === ZeroAddress;
  const liqF = { el: liqId, wrap: h("label", { class: "mcheck", for: liqId.id }, liqId, " Make it the liquidity market: new deposits go to it, withdrawals come from it ", help("liquidity-market")) };
  liqId.addEventListener("change", () => amtF.el.dispatchEvent(new Event("input")));
  const room = (m) => {
    const ids = [m, ...v.caps.filter((c) => (c.what.kind === "adapter" && same(c.what.adapter, m.adapter)) || (c.what.kind === "collateral" && same(c.what.token, m.mp.collateralToken)))];
    let r = null;
    for (const c of ids) {
      let left = c.absoluteCap > c.allocation ? c.absoluteCap - c.allocation : 0n;
      if (c.relativeCap < WAD) { const rel = (v.totalAssets * c.relativeCap) / WAD; const l2 = rel > c.allocation ? rel - c.allocation : 0n; if (l2 < left) left = l2; }
      r = r === null || left < r ? left : r;
    }
    return r ?? 0n;
  };
  const allocForm = actionForm({
    fields: [{ el: alSel.el, wrap: alSel.wrap }, amtF, liqF], noWallet: !me, errOf: (e) => errText(e, V2_IFACE),
    render: () => {
      const L = "Allocate";
      if (notAllocator) return { label: L, block: notAllocator };
      const m = capped.find((x) => x.id === alSel.el.value);
      if (!m) return { label: L, block: "Set caps for a market first (step 5)." };
      let a;
      try { a = amtF.el.value.trim() ? parseAmount(amtF.el.value, tok.decimals) : 0n; } catch (e) { return { label: L, block: "Enter a number, like 100." }; }
      const liq = liqId.checked && !(v.liquidityMarket && v.liquidityMarket.id === m.id);
      if (a === 0n && !liq) return { label: L, block: true };
      if (v.idle !== null && a > v.idle) return { label: L, block: `The vault holds ${amt(v.idle, tok, 6)} idle.` };
      const left = room(m);
      if (a > left) return { label: L, block: `The caps leave room for ${amt(left, tok, 6)} more in this market.` };
      return { label: a > 0n ? (liq ? "Allocate and set liquidity market" : "Allocate") : "Set liquidity market", block: null,
        preview: preview([["In this market", amt(m.assets, tok, 6), amt(m.assets + a, tok, 6)], ["Idle", amt(v.idle ?? 0n, tok, 6), amt((v.idle ?? 0n) - a, tok, 6)], ["Supply APY", pct(m.mk.supplyApy)]]) };
    },
    submit: async () => {
      const m = capped.find((x) => x.id === alSel.el.value);
      const a = amtF.el.value.trim() ? await amtF.get() : 0n;
      const liq = liqId.checked && !(v.liquidityMarket && v.liquidityMarket.id === m.id);
      const data = marketData(m.mp);
      const calls = [];
      if (a > 0n) calls.push(await callOf(v.contract, "allocate", [m.adapter, data, a], `${sym}.allocate(adapter, ${marketName(m.mk)}, ${fmt(a, tok.decimals)} ${tok.symbol})`));
      if (liq) calls.push(await callOf(v.contract, "setLiquidityAdapterAndData", [m.adapter, data], `${sym}.setLiquidityAdapterAndData(adapter, ${marketName(m.mk)})`));
      await send(a > 0n ? `allocate ${amt(a, tok, 6)} to ${marketName(m.mk)}` : `make ${marketName(m.mk)} the liquidity market`, calls,
        { done: a > 0n ? `Allocated ${amt(a, tok, 6)} to ${marketName(m.mk)}.` : `${marketName(m.mk)} is the liquidity market.`, next: { label: "Open the vault page", href: `#vault/${lc(v.address)}` } });
    },
  });
  const s6 = step(6, "Allocate", v.markets.some((m) => m.assets > 0n) || !!v.liquidityMarket, "Move idle deposits into a capped market. A liquidity market also receives new deposits and pays out withdrawals.", allocForm);

  // Pending actions: execute (anyone, once ready) or revoke (curator, sentinels).
  const pendRows = v.pending.map((p) => {
    const run = h("button", { type: "button", class: "btn primary sm" }, "Execute");
    run.addEventListener("click", async () => { run.disabled = true; try { await send(`execute: ${say(p.data)}`, [ex(p.data)], { done: "Executed." }); } finally { run.disabled = false; } });
    const rv = h("button", { type: "button", class: "btn sm" }, "Revoke");
    rv.addEventListener("click", async () => {
      if (!(await confirmDialog({ title: "Revoke this action?", body: h("p", null, say(p.data), ". The curator would have to submit it again and wait out the timelock."), confirm: "Revoke" }))) return;
      await send(`revoke: ${say(p.data)}`, [await callOf(v.contract, "revoke", [p.data], `${sym}.revoke(${say(p.data)})`)], { done: "Revoked." });
    });
    const acts = h("div", { class: "mrowacts" }, run, rv);
    disabledWhy(run, !me ? "Connect a wallet first." : p.ready ? null : `Executable ${whenText(p.executableAt, now)}.`);
    disabledWhy(rv, !me ? "Connect a wallet first." : notCurator ? "Only the curator or a sentinel can revoke." : null);
    return h("tr", null, h("td", { class: "wide" }, say(p.data)), h("td", null, dateOf(p.executableAt)), h("td", null, p.ready ? h("span", { class: "pill ok" }, "ready") : whenText(p.executableAt, now)),
      h("td", { class: "act" }, acts));
  });
  const pending = panel("Pending actions", pendRows.length ? table(["Action", "Executable at", "Status", ""], pendRows, [])
    : h("p", { class: "muted sm" }, "Nothing is waiting. Changes submitted with a timelock above 0 show here until they are executed or revoked."));

  // Timelocks (curator): lengthen with increaseTimelock (timelocked by its own timelock), shorten with decreaseTimelock (waits the function's timelock).
  const tlSel = select("Function", TIMELOCKED.map(([fn, label]) => [fn, label]));
  const hoursF = input({ label: "New timelock (hours)", inputmode: "decimal", placeholder: "24" });
  const tlForm = actionForm({
    fields: [{ el: tlSel.el, wrap: tlSel.wrap }, hoursF], noWallet: !me, errOf: (e) => errText(e, V2_IFACE),
    render: () => {
      const L = "Change timelock";
      if (notCurator) return { label: L, block: notCurator };
      const hrs = Number(hoursF.el.value);
      if (!hoursF.el.value.trim()) return { label: L, block: true, keep: true };
      if (!(hrs >= 0)) return { label: L, block: "Enter a number of hours, like 24." };
      const sel = selectorOf(tlSel.el.value);
      const cur = v.timelocks.get(lc(sel)) ?? 0n;
      const secs = BigInt(Math.round(hrs * 3600));
      if (secs === cur) return { label: L, block: `Already ${duration(cur)}.` };
      const d = V2_IFACE.encodeFunctionData(secs > cur ? "increaseTimelock" : "decreaseTimelock", [sel, secs]);
      const r = timelocked([d]);
      return { label: r.waiting ? "Submit" : "Submit and execute", block: null, preview: preview([["Timelock", cur === 0n ? "0" : duration(cur), secs === 0n ? "0" : duration(secs)], ["Waits", r.waiting ? duration(r.wait) : "0: runs now"]]) };
    },
    submit: async () => {
      const sel = selectorOf(tlSel.el.value);
      const cur = v.timelocks.get(lc(sel)) ?? 0n;
      const secs = BigInt(Math.round(Number(hoursF.el.value) * 3600));
      const r = timelocked([V2_IFACE.encodeFunctionData(secs > cur ? "increaseTimelock" : "decreaseTimelock", [sel, secs])]);
      await send("change a timelock", r.calls, { done: tlDone(r, "Timelock change") });
    },
  });
  const tlRows = TIMELOCKED.filter(([fn]) => (v.timelocks.get(lc(selectorOf(fn))) ?? 0n) > 0n || ["addAdapter", "setIsAllocator", "increaseAbsoluteCap", "increaseRelativeCap", "increaseTimelock"].includes(fn))
    .map(([fn, label]) => { const t = v.timelocks.get(lc(selectorOf(fn))) ?? 0n; return h("tr", null, h("td", { class: "cname" }, label), h("td", null, t === 0n ? "0 (runs at once)" : duration(t))); });
  const timelocks = panel("Timelocks", h("p", { class: "muted sm" }, "How long each curator change waits between submit and execute. Lengthening is itself timelocked; shortening waits the function's current timelock. ", help("vault-timelock")),
    table(["Function", "Timelock"], tlRows, [1]), tlForm);

  el.replaceChildren(head, top, h("div", { class: "mgrid" },
    h("div", { class: "mmain msteps" }, s1, s2, s3, s4, s5, s6, pending, timelocks),
    side(ctx)));
}
