// Proposal builder: a title, a description and a list of actions made
// from templates, bundled in one proposal: accepting a protocol of the
// directory (a read on one of its contracts that links the proposal to it),
// a fee recipient, token streams paid by the timelock, Morpho Blue owner
// calls, the PoolManager's protocol fee controller, a treasury transfer, or
// any call. Each action is encoded with ethers and shown decoded the way
// the proposal page will show it; "Submit proposal" sends Governor.propose
// in one wallet transaction. #/new?protocol=<key> starts a plan for one
// protocol (the directory's "Propose a plan").

import { Interface, Contract, getAddress } from "ethers";
import { h, fmt, panel, input, select, addressInput, parseAmount, runBatch, callOf, action, errText, short, duration } from "./common.js";
import { MORPHO_OWNER_ABI, POOL_MANAGER_OWNER_ABI, STREAMS_ABI, TOKEN_ABI } from "./governance-abi.js";
import { actionItem, myVotes, marketNames, proposalIdOf, votesText, ERR_ABI } from "./governance.js";

const MORPHO = new Interface(MORPHO_OWNER_ABI);
const PM = new Interface(POOL_MANAGER_OWNER_ABI);
const STREAMS = new Interface(STREAMS_ABI);
const TOKEN = new Interface(TOKEN_ABI);
const WAD = 10n ** 18n;
const U64 = (1n << 64n) - 1n, U128 = (1n << 128n) - 1n;

function textArea(label, rows, placeholder) {
  const id = `gta${Math.random().toString(36).slice(2, 8)}`;
  const el = h("textarea", { id, class: "gta", rows: String(rows), placeholder });
  return { el, wrap: h("div", { class: "fld" }, h("label", { for: id }, h("span", { class: "pn" }, label)), el) };
}

/// Percent text ("91.5") -> 1e18-scaled fraction.
function pctWad(f, max) {
  let v;
  try {
    v = parseAmount(f.value, 16);
  } catch (e) {
    f.el.setAttribute("aria-invalid", "true");
    throw new Error(`${f.wrap.querySelector(".pn").textContent}: ${e.message}`);
  }
  if (v > max) {
    f.el.setAttribute("aria-invalid", "true");
    throw new Error(`${f.wrap.querySelector(".pn").textContent}: at most ${fmt(max * 100n, 18)}%`);
  }
  return v;
}

/// The directory's protocols (build.py protocol_cfg) and their fee recipient setters.
const protos = (ctx) => (ctx.env.cfg.protocols || []).filter((p) => (p.contracts || []).some((c) => c.noop));
const feeSetters = (ctx) => (ctx.env.cfg.protocols || []).flatMap((p) => (p.fees || []).map((f) => ({ ...f, key: p.key })));
const netName = (ctx) => (ctx.env.net && ctx.env.net.name) || "this network";

/// The description outline of a plan; a business-licensed protocol gets a license line.
export function planOutline(p) {
  const lines = [
    "Proposer: who you are (the original team or an independent builder) and how to reach you.",
    "Plan: what you will run, build or grow, and when.",
    "Terms: the revenue share (a fee recipient or a 0xSplits split), the TokenStreams you ask for, other conditions.",
  ];
  if (p && p.license) lines.push(`License: ${p.license.name} is ${p.license.spdx}${p.license.licensor ? ` (licensor: ${p.license.licensor})` : ""}. Production use on mainnet needs the licensor's permission${p.license.converts_by ? ` until ${p.license.converts_by}` : ""}.`);
  lines.push("Discussion: a link to the GitHub issue for this plan.");
  return lines.join("\n");
}

/// The templates: { key, title, needs (ctx -> reason it is unavailable or null), form(ctx, params) -> { el, build() -> [{ target, value, data }] } }.
const TEMPLATES = [
  {
    key: "accept", title: "Accept a protocol",
    needs: (ctx) => (protos(ctx).length ? null : "no protocol in the directory"),
    form(ctx, params) {
      const ps = protos(ctx);
      const p = select("Protocol", ps.map((x) => [x.key, x.name]));
      const c = select("Contract", []);
      const lic = h("p", { class: "lnote sm" });
      const how = h("p", { class: "faint sm" });
      const cur = () => ps.find((x) => x.key === p.el.value) || ps[0];
      const contract = () => cur().contracts.find((k) => k.slug === c.el.value);
      const fill = () => {
        const x = cur();
        c.el.replaceChildren(...x.contracts.filter((k) => k.noop).map((k) => h("option", { value: k.slug }, k.name)));
        lic.replaceChildren(x.license ? x.license.note + (x.license.licensor ? ` Licensor: ${x.license.licensor.replace(/\.$/, "")}.` : "") : "");
        lic.hidden = !x.license;
        explain();
      };
      const explain = () => {
        const k = contract();
        how.replaceChildren(k ? `The timelock calls ${k.name}.${k.noop}: a read that changes nothing. It puts the contract in the proposal's targets, which links the proposal to ${cur().name} in the protocol directory. Write your terms in the description.` : "");
      };
      if (params && params.get("protocol") && ps.some((x) => x.key === params.get("protocol"))) p.el.value = params.get("protocol");
      fill();
      p.el.addEventListener("change", fill);
      c.el.addEventListener("change", explain);
      return {
        el: [p.wrap, c.wrap, how, lic],
        protocol: cur,
        build: async () => {
          const k = contract();
          if (!k) throw new Error("contract: choose a contract");
          const iface = new Interface([`function ${k.noop} view`]);
          return [{ target: getAddress(k.evm), value: 0n, data: iface.encodeFunctionData(iface.fragments[0], []) }];
        },
      };
    },
  },
  {
    key: "feeTo", title: "Set a fee recipient",
    needs: (ctx) => (feeSetters(ctx).length ? null : "no contract with a fee recipient is deployed"),
    form(ctx, params) {
      const fs = feeSetters(ctx);
      const c = select("Contract", fs.map((f, i) => [String(i), `${f.name}: ${f.fn.replace(/\(.*$/, "")}`]));
      const want = params && params.get("protocol");
      if (want && fs.some((f) => f.key === want)) c.el.value = String(fs.findIndex((f) => f.key === want));
      const splits = ctx.env.cfg.splits;
      const kind = select("Recipient type", [["address", "An address"], ["split", splits ? "A 0xSplits split (paste its address)" : `A 0xSplits split (not deployed on ${netName(ctx)})`]]);
      if (!splits) kind.el.querySelector("option[value=split]").disabled = true;
      const a = addressInput(ctx.env, "recipient");
      const use = h("button", { type: "button", class: "lnk sm", onclick: () => { a.value = ctx.timelockEvm; a.el.dispatchEvent(new Event("input", { bubbles: true })); } }, "Use the timelock");
      a.wrap.querySelector("label").append(use);
      const what = h("p", { class: "faint sm" });
      const owner = h("p", { class: "sm" });
      const split = h("p", { class: "faint sm" }, splits
        ? "A revenue share: create a 0xSplits v2 split at PullSplitFactory (createSplit) with the recipients and their shares, then paste the split's address."
        : `A revenue share through a 0xSplits v2 split needs 0xSplits deployed on ${netName(ctx)}. It is a catalog candidate and not deployed yet, so the recipient is a plain address for now.`);
      const f = () => fs[Number(c.el.value)] || fs[0];
      const show = () => {
        const x = f();
        what.replaceChildren(`${x.name}.${x.fn}: the address ${x.what}.`);
        owner.replaceChildren();
        owner.hidden = true;
        new Contract(x.evm, ["function owner() view returns (address)"], ctx.provider).owner().then((o) => {
          if (getAddress(o) === ctx.timelockEvm) return;
          owner.hidden = false;
          owner.replaceChildren(h("span", { class: "vbad sm" }, `The owner of ${x.name} is ${short(o)}, not the timelock: the call reverts unless the timelock owns it when the proposal executes.`));
        }, () => {});
      };
      c.el.addEventListener("change", show);
      show();
      return {
        el: [c.wrap, kind.wrap, a.wrap, what, owner, split],
        build: async () => {
          const x = f();
          const iface = new Interface([`function ${x.fn}`]);
          return [{ target: getAddress(x.evm), value: 0n, data: iface.encodeFunctionData(iface.fragments[0], [await a.get()]) }];
        },
      };
    },
  },
  {
    key: "lltv", title: "Enable an LLTV on Morpho Blue",
    needs: (ctx) => (ctx.morpho ? null : "Morpho Blue is not deployed"),
    form(ctx) {
      const f = input({ label: "LLTV", hint: "percent, below 100", placeholder: "91.5", inputmode: "decimal" });
      const note = h("p", { class: "faint sm" }, "Markets can then be created with this liquidation loan-to-value. Morpho Blue never disables an LLTV.");
      f.el.addEventListener("input", async () => {
        try {
          const v = parseAmount(f.value, 16);
          f.note.replaceChildren((await ctx.morpho.isLltvEnabled(v)) ? h("span", { class: "vbad sm" }, "already enabled: the call would revert") : h("span", { class: "faint" }, "not enabled yet"));
        } catch (e) { f.note.replaceChildren(); }
      });
      return { el: [f.wrap, note], build: async () => [{ target: ctx.morpho.target, value: 0n, data: MORPHO.encodeFunctionData("enableLltv", [pctWad(f, WAD - 1n)]) }] };
    },
  },
  {
    key: "irm", title: "Enable an interest rate model on Morpho Blue",
    needs: (ctx) => (ctx.morpho ? null : "Morpho Blue is not deployed"),
    form(ctx) {
      const a = addressInput(ctx.env, "IRM", "EVM or Starknet address of the IRM");
      return { el: [a.wrap], build: async () => [{ target: ctx.morpho.target, value: 0n, data: MORPHO.encodeFunctionData("enableIrm", [await a.get()]) }] };
    },
  },
  {
    key: "fee", title: "Set a Morpho Blue market fee",
    needs: (ctx) => (ctx.morpho ? null : "Morpho Blue is not deployed"),
    form(ctx) {
      const s = select("Market", [["", "Reading CreateMarket logs…"]]);
      marketNames(ctx).then((ms) => {
        s.el.replaceChildren(...(ms.length ? ms.map((m, i) => h("option", { value: String(i) }, m.name)) : [h("option", { value: "" }, "No markets yet")]));
        s.el.dispatchEvent(new Event("change", { bubbles: true }));
      });
      const f = input({ label: "Fee", hint: "percent of interest, at most 25", placeholder: "10", inputmode: "decimal" });
      const note = h("p", { class: "faint sm" }, "The fee goes to Morpho Blue's fee recipient (set it with its own template if it is unset).");
      return {
        el: [s.wrap, f.wrap, note],
        build: async () => {
          const m = (ctx.markets || [])[Number(s.el.value)];
          if (!m || s.el.value === "") throw new Error("market: choose a market");
          return [{ target: ctx.morpho.target, value: 0n, data: MORPHO.encodeFunctionData("setFee", [m.params, pctWad(f, WAD / 4n)]) }];
        },
      };
    },
  },
  {
    key: "feeRecipient", title: "Set the Morpho Blue fee recipient",
    needs: (ctx) => (ctx.morpho ? null : "Morpho Blue is not deployed"),
    form(ctx) {
      const a = addressInput(ctx.env, "fee recipient");
      const use = h("button", { type: "button", class: "lnk sm", onclick: () => { a.value = ctx.timelockEvm; } }, "Use the timelock");
      a.wrap.querySelector("label").append(use);
      return { el: [a.wrap], build: async () => [{ target: ctx.morpho.target, value: 0n, data: MORPHO.encodeFunctionData("setFeeRecipient", [await a.get()]) }] };
    },
  },
  {
    key: "feeController", title: "Set the Uniswap v4 protocol fee controller",
    needs: (ctx) => (ctx.poolManager ? null : "the PoolManager is not deployed"),
    form(ctx) {
      const a = addressInput(ctx.env, "controller");
      const note = h("p", { class: "faint sm" }, "PoolManager.setProtocolFeeController: the controller may then set the protocol fee of each pool.");
      ctx.poolManager.protocolFeeController().then((c) => note.append(` Current controller: ${short(c)}.`), () => {});
      return { el: [a.wrap, note], build: async () => [{ target: ctx.poolManager.target, value: 0n, data: PM.encodeFunctionData("setProtocolFeeController", [await a.get()]) }] };
    },
  },
  {
    key: "stream", title: "Create a TokenStream from the treasury",
    needs: (ctx) => (ctx.streamsC ? (ctx.treasury.length ? null : "no treasury token") : "TokenStreams is not deployed"),
    form(ctx) {
      const tok = select("Token", ctx.treasury.map((t, i) => [String(i), t.symbol]));
      const rec = addressInput(ctx.env, "recipient", "the recipient withdraws; EVM or Starknet address");
      const amt = input({ label: "Total amount", placeholder: "1000", inputmode: "decimal" });
      const days = input({ label: "Duration", hint: "days", placeholder: "30", inputmode: "numeric" });
      const sum = h("p", { class: "faint sm" });
      const calc = () => {
        const t = ctx.treasury[Number(tok.el.value)];
        const total = parseAmount(amt.value, t.decimals);
        const secs = BigInt(Math.round(Number(days.value) * 86400));
        if (!(secs > 0n) || secs > U64) throw new Error("duration: enter a number of days above 0");
        const rate = total / secs;
        if (rate === 0n) throw new Error("total amount: too small for the duration (less than 1 base unit per second)");
        if (rate > U128) throw new Error("total amount: too large");
        return { t, rate, secs, total: rate * secs };
      };
      const show = () => {
        try {
          const c = calc();
          sum.replaceChildren(`${fmt(c.rate, c.t.decimals, 8)} ${c.t.symbol} per second (${fmt(c.rate * 86400n, c.t.decimals, 4)} per day) for ${duration(c.secs)}: ${fmt(c.total, c.t.decimals)} ${c.t.symbol} in total, rounded down to whole base units per second.`);
          c.t.contract.balanceOf(ctx.timelockEvm).then((b) => { if (b < c.total) sum.append(h("span", { class: "vbad sm" }, ` The timelock holds ${fmt(b, c.t.decimals, 4)} ${c.t.symbol}: execution would revert unless it receives more first.`)); }, () => {});
        } catch (e) {
          sum.replaceChildren();
        }
      };
      [tok.el, amt.el, days.el].forEach((x) => x.addEventListener("input", show));
      tok.el.addEventListener("change", show);
      return {
        el: [tok.wrap, rec.wrap, amt.wrap, days.wrap, sum, h("p", { class: "faint sm" }, "Two actions: the token's approve(TokenStreams, total), then TokenStreams.create(recipient, token, rate per second, duration). The recipient withdraws as it accrues; a later proposal can cancel it.")],
        build: async () => {
          const r = await rec.get();
          const c = calc();
          return [
            { target: c.t.address, value: 0n, data: TOKEN.encodeFunctionData("approve", [ctx.streamsC.target, c.total]) },
            { target: ctx.streamsC.target, value: 0n, data: STREAMS.encodeFunctionData("create", [r, c.t.address, c.rate, c.secs]) },
          ];
        },
      };
    },
  },
  {
    key: "cancel", title: "Cancel a stream",
    needs: (ctx) => (ctx.streamsC ? null : "TokenStreams is not deployed"),
    form(ctx, params) {
      const s = select("Stream", [["", "Reading streams…"]]);
      (async () => {
        const { loadStreams } = await import("./governance-streams.js");
        const all = await loadStreams(ctx);
        const open = all.filter((x) => getAddress(x.payer) === ctx.timelockEvm && x.stop > ctx.now);
        s.el.replaceChildren(...(open.length ? open.map((x) => h("option", { value: x.id.toString() }, `#${x.id} to ${short(x.recipient)}: ${x.tokenLabel}, ends ${duration(Number(x.stop - ctx.now))} from now`)) : [h("option", { value: "" }, "No running stream paid by the timelock")]));
        if (params && params.get("stream")) s.el.value = params.get("stream");
        s.el.dispatchEvent(new Event("change", { bubbles: true }));
      })().catch((e) => s.el.replaceChildren(h("option", { value: "" }, `Could not read streams: ${errText(e)}`)));
      return {
        el: [s.wrap, h("p", { class: "faint sm" }, "TokenStreams.cancel(id): what has not streamed yet goes back to the timelock; the recipient can still withdraw what accrued.")],
        build: async () => {
          if (s.el.value === "") throw new Error("stream: choose a stream");
          return [{ target: ctx.streamsC.target, value: 0n, data: STREAMS.encodeFunctionData("cancel", [BigInt(s.el.value)]) }];
        },
      };
    },
  },
  {
    key: "transfer", title: "Transfer tokens from the treasury",
    needs: (ctx) => (ctx.treasury.length ? null : "no treasury token"),
    form(ctx) {
      const tok = select("Token", ctx.treasury.map((t, i) => [String(i), t.symbol]));
      const to = addressInput(ctx.env, "to");
      const amt = input({ label: "Amount", placeholder: "100", inputmode: "decimal" });
      const warn = h("p", { class: "faint sm" });
      const check = () => {
        const t = ctx.treasury[Number(tok.el.value)];
        warn.replaceChildren(t === ctx.strk ? "STRK is Starknet's native token: its adapter pays only the account that sends the execute transaction or a registered contract, so a payment to another account reverts. Use a stream for people." : "");
      };
      tok.el.addEventListener("change", check);
      check();
      return {
        el: [tok.wrap, to.wrap, amt.wrap, warn],
        build: async () => {
          const t = ctx.treasury[Number(tok.el.value)];
          return [{ target: t.address, value: 0n, data: TOKEN.encodeFunctionData("transfer", [await to.get(), parseAmount(amt.value, t.decimals)]) }];
        },
      };
    },
  },
  {
    key: "custom", title: "Custom call",
    needs: () => null,
    form(ctx) {
      const target = addressInput(ctx.env, "target");
      const sig = input({ label: "Function", hint: "Solidity signature", placeholder: "function setFoo(uint256 x)", mono: true });
      const args = input({ label: "Arguments", hint: "JSON array", placeholder: '["1000", "0x..."]', mono: true });
      return {
        el: [target.wrap, sig.wrap, args.wrap],
        build: async () => {
          const t = await target.get();
          let iface, fn;
          try {
            const s = sig.value.trim();
            iface = new Interface([s.startsWith("function") ? s : `function ${s}`]);
            fn = iface.fragments[0];
          } catch (e) {
            throw new Error(`function: ${e.shortMessage || e.message}`);
          }
          let a;
          try {
            a = args.value.trim() ? JSON.parse(args.value) : [];
            if (!Array.isArray(a)) throw new Error("not an array");
          } catch (e) {
            throw new Error(`arguments: a JSON array, like ["1", "0xabc..."] (${e.message})`);
          }
          try {
            return [{ target: t, value: 0n, data: iface.encodeFunctionData(fn, a) }];
          } catch (e) {
            throw new Error(`arguments: ${e.shortMessage || e.message}`);
          }
        },
      };
    },
  },
];

export async function builderView(ctx, params, rerender) {
  const env = ctx.env;
  const title = input({ label: "Title", placeholder: "Enable LLTV 91.5% on Morpho Blue" });
  const desc = textArea("description", 7, "What the proposal does and why. Plain text; the first line above is the title.");
  // A plan's terms: the outline, for the protocol of the first "Accept a protocol" action if there is one.
  const outline = h("button", { type: "button", class: "lnk sm", onclick: () => {
    const acc = items.find((it) => it.tpl.key === "accept");
    const text = planOutline(acc ? acc.f.protocol() : null);
    desc.el.value = desc.el.value.trim() ? `${desc.el.value.trim()}\n\n${text}` : text;
    desc.el.focus();
  } }, "Insert a plan outline");
  desc.wrap.querySelector("label").append(outline);
  const actions = h("div", { class: "gbuild-actions" });
  const items = [];
  const empty = h("p", { class: "faint sm" }, "No actions yet: add one from a template.");
  const preview = h("div");

  const add = (tpl) => {
    const f = tpl.form(ctx, params);
    const err = h("p", { class: "note err" });
    const dec = h("ol", { class: "gactions" });
    const item = { tpl, f, err, dec };
    const update = async () => {
      err.replaceChildren();
      try {
        const calls = await f.build();
        const markets = await marketNames(ctx);
        dec.replaceChildren(...calls.map((c) => actionItem(ctx, ctx.tokens, c.target, c.value, c.data, markets)));
      } catch (e) {
        dec.replaceChildren();
      }
    };
    let timer;
    const card = h("div", { class: "apanel gaction-card" },
      h("div", { class: "gact-h" }, h("b", null, tpl.title),
        h("button", { type: "button", class: "lnk sm", style: "margin-left:auto", onclick: () => { items.splice(items.indexOf(item), 1); card.remove(); sync(); } }, "Remove")),
      h("div", { class: "fform" }, ...f.el), err, dec);
    card.addEventListener("input", () => { clearTimeout(timer); timer = setTimeout(update, 300); });
    card.addEventListener("change", () => { clearTimeout(timer); timer = setTimeout(update, 300); });
    item.card = card;
    item.update = update;
    items.push(item);
    actions.append(card);
    sync();
    // The first preview runs before anything is typed: do not flag empty fields.
    setTimeout(() => update().then(() => card.querySelectorAll("[aria-invalid]").forEach((x) => x.removeAttribute("aria-invalid"))), 0);
    return item;
  };
  const sync = () => { empty.hidden = items.length > 0; };

  const pick = h("select", { "aria-label": "Template" }, TEMPLATES.map((t) => {
    const why = t.needs(ctx);
    return h("option", { value: t.key, disabled: why ? true : null }, why ? `${t.title} (${why})` : t.title);
  }));
  const addBtn = h("button", { type: "button", class: "btn sm" }, "Add action");
  addBtn.addEventListener("click", () => add(TEMPLATES.find((t) => t.key === pick.value)));

  // Prefill from the link (#/new?template=cancel&stream=3, #/new?protocol=morpho).
  const pre = params && params.get("template") ? TEMPLATES.find((t) => t.key === params.get("template") && !t.needs(ctx)) : null;
  if (pre) {
    add(pre);
    if (pre.key === "cancel" && params.get("stream")) title.value = `Cancel stream #${params.get("stream")}`;
    if (pre.key === "stream") title.value = "Start a token stream";
  }
  const plan = params && params.get("protocol") ? protos(ctx).find((p) => p.key === params.get("protocol")) : null;
  if (plan && !pre) {
    add(TEMPLATES.find((t) => t.key === "accept"));
    title.value = `Plan for ${plan.name}`;
    desc.el.value = planOutline(plan);
  }

  // Who may propose.
  const my = await myVotes(ctx).catch(() => null);
  const gate = !my ? h("p", { class: "faint sm" }, "Connect a Starknet wallet to submit.")
    : (my.votes ?? 0n) >= ctx.threshold ? h("p", { class: "vok sm" }, `You have ${votesText(my.votes)}; the threshold is ${votesText(ctx.threshold)}.`)
      : h("p", { class: "vbad sm" }, `Proposing needs ${votesText(ctx.threshold)}; you have ${votesText(my.votes ?? 0n)}. `, h("a", { href: "#/delegate" }, "Lock STRK and delegate to yourself"), " first.");

  const submit = action("Submit proposal", ctx.out, async () => {
    const t = title.value.trim();
    if (!t) {
      title.el.setAttribute("aria-invalid", "true");
      throw new Error("title: enter a title");
    }
    if (!items.length) throw new Error("add at least one action");
    const calls = [];
    for (const it of items) {
      it.err.replaceChildren();
      try {
        calls.push(...(await it.f.build()));
      } catch (e) {
        it.err.replaceChildren(e.message);
        throw new Error(`${it.tpl.title}: ${e.message}`);
      }
    }
    const description = `# ${t}\n\n${desc.el.value.trim()}`.trim();
    const targets = calls.map((c) => c.target), values = calls.map((c) => c.value), datas = calls.map((c) => c.data);
    const id = proposalIdOf(targets, values, datas, description);
    const rc = await runBatch(env, ctx.out, `propose "${t}"`, [await callOf(ctx.governor, "propose", [targets, values, datas, description],
      `Governor.propose(${calls.length} action${calls.length === 1 ? "" : "s"}, "${t.length > 48 ? t.slice(0, 48) + "…" : t}")`)], new Interface(ERR_ABI));
    if (rc) rerender(`#/proposal/${id}`);
  });

  title.el.addEventListener("input", () => title.el.removeAttribute("aria-invalid"));
  return h("div", null,
    panel("New proposal",
      h("p", { class: "faint sm" }, `A proposal is a list of calls the timelock makes if it passes. Voting opens ${duration(ctx.votingDelay)} after it is submitted and lasts ${duration(ctx.votingPeriod)}; `
        + `a passed proposal is queued, then executed ${ctx.minDelay === null ? "after the timelock delay" : duration(ctx.minDelay)} later.`),
      h("div", { class: "fform" }, title.wrap, desc.wrap)),
    panel("Actions", empty, actions,
      h("div", { class: "fform arow" }, h("div", { class: "fld" }, h("label", null, h("span", { class: "pn" }, "Template")), pick), h("div", { class: "factions" }, addBtn))),
    panel("Submit", gate, h("div", { class: "factions" }, submit), preview));
}

export { TEMPLATES };
