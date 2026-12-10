// Token streams (registry/governance/src/TokenStreams.sol): every stream
// with its recipient, rate, period and what has streamed, live; withdraw
// for the recipient; cancelling a stream the timelock pays is a governance
// action, so it links to the proposal builder.

import { getAddress } from "ethers";
import { h, fmt, tiles, emptyState, panel, account, runBatch, callOf, action, errText, short, duration, tokenInfo, stackTable } from "./common.js";
import { when } from "./governance.js";

/// All streams: [{ id, payer, recipient, token, tok, tokenLabel, rate, start, stop, withdrawn, cancelled }].
export async function loadStreams(ctx) {
  const c = ctx.streamsC;
  const n = Number(await c.count());
  const from = (ctx.env.cfg.gov.streams || {}).deploy_block || 0;
  const [rows, cancels] = await Promise.all([
    Promise.all(Array.from({ length: n }, (_, i) => c.streams(i))),
    c.queryFilter(c.filters.Cancelled(), from, "latest").catch(() => []),
  ]);
  const cancelled = new Set(cancels.map((l) => l.args.id.toString()));
  await ctx.refreshClock();
  return Promise.all(rows.map(async (s, i) => {
    const tok = ctx.tokens.get(s.token.toLowerCase()) || (await tokenInfo(ctx.env, s.token).catch(() => null));
    return {
      id: BigInt(i), payer: getAddress(s.payer), recipient: getAddress(s.recipient), token: getAddress(s.token), tok, tokenLabel: tok ? tok.symbol : short(s.token),
      rate: s.ratePerSecond, start: s.start, stop: s.stop, withdrawn: s.withdrawn, cancelled: cancelled.has(String(i)),
    };
  }));
}

const streamedAt = (s, t) => s.rate * ((t < s.stop ? (t > s.start ? t : s.start) : s.stop) - s.start);

export async function streamsView(ctx, rerender) {
  const env = ctx.env;
  if (!ctx.streamsC) return h("p", { class: "faint" }, "TokenStreams is not deployed on this network.");
  let list;
  try {
    list = await loadStreams(ctx);
  } catch (e) {
    return h("p", { class: "note err" }, `Could not read the streams: ${errText(e)}`);
  }
  const me = account(env);
  const chainNow = ctx.now;
  const t0 = Date.now();
  const nowT = () => chainNow + BigInt(Math.floor((Date.now() - t0) / 1000));
  const running = list.filter((s) => s.stop > chainNow);
  const mine = me ? list.filter((s) => s.recipient === getAddress(me)) : [];
  const dec = (s) => (s.tok ? s.tok.decimals : 18);
  const amt = (s, v, max = 4) => `${fmt(v, dec(s), max)} ${s.tokenLabel}`;

  const live = [];
  const rows = [...list].reverse().map((s) => {
    const streamedCell = h("td", { class: "num", "data-label": "Streamed" });
    const availCell = h("td", { class: "num", "data-label": "Available" });
    live.push(() => {
      const st = streamedAt(s, nowT());
      streamedCell.textContent = `${amt(s, st)} of ${amt(s, s.rate * (s.stop - s.start), 2)}`;
      availCell.textContent = amt(s, st - s.withdrawn);
    });
    const status = s.cancelled ? h("span", { class: "gstate s-canceled" }, "Cancelled") : s.stop > chainNow ? h("span", { class: "gstate s-active" }, "Streaming") : h("span", { class: "gstate s-executed" }, "Ended");
    const acts = [];
    if (me && s.recipient === getAddress(me)) {
      acts.push(action("Withdraw", ctx.out, async () => {
        const rc = await runBatch(env, ctx.out, `withdraw stream #${s.id}`, [await callOf(ctx.streamsC, "withdraw", [s.id], `TokenStreams.withdraw(${s.id})`)], ctx.iface);
        if (rc) rerender();
      }, "btn primary sm"));
    }
    if (s.payer === ctx.timelockEvm && s.stop > chainNow) acts.push(h("a", { class: "btn sm", href: `#/new?template=cancel&stream=${s.id}` }, "Propose cancel"));
    return h("tr", null,
      h("td", { class: "cname" }, h("b", null, `#${s.id}`), " ", status),
      h("td", { "data-label": "Recipient" }, h("span", { class: "mono", title: s.recipient }, short(s.recipient)), me && s.recipient === getAddress(me) ? h("span", { class: "faint sm" }, " (you)") : null),
      h("td", { "data-label": "Payer" }, s.payer === ctx.timelockEvm ? "timelock" : h("span", { class: "mono", title: s.payer }, short(s.payer))),
      h("td", { class: "num", "data-label": "Rate" }, `${amt(s, s.rate * 86400n, 4)} / day`),
      h("td", { "data-label": "Period" }, h("span", { class: "sm" }, `${when(s.start)} to ${when(s.stop)}`), h("div", { class: "faint sm" }, s.stop > chainNow ? `ends in ${duration(Number(s.stop - chainNow))}` : `${duration(Number(s.stop - s.start))}`)),
      streamedCell, availCell,
      h("td", { "data-label": "" }, h("div", { class: "factions" }, acts)));
  });
  const tick = () => live.forEach((f) => f());
  tick();
  const timer = setInterval(() => { if (!document.body.contains(table)) clearInterval(timer); else tick(); }, 1000);

  const table = list.length
    ? stackTable(h("div", { class: "table rtable" }, h("table", null,
      h("thead", null, h("tr", null, ["Stream", "Recipient", "Payer", "Rate", "Period", "Streamed", "Available", ""].map((t) => h("th", null, t)))),
      h("tbody", null, rows))), { 0: "pri", 2: "lo", 4: "wide", 7: "act" })
    : emptyState({ icon: "drop", title: "No streams yet", text: "A stream starts when a proposal that creates one is executed.", action: { label: "Propose a stream", href: "#/new?template=stream" } });
  const committed = new Map();
  for (const s of running) committed.set(s.tokenLabel, (committed.get(s.tokenLabel) || 0n) + s.rate * (s.stop - s.start) - streamedAt(s, chainNow));
  const byToken = new Map(list.map((s) => [s.tokenLabel, s]));
  return h("div", null,
    panel("Streams", tiles([
      ["streams", String(list.length)],
      ["running", String(running.length)],
      ...[...committed].map(([sym, v]) => [`still to stream (${sym})`, amt(byToken.get(sym), v, 2)]),
      ["yours", me ? String(mine.length) : "connect a wallet"],
    ]),
    h("div", { class: "factions gacts" }, h("a", { class: "btn primary sm", href: "#/new?template=stream" }, "Propose a stream"),
      h("span", { class: "faint sm" }, "Streams are paid by the timelock: starting or cancelling one is a proposal. The recipient withdraws what has accrued at any time.")),
    table));
}
