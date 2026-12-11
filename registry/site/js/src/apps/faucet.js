// Test token faucets (registry/oracles/src/Faucet.sol) on the app pages.
// One card per page, under the app header (faucetBar, mounted by apps.js
// when the page config lists faucets; build.py: registry state, slugs in
// FAUCETS). It claims the faucet's amount in one wallet transaction, at most
// once per period per account. Disconnected, its one action is "Connect
// wallet to claim".
//
// faucetPanel(env, out, onClaimed) is what the app modules call. With the
// header card mounted it returns a hidden reference element (scrolling to it
// scrolls to the card) and only registers `out` (where the claim's
// transaction row goes) and `onClaimed` (refresh after a claim). Without the
// shell card (tests, other hosts) it returns the card itself.

import { Contract, Interface } from "ethers";
import { h, ethersOf, account, fmt, runBatch, callOf, errText, tokenInfo, duration, addrView, tokenIcon, skeleton, STRK_FAUCET } from "./common.js";

const FAUCET_ABI = [
  "function token() view returns (address)",
  "function amount() view returns (uint256)",
  "function period() view returns (uint256)",
  "function cooldown(address who) view returns (uint256)",
  "function claim()",
  "error Cooldown(uint256 secondsLeft)",
  "error Empty(uint256 balance, uint256 amount)",
  "error TransferFailed()",
];
const IFACE = new Interface(FAUCET_ABI);

/// The page's faucet card in `slot` (#app-faucet). Called once by apps.js.
export function faucetBar(env, slot) {
  const list = (env.cfg.faucets || []).filter((f) => f.evm);
  if (!list.length) return;
  env.faucetHooks ||= [];
  env.faucetOuts ||= [];
  const own = h("div", { class: "txlist", hidden: true });
  const outOf = () => env.faucetOuts.find((o) => o.isConnected) || own;
  const done = () => env.faucetHooks.forEach((fn) => { try { fn(); } catch (e) { /* app refresh */ } });
  const card = h("section", { class: "faucet-card", id: "faucet", "aria-label": "Test tokens" }, ...list.map((f) => faucetRow(env, f, outOf, done).el));
  env.faucetCard = card;
  slot.replaceChildren(card, own);
}

/// For the app modules: see the header comment.
export function faucetPanel(env, out, onClaimed) {
  const list = (env.cfg.faucets || []).filter((f) => f.evm);
  if (!list.length) return null;
  if (env.shellFaucet) {
    env.faucetOuts ||= [];
    env.faucetHooks ||= [];
    if (out && !env.faucetOuts.includes(out)) env.faucetOuts.push(out);
    if (onClaimed) env.faucetHooks.push(onClaimed);
    const ref = h("div", { class: "faucet-ref", hidden: true });
    // Apps set an id and scroll to what they got; both go to the card.
    Object.defineProperty(ref, "id", { get: () => "", set: () => {} });
    ref.scrollIntoView = (o) => {
      const c = env.faucetCard;
      if (!c) return;
      c.scrollIntoView(o || { block: "center" });
      c.classList.remove("flash");
      void c.offsetWidth;
      c.classList.add("flash");
    };
    return ref;
  }
  return h("section", { class: "faucet-card" }, ...list.map((f) => faucetRow(env, f, () => out, onClaimed).el));
}

function faucetRow(env, f, outOf, onClaimed) {
  const faucet = new Contract(f.evm, FAUCET_ABI, ethersOf(env));
  const el = h("div", { class: "faucet" }, skeleton("lines", 1));
  const render = async () => {
    let tok, amount, period, held;
    try {
      const t = await faucet.token();
      [tok, amount, period] = await Promise.all([tokenInfo(env, t), faucet.amount(), faucet.period()]);
      held = await tok.contract.balanceOf(f.evm);
    } catch (e) {
      el.replaceChildren(h("p", { class: "note err" }, `Could not read the faucet: ${errText(e, IFACE)}`));
      return;
    }
    const me = account(env);
    let left = null;
    if (me) {
      try {
        left = await faucet.cooldown(me);
      } catch (e) { /* shown as unknown */ }
    }
    const per = Number(period) === 86400 ? "per day" : `every ${duration(period)}`;
    const what = h("div", { class: "fc-t" }, h("b", null, `Test ${tok.symbol}: ${fmt(amount, tok.decimals)} ${per}, no value.`),
      h("span", { class: "fc-s" }, "Faucet ", addrView(env, f.evm, "faucet address"), " · Fees are paid in Sepolia STRK: ",
        h("a", { href: STRK_FAUCET, target: "_blank", rel: "noopener" }, "Starknet faucet", h("span", { class: "sr" }, " (opens in a new tab)"))));
    let btn, why;
    if (!me) {
      btn = h("button", { type: "button", class: "btn primary sm", "data-open-wallet": "" }, "Connect wallet to claim");
      btn.addEventListener("click", () => env.openWallet && env.openWallet());
      why = "";
    } else {
      btn = h("button", { type: "button", class: "btn primary sm" }, `Get test ${tok.symbol}`);
      why = held < amount ? `The faucet holds ${fmt(held, tok.decimals)} ${tok.symbol}, less than one claim.`
        : left === null ? "Could not read your cooldown."
          : left > 0n ? `Your next claim opens in ${duration(left)}.` : "You can claim now.";
      btn.disabled = held < amount || left === null || left > 0n;
      btn.addEventListener("click", async () => {
        btn.disabled = true;
        const out = outOf();
        if (out) out.hidden = false;
        const app = env.cfg.app;
        const next = app === "uniswap" ? { label: `Swap ${tok.symbol} for STRK`, onclick: () => { location.hash = "#/swap"; } }
          : app === "morpho" ? { label: `Lend ${tok.symbol} in Earn`, onclick: () => { location.hash = "#earn"; } }
            : app === "seaport" ? { label: "Browse items", onclick: () => { location.hash = "#/"; } }
              : { label: `Swap ${tok.symbol} on Uniswap`, href: "/apps/uniswap/#/swap" };
        const rc = await runBatch(env, out, `claim ${fmt(amount, tok.decimals)} test ${tok.symbol} from the faucet`,
          [await callOf(faucet, "claim", [], "Faucet.claim()")], IFACE,
          { done: `${fmt(amount, tok.decimals)} ${tok.symbol} added to your account.`, next });
        await render();
        if (rc && onClaimed) onClaimed();
      });
    }
    el.replaceChildren(tokenIcon(tok.symbol, 32), what,
      h("div", { class: "fc-a" }, why ? h("span", { class: "faint sm fstatus" }, why) : null, btn));
  };
  env.onAccount(render);
  render();
  return { el, render };
}
