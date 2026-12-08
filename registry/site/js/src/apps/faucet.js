// Test token faucets (registry/oracles/src/Faucet.sol) on the app pages:
// "Get test <symbol>" claims the faucet's amount in one wallet transaction,
// at most once per period per account. The faucets come from the page
// config (build.py: registry state, slugs in FAUCETS); with none the panel
// is left out.

import { Contract, Interface } from "ethers";
import { h, ethersOf, account, fmt, panel, runBatch, callOf, errText, tokenInfo, duration, addrView } from "./common.js";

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

/// The faucet panel, or null when the page has no faucet. `onClaimed` runs
/// after a successful claim (to refresh balances).
export function faucetPanel(env, out, onClaimed) {
  const list = (env.cfg.faucets || []).filter((f) => f.evm);
  if (!list.length) return null;
  const rows = list.map((f) => faucetRow(env, f, out, onClaimed));
  return panel("Test tokens", ...rows.map((r) => r.el));
}

function faucetRow(env, f, out, onClaimed) {
  const faucet = new Contract(f.evm, FAUCET_ABI, ethersOf(env));
  const el = h("div", { class: "faucet" }, h("p", { class: "faint sm" }, "Reading the faucet…"));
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
    const btn = h("button", { type: "button", class: "btn primary sm" }, `Get test ${tok.symbol}`);
    const why = !me ? "Connect a wallet to claim."
      : held < amount ? `The faucet holds ${fmt(held, tok.decimals)} ${tok.symbol}, less than one claim.`
        : left === null ? "Could not read your cooldown."
          : left > 0n ? `Your next claim opens in ${duration(left)}.` : "You can claim now.";
    btn.disabled = !me || held < amount || left === null || left > 0n;
    btn.addEventListener("click", async () => {
      btn.disabled = true;
      const rc = await runBatch(env, out, `claim ${fmt(amount, tok.decimals)} test ${tok.symbol} from the faucet`,
        [await callOf(faucet, "claim", [], "Faucet.claim()")], IFACE);
      await render();
      if (rc && onClaimed) onClaimed();
    });
    el.replaceChildren(
      h("p", { class: "sm" }, `${fmt(amount, tok.decimals)} ${tok.symbol} per account every ${duration(period)}. Test tokens with no value. Faucet: `, addrView(env, f.evm, "faucet address")),
      h("div", { class: "factions" }, btn, h("span", { class: "faint sm fstatus" }, why)),
    );
  };
  env.onAccount(render);
  render();
  return { el, render };
}
