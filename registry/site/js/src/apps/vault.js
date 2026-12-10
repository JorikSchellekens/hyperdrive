// ERC-4626 vault app: deposit, withdraw, redeem with live previews, and
// Ethena sUSDe's cooldown flow (cooldownAssets / cooldownShares, then
// unstake after cooldownDuration) when the vault has it.

import { Contract } from "ethers";
import {
  h, ethersOf, signerOf, account, fmt, tiles, panel, amountInput, addressInput, runTx, runBatch, callOf, approveCalls, action, errText, tokenInfo, addrView, duration,
} from "./common.js";

const VAULT_ABI = [
  "function name() view returns (string)",
  "function symbol() view returns (string)",
  "function decimals() view returns (uint8)",
  "function asset() view returns (address)",
  "function totalAssets() view returns (uint256)",
  "function totalSupply() view returns (uint256)",
  "function balanceOf(address) view returns (uint256)",
  "function convertToAssets(uint256 shares) view returns (uint256)",
  "function maxWithdraw(address owner) view returns (uint256)",
  "function maxRedeem(address owner) view returns (uint256)",
  "function previewDeposit(uint256 assets) view returns (uint256)",
  "function previewWithdraw(uint256 assets) view returns (uint256)",
  "function previewRedeem(uint256 shares) view returns (uint256)",
  "function deposit(uint256 assets, address receiver) returns (uint256)",
  "function withdraw(uint256 assets, address receiver, address owner) returns (uint256)",
  "function redeem(uint256 shares, address receiver, address owner) returns (uint256)",
  // Ethena sUSDe (StakedUSDeV2)
  "function cooldownDuration() view returns (uint24)",
  "function cooldowns(address) view returns (uint104 cooldownEnd, uint152 underlyingAmount)",
  "function cooldownAssets(uint256 assets) returns (uint256 shares)",
  "function cooldownShares(uint256 shares) returns (uint256 assets)",
  "function unstake(address receiver)",
  "error OperationNotAllowed()",
  "error ExcessiveWithdrawAmount()",
  "error ExcessiveRedeemAmount()",
  "error InvalidCooldown()",
  "error InvalidAmount()",
  "error MinSharesViolation()",
];

export async function mount(box, env) {
  const c = env.cfg.contract;
  const p = ethersOf(env);
  const vault = new Contract(c.evm, VAULT_ABI, p);
  const hasCooldown = !!c.cooldown;
  const head = h("div", null, h("p", { class: "faint" }, "Reading the vault…"));
  const mine = h("div");
  const cool = h("div");
  const out = h("div", { class: "txlist" });
  let asset = null, sym = "", dec = 18, cd = 0n;

  const refresh = async () => {
    try {
      const [assetAddr, name, symbol, decimals, ta, ts] = await Promise.all([vault.asset(), vault.name(), vault.symbol(), vault.decimals(), vault.totalAssets(), vault.totalSupply()]);
      asset = await tokenInfo(env, assetAddr);
      sym = symbol;
      dec = Number(decimals);
      const one = 10n ** BigInt(dec);
      const price = await vault.convertToAssets(one);
      if (hasCooldown) {
        cd = await vault.cooldownDuration().catch(() => 0n);
        for (const n of direct) n.textContent = cd > 0n ? "cooldownDuration is above 0, so this reverts (OperationNotAllowed): use Cooldown below." : "";
      }
      head.replaceChildren(tiles([
        ["vault", `${name} (${symbol})`],
        ["asset", h("span", null, `${asset.symbol} `, addrView(env, asset.address, "asset address"))],
        ["totalAssets", `${fmt(ta, asset.decimals)} ${asset.symbol}`],
        ["totalSupply", `${fmt(ts, dec)} ${symbol}`],
        ["1 share", `${fmt(price, asset.decimals, 8)} ${asset.symbol}`],
        hasCooldown ? ["cooldownDuration", cd === 0n ? "0 (withdraw and redeem directly)" : `${duration(cd)} (withdraw through cooldown)`] : null,
      ]));
    } catch (e) {
      head.replaceChildren(h("p", { class: "note err" }, `Could not read the vault: ${errText(e, VAULT_ABI)}`));
      return;
    }
    const me = account(env);
    if (!me) {
      mine.replaceChildren(h("p", { class: "faint sm" }, "Connect a wallet to see your position."));
      cool.replaceChildren();
      return;
    }
    try {
      const [shares, abal, mw, mr] = await Promise.all([vault.balanceOf(me), asset.contract.balanceOf(me), vault.maxWithdraw(me), vault.maxRedeem(me)]);
      const worth = await vault.convertToAssets(shares);
      mine.replaceChildren(tiles([
        ["your shares", h("b", null, `${fmt(shares, dec)} ${sym}`)],
        ["worth", `${fmt(worth, asset.decimals)} ${asset.symbol}`],
        ["your asset balance", `${fmt(abal, asset.decimals)} ${asset.symbol}`],
        ["maxWithdraw", `${fmt(mw, asset.decimals)} ${asset.symbol}`],
        ["maxRedeem", `${fmt(mr, dec)} ${sym}`],
      ]));
      if (hasCooldown) {
        const [end, amount] = await vault.cooldowns(me);
        const now = BigInt(Math.floor(Date.now() / 1000));
        cool.replaceChildren(tiles([
          ["cooling down", `${fmt(amount, asset.decimals)} ${asset.symbol}`],
          ["cooldown ends", end === 0n ? "no cooldown" : end <= now ? `ended (${new Date(Number(end) * 1000).toISOString().replace(".000", "")})` : `in ${duration(end - now)}`],
        ]));
        unstakeBtn.disabled = !(amount > 0n && (end <= now || cd === 0n));
      }
    } catch (e) {
      mine.replaceChildren(h("p", { class: "note err" }, errText(e, VAULT_ABI)));
    }
  };
  const aDec = async () => (asset ? asset.decimals : 18);
  const sDec = async () => dec;
  const preview = (field, fn, unit) => {
    const note = field.note;
    let t;
    field.el.addEventListener("input", () => {
      clearTimeout(t);
      t = setTimeout(async () => {
        try {
          const v = await field.get();
          const [r, d, s] = await fn(v);
          note.replaceChildren(h("span", { class: "faint" }, `${unit} `), h("span", null, `${fmt(r, d)} ${s}`));
        } catch (e) {
          note.replaceChildren();
        }
      }, 300);
    });
  };

  // Deposit: approve the asset, then deposit.
  const dAmt = amountInput("Assets", aDec, async () => (account(env) ? asset.contract.balanceOf(account(env)) : null));
  preview(dAmt, async (v) => [await vault.previewDeposit(v), dec, sym], "previewDeposit:");
  const dep = action("Deposit", out, async () => {
    const v = await dAmt.get();
    const me = account(env);
    if (!me) throw new Error("connect a wallet first");
    const calls = [...(await approveCalls(env, asset, c.evm, v, sym)), await callOf(vault, "deposit", [v, me], `${sym}.deposit(${fmt(v, asset.decimals)} ${asset.symbol}, you)`)];
    await runBatch(env, out, `deposit ${fmt(v, asset.decimals)} ${asset.symbol}`, calls, VAULT_ABI);
    refresh();
  });

  const wAmt = amountInput("Assets", aDec, async () => (account(env) ? vault.maxWithdraw(account(env)) : null));
  preview(wAmt, async (v) => [await vault.previewWithdraw(v), dec, sym], "previewWithdraw: burns");
  const wd = action("Withdraw", out, async () => {
    const v = await wAmt.get();
    const me = account(env);
    const s = await signerOf(env);
    await runTx(env, out, `withdraw ${fmt(v, asset.decimals)} ${asset.symbol}`, () => vault.connect(s).withdraw(v, me, me), VAULT_ABI);
    refresh();
  });

  const rAmt = amountInput("Shares", sDec, async () => (account(env) ? vault.maxRedeem(account(env)) : null));
  preview(rAmt, async (v) => [await vault.previewRedeem(v), asset.decimals, asset.symbol], "previewRedeem:");
  const rd = action("Redeem", out, async () => {
    const v = await rAmt.get();
    const me = account(env);
    const s = await signerOf(env);
    await runTx(env, out, `redeem ${fmt(v, dec)} ${sym}`, () => vault.connect(s).redeem(v, me, me), VAULT_ABI);
    refresh();
  });

  // sUSDe cooldown
  const caAmt = amountInput("Assets", aDec, async () => (account(env) ? vault.maxWithdraw(account(env)) : null));
  const ca = action("Cooldown assets", out, async () => {
    const v = await caAmt.get();
    const s = await signerOf(env);
    await runTx(env, out, `cooldownAssets(${fmt(v, asset.decimals)} ${asset.symbol})`, () => vault.connect(s).cooldownAssets(v), VAULT_ABI);
    refresh();
  });
  const csAmt = amountInput("Shares", sDec, async () => (account(env) ? vault.maxRedeem(account(env)) : null));
  const cs = action("Cooldown shares", out, async () => {
    const v = await csAmt.get();
    const s = await signerOf(env);
    await runTx(env, out, `cooldownShares(${fmt(v, dec)} ${sym})`, () => vault.connect(s).cooldownShares(v), VAULT_ABI);
    refresh();
  });
  const recv = addressInput(env, "Receiver", "empty: your account");
  const unstakeBtn = action("Unstake", out, async () => {
    const r = recv.el.value.trim() ? await recv.get() : account(env);
    const s = await signerOf(env);
    await runTx(env, out, `unstake(${r})`, () => vault.connect(s).unstake(r), VAULT_ABI);
    refresh();
  });

  const direct = [h("p", { class: "faint sm" }), h("p", { class: "faint sm" })];
  const forms = [
    panel("Deposit", h("div", { class: "fform" }, dAmt.wrap, h("div", { class: "factions" }, dep)), h("p", { class: "faint sm" }, "Approves the vault for the asset first when the allowance is short (one wallet confirmation each).")),
    panel("Withdraw", h("div", { class: "fform" }, wAmt.wrap, h("div", { class: "factions" }, wd)), direct[0]),
    panel("Redeem", h("div", { class: "fform" }, rAmt.wrap, h("div", { class: "factions" }, rd)), direct[1]),
  ];
  box.replaceChildren(
    head,
    panel("Your position", mine),
    h("div", { class: "grid2 aforms g3" }, ...forms),
    hasCooldown ? panel("Cooldown",
      h("p", { class: "faint sm" }, "With cooldownDuration above 0, withdraw and redeem revert (OperationNotAllowed): start a cooldown, which moves the assets to the silo, then unstake once it ends."),
      cool,
      h("div", { class: "grid2 aforms" },
        h("div", { class: "fform" }, caAmt.wrap, h("div", { class: "factions" }, ca)),
        h("div", { class: "fform" }, csAmt.wrap, h("div", { class: "factions" }, cs))),
      h("div", { class: "fform arow" }, recv.wrap, h("div", { class: "factions" }, unstakeBtn))) : "",
    panel("Transactions", out),
  );
  env.onAccount(refresh);
  await refresh();
}
