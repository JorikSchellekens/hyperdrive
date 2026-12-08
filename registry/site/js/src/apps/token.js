// Token app: an ERC20 (balance, transfer, approve, allowance) or an ERC721
// (owned tokens, transfer), in ethers v6 over the EIP-1193 provider.

import { Contract } from "ethers";
import {
  h, ERC20_ABI, ethersOf, signerOf, account, fmt, tiles, panel, input, addressInput, amountInput, runTx, action, errText, group, addrView, MAX_UINT256,
} from "./common.js";
import { faucetPanel } from "./faucet.js";

const ERC721_ABI = [
  "function name() view returns (string)",
  "function symbol() view returns (string)",
  "function totalSupply() view returns (uint256)",
  "function balanceOf(address) view returns (uint256)",
  "function ownerOf(uint256) view returns (address)",
  "function tokenOfOwnerByIndex(address owner, uint256 index) view returns (uint256)",
  "function getApproved(uint256) view returns (address)",
  "function approve(address to, uint256 tokenId)",
  "function safeTransferFrom(address from, address to, uint256 tokenId)",
  "function transferFrom(address from, address to, uint256 tokenId)",
  "event Transfer(address indexed from, address indexed to, uint256 indexed tokenId)",
];

export async function mount(box, env) {
  const c = env.cfg.contract;
  if (env.cfg.standard === "erc721") return nft(box, env, c);
  return erc20(box, env, c);
}

async function erc20(box, env, c) {
  const token = new Contract(c.evm, ERC20_ABI, ethersOf(env));
  const head = h("div", null, h("p", { class: "faint" }, "Reading the token…"));
  const mine = h("div");
  const out = h("div", { class: "txlist" });
  let meta = { decimals: 18, symbol: "" };
  const refresh = async () => {
    try {
      const [name, symbol, decimals, supply] = await Promise.all([token.name(), token.symbol(), token.decimals(), token.totalSupply()]);
      meta = { name, symbol, decimals: Number(decimals) };
      head.replaceChildren(tiles([
        ["name", name], ["symbol", symbol], ["decimals", String(decimals)],
        ["totalSupply", `${fmt(supply, meta.decimals)} ${symbol}`],
        ["EVM address", addrView(env, c.evm, "token address")],
      ]));
    } catch (e) {
      head.replaceChildren(h("p", { class: "note err" }, `Could not read the token: ${errText(e)}`));
    }
    const me = account(env);
    if (!me) {
      mine.replaceChildren(h("p", { class: "faint sm" }, "Connect a wallet to see your balance."));
      return;
    }
    try {
      const bal = await token.balanceOf(me);
      mine.replaceChildren(tiles([["your balance", h("b", null, `${fmt(bal, meta.decimals)} ${meta.symbol}`)], ["your EVM address", addrView(env, me, "your EVM address")]]));
    } catch (e) {
      mine.replaceChildren(h("p", { class: "note err" }, errText(e)));
    }
  };
  const dec = async () => meta.decimals;

  // Transfer
  const to = addressInput(env, "to");
  const amt = amountInput("amount", dec, async () => (account(env) ? token.balanceOf(account(env)) : null));
  const send = action("Transfer", out, async () => {
    const [dest, v] = await Promise.all([to.get(), amt.get()]);
    const s = await signerOf(env);
    await runTx(env, out, `transfer ${fmt(v, meta.decimals)} ${meta.symbol} to ${dest}`, () => token.connect(s).transfer(dest, v), ERC20_ABI);
    refresh();
  });

  // Approve
  const sp = addressInput(env, "spender");
  const amt2 = amountInput("amount", dec);
  const unlimited = h("input", { type: "checkbox", id: "unl" });
  const appr = action("Approve", out, async () => {
    const spender = await sp.get();
    const v = unlimited.checked ? MAX_UINT256 : await amt2.get();
    const s = await signerOf(env);
    await runTx(env, out, `approve ${spender} for ${v === MAX_UINT256 ? "unlimited" : fmt(v, meta.decimals) + " " + meta.symbol}`, () => token.connect(s).approve(spender, v), ERC20_ABI);
  });

  // Allowance
  const ow = addressInput(env, "owner", "empty: your account");
  const sp2 = addressInput(env, "spender");
  const allowOut = h("div");
  const check = action("Check", allowOut, async () => {
    const owner = ow.el.value.trim() ? await ow.get() : account(env);
    if (!owner) throw new Error("owner: enter an address or connect a wallet");
    const v = await token.allowance(owner, await sp2.get());
    allowOut.replaceChildren(h("div", { class: "res" }, v === MAX_UINT256 ? "unlimited" : `${fmt(v, meta.decimals, meta.decimals)} ${meta.symbol}`, h("span", { class: "faint sm" }, ` (${group(v)} units)`)));
  }, "btn sm");

  box.replaceChildren(
    head,
    panel("Your balance", mine),
    ...[faucetPanel(env, out, refresh)].filter(Boolean),
    h("div", { class: "grid2 aforms" },
      panel("Transfer", h("div", { class: "fform" }, to.wrap, amt.wrap, h("div", { class: "factions" }, send))),
      panel("Approve", h("div", { class: "fform" }, sp.wrap, amt2.wrap, h("label", { class: "chk sm" }, unlimited, " unlimited (2^256 - 1)"), h("div", { class: "factions" }, appr))),
    ),
    panel("Allowance", h("div", { class: "fform arow" }, ow.wrap, sp2.wrap, h("div", { class: "factions" }, check)), allowOut),
    panel("Transactions", out),
  );
  env.onAccount(refresh);
  await refresh();
}

async function nft(box, env, c) {
  const nftc = new Contract(c.evm, ERC721_ABI, ethersOf(env));
  const head = h("div", null, h("p", { class: "faint" }, "Reading the collection…"));
  const mine = h("div");
  const out = h("div", { class: "txlist" });
  const refresh = async () => {
    try {
      const [name, symbol, supply] = await Promise.all([nftc.name(), nftc.symbol(), nftc.totalSupply().catch(() => null)]);
      head.replaceChildren(tiles([["name", name], ["symbol", symbol], supply !== null ? ["totalSupply", group(supply)] : null, ["EVM address", addrView(env, c.evm, "collection address")]]));
    } catch (e) {
      head.replaceChildren(h("p", { class: "note err" }, `Could not read the collection: ${errText(e)}`));
    }
    const me = account(env);
    if (!me) {
      mine.replaceChildren(h("p", { class: "faint sm" }, "Connect a wallet to see the tokens you own."));
      return;
    }
    try {
      const n = await nftc.balanceOf(me);
      const ids = await owned(env, nftc, me, n, c);
      mine.replaceChildren(
        tiles([["you own", h("b", null, `${group(n)} tokens`)]]),
        ids === null ? h("p", { class: "faint sm" }, "Token ids: not enumerable and no Transfer logs found in range.")
          : ids.length ? h("div", { class: "chips nftids" }, ids.slice(0, 200).map((id) => h("button", { type: "button", class: "chip", onclick: () => { tid.value = id.toString(); } }, `#${id}`)))
            : h("p", { class: "faint sm" }, "No tokens."),
      );
    } catch (e) {
      mine.replaceChildren(h("p", { class: "note err" }, errText(e)));
    }
  };
  const to = addressInput(env, "to");
  const tid = input({ label: "token id", placeholder: "1" });
  const send = action("Transfer", out, async () => {
    const dest = await to.get();
    const id = BigInt(tid.value.trim());
    const s = await signerOf(env);
    await runTx(env, out, `safeTransferFrom(you, ${dest}, ${id})`, () => nftc.connect(s)["safeTransferFrom(address,address,uint256)"](account(env), dest, id), ERC721_ABI);
    refresh();
  });
  box.replaceChildren(
    head,
    panel("Your tokens", mine),
    panel("Transfer", h("div", { class: "fform arow" }, to.wrap, tid.wrap, h("div", { class: "factions" }, send)), h("p", { class: "faint sm" }, "safeTransferFrom: a recipient that is a contract must accept ERC721 tokens (onERC721Received).")),
    panel("Transactions", out),
  );
  env.onAccount(refresh);
  await refresh();
}

/// Token ids the account owns: tokenOfOwnerByIndex when the collection is
/// enumerable, else Transfer logs to the account checked with ownerOf.
async function owned(env, nftc, me, n, c) {
  if (c.enumerable) {
    const k = Number(n > 200n ? 200n : n);
    return Promise.all(Array.from({ length: k }, (_, i) => nftc.tokenOfOwnerByIndex(me, i)));
  }
  const logs = await nftc.queryFilter(nftc.filters.Transfer(null, me), c.deploy_block || 0, "latest");
  const ids = [...new Set(logs.map((l) => l.args.tokenId))];
  const own = await Promise.all(ids.map((id) => nftc.ownerOf(id).then((o) => (o.toLowerCase() === me.toLowerCase() ? id : null), () => null)));
  return own.filter((x) => x !== null);
}
