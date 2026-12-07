// Shared pieces of the /apps/ pages: ethers over the EIP-1193 provider,
// address and amount inputs, a transaction runner with status, numbers.

import { BrowserProvider, Contract, Interface, getAddress, isError } from "ethers";
import { h, copyBtn, short, group } from "../ui.js";
import * as F from "../felt.js";

export { h, copyBtn, short, group };

export const MAX_UINT256 = (1n << 256n) - 1n;

export const ERC20_ABI = [
  "function name() view returns (string)",
  "function symbol() view returns (string)",
  "function decimals() view returns (uint8)",
  "function totalSupply() view returns (uint256)",
  "function balanceOf(address) view returns (uint256)",
  "function allowance(address owner, address spender) view returns (uint256)",
  "function transfer(address to, uint256 amount) returns (bool)",
  "function approve(address spender, uint256 amount) returns (bool)",
  "event Transfer(address indexed from, address indexed to, uint256 value)",
  "event Approval(address indexed owner, address indexed spender, uint256 value)",
];

/// ethers over the page's provider. The network is fixed: the chain id is the Starknet one.
export function ethersOf(env) {
  if (!env.provider) env.provider = new BrowserProvider(env.shim, BigInt(env.net.chain_id), { staticNetwork: true, pollingInterval: 4000 });
  return env.provider;
}

export async function signerOf(env) {
  if (!env.shim.signer) throw new Error("connect a Starknet wallet first");
  return ethersOf(env).getSigner();
}

export function account(env) {
  return env.shim.account();
}

/// An ERC20's metadata, cached per address: { address, symbol, name, decimals, contract }.
export async function tokenInfo(env, address) {
  env.tokens ||= new Map();
  const key = address.toLowerCase();
  if (!env.tokens.has(key)) {
    const c = new Contract(address, ERC20_ABI, ethersOf(env));
    env.tokens.set(key, (async () => {
      const [symbol, name, decimals] = await Promise.all([c.symbol().catch(() => null), c.name().catch(() => null), c.decimals().catch(() => 18n)]);
      return { address: getAddress(address), symbol: symbol || short(address), name, decimals: Number(decimals), contract: c };
    })());
    env.tokens.get(key).catch(() => env.tokens.delete(key));
  }
  return env.tokens.get(key);
}

// ---------------------------------------------------------------- numbers

/// v / 10^decimals as decimal text with digit groups, at most `max` fraction digits.
export function fmt(v, decimals, max = 6) {
  v = BigInt(v);
  const neg = v < 0n;
  if (neg) v = -v;
  const base = 10n ** BigInt(decimals);
  let int = v / base;
  let frac = (v % base).toString().padStart(decimals, "0");
  if (frac.length > max) {
    const cut = frac.slice(0, max);
    frac = cut;
  }
  frac = frac.replace(/0+$/, "");
  const text = group(int) + (frac ? "." + frac : "");
  return (neg ? "-" : "") + (text === "0" && v > 0n ? `<0.${"0".repeat(Math.max(0, max - 1))}1` : text);
}

/// Exact decimal text -> integer units; throws on bad input or too many decimals.
export function parseAmount(text, decimals) {
  const s = String(text).trim().replace(/[_,\s]/g, "");
  const m = s.match(/^(\d*)(?:\.(\d*))?$/);
  if (!m || (!m[1] && !m[2])) throw new Error("enter an amount like 1.5");
  const frac = m[2] || "";
  if (frac.length > decimals) throw new Error(`at most ${decimals} decimals`);
  return BigInt(m[1] || "0") * 10n ** BigInt(decimals) + BigInt(frac.padEnd(decimals, "0") || "0");
}

// ---------------------------------------------------------------- inputs

let uid = 0;

/// A labelled input. opts: { label, hint, placeholder, mono, value }.
export function input(opts) {
  const id = `ai${++uid}`;
  const el = h("input", { id, type: "text", class: opts.mono ? "mono" : null, placeholder: opts.placeholder || "", value: opts.value || null, autocomplete: "off", spellcheck: "false" });
  const note = h("div", { class: "note" });
  const wrap = h("div", { class: "fld" }, h("label", { for: id }, h("span", { class: "pn" }, opts.label), opts.hint ? h("span", { class: "ty" }, opts.hint) : null), el, note);
  return { wrap, el, note, get value() { return el.value; }, set value(v) { el.value = v; } };
}

export function select(label, options) {
  const id = `ai${++uid}`;
  const el = h("select", { id }, options.map(([v, t]) => h("option", { value: v }, t)));
  return { wrap: h("div", { class: "fld" }, h("label", { for: id }, h("span", { class: "pn" }, label)), el), el };
}

/// An address field: an EVM address (40 hex digits) or a Starknet address
/// (mapped to the address contracts see: its contract alias, else its low
/// 160 bits). get() resolves to a checksummed EVM address.
export function addressInput(env, label, hint = "EVM or Starknet address") {
  const f = input({ label, hint, placeholder: "0x...", mono: true });
  let timer;
  f.el.addEventListener("input", () => {
    clearTimeout(timer);
    timer = setTimeout(async () => {
      f.note.replaceChildren();
      f.el.removeAttribute("aria-invalid");
      const t = f.el.value.trim();
      if (!/^0x[0-9a-fA-F]{41,64}$/.test(t)) return;
      try {
        const a = await toEvm(env, t);
        f.note.replaceChildren(h("span", { class: "faint" }, "contracts see it as "), h("span", { class: "mono" }, a));
      } catch (e) { /* shown on submit */ }
    }, 300);
  });
  f.get = async () => {
    const t = f.el.value.trim();
    try {
      return await toEvm(env, t);
    } catch (e) {
      f.el.setAttribute("aria-invalid", "true");
      throw new Error(`${label}: ${e.message}`);
    }
  };
  return f;
}

export async function toEvm(env, text) {
  const t = text.trim();
  if (/^0x[0-9a-fA-F]{40}$/.test(t)) return getAddress(t.toLowerCase());
  if (/^0x[0-9a-fA-F]{1,64}$/.test(t) && BigInt(t) < F.P) {
    const a = await env.shim.aliasOf(BigInt(t));
    return getAddress("0x" + a.evm.toString(16).padStart(40, "0"));
  }
  throw new Error("enter a 0x address");
}

/// An amount field with an optional "Max" button. get() -> bigint units.
export function amountInput(label, decimalsOf, maxOf) {
  const f = input({ label, placeholder: "0.0" });
  if (maxOf) {
    const b = h("button", { type: "button", class: "lnk sm" }, "Max");
    b.addEventListener("click", async () => {
      const [m, d] = await Promise.all([maxOf(), decimalsOf()]);
      if (m !== null && m !== undefined) {
        f.el.value = fmtPlain(m, d);
        f.el.dispatchEvent(new Event("input"));
      }
    });
    f.wrap.querySelector("label").append(b);
  }
  f.get = async () => {
    try {
      return parseAmount(f.el.value, await decimalsOf());
    } catch (e) {
      f.el.setAttribute("aria-invalid", "true");
      throw new Error(`${label}: ${e.message}`);
    }
  };
  f.el.addEventListener("input", () => f.el.removeAttribute("aria-invalid"));
  return f;
}

/// Exact decimal text without digit groups (for inputs).
export function fmtPlain(v, decimals) {
  const base = 10n ** BigInt(decimals);
  const frac = (BigInt(v) % base).toString().padStart(decimals, "0").replace(/0+$/, "");
  return (BigInt(v) / base).toString() + (frac ? "." + frac : "");
}

// ---------------------------------------------------------------- layout

export function tiles(pairs) {
  return h("div", { class: "tiles" }, pairs.filter(Boolean).map(([k, v]) => h("div", { class: "tile" }, h("div", { class: "k" }, k), h("div", { class: "v" }, v))));
}

export function panel(title, ...kids) {
  return h("section", { class: "apanel" }, h("h2", null, title), ...kids);
}

export function addrView(env, evm, label) {
  const a = getAddress(evm);
  const known = (env.cfg.known || {})[a.toLowerCase()];
  return h("span", { class: "xaddr" }, known ? h("a", { href: known.app || `/contracts/${known.slug}/` }, known.name, " ") : null,
    h("span", { class: "mono", title: a }, short(a)), copyBtn(a, label || "address"));
}

// ---------------------------------------------------------------- transactions

/// The text of an ethers error, with the decoded revert when there is one.
export function errText(e, iface) {
  if (e && e.code === "ACTION_REJECTED") return "rejected in the wallet";
  if (iface && e && e.data && typeof e.data === "string" && e.data.length >= 10) {
    try {
      const p = (iface instanceof Interface ? iface : new Interface(iface)).parseError(e.data);
      if (p) return `reverted: ${p.name}(${p.args.map(String).join(", ")})`;
    } catch (x) { /* fall through */ }
  }
  if (isError(e, "CALL_EXCEPTION")) return e.reason ? `reverted: ${e.reason}` : e.revert ? `reverted: ${e.revert.signature}` : e.shortMessage || "reverted";
  const m = (e && (e.shortMessage || (e.info && e.info.error && e.info.error.message) || e.message)) || String(e);
  return m.length > 300 ? m.slice(0, 300) + "..." : m;
}

/// Run one transaction: `send()` returns an ethers TransactionResponse.
/// Shows the wallet wait, the Starknet tx hash, then the receipt status.
export async function runTx(env, out, label, send, iface) {
  const row = h("div", { class: "tx" });
  const status = h("span", { class: "pill pending" }, "Waiting for the wallet");
  row.append(h("div", { class: "txhead" }, status, h("span", null, label)));
  out.prepend(row);
  let tx;
  try {
    tx = await send();
  } catch (e) {
    status.className = "pill bad";
    status.textContent = "Not sent";
    row.append(h("div", { class: "note err" }, errText(e, iface)));
    return null;
  }
  status.textContent = "Sent";
  const link = env.net.explorer ? `${env.net.explorer}/tx/${tx.hash}` : null;
  row.querySelector(".txhead").append(link ? h("a", { class: "mono", href: link, target: "_blank", rel: "noopener" }, short(tx.hash)) : h("span", { class: "mono" }, short(tx.hash)), copyBtn(tx.hash, "transaction hash"));
  try {
    const rc = await tx.wait();
    status.className = "pill ok";
    status.textContent = `Succeeded in block ${group(rc.blockNumber)}`;
    return rc;
  } catch (e) {
    status.className = "pill bad";
    status.textContent = "Reverted";
    const reason = e && e.receipt ? await revertReason(env, tx.hash) : null;
    row.append(h("div", { class: "note err" }, reason || errText(e, iface)));
    return null;
  }
}

async function revertReason(env, hash) {
  try {
    const rc = await env.rpc.call("starknet_getTransactionReceipt", [hash]);
    const data = rc.revert_reason ? F.revertData(rc.revert_reason) : null;
    if (data) return `reverted with 0x${[...data].map((b) => b.toString(16).padStart(2, "0")).join("")}`;
    return rc.revert_reason ? String(rc.revert_reason).slice(0, 300) : null;
  } catch (e) {
    return null;
  }
}

/// Make sure `spender` may pull `amount` of `token` from the account:
/// approve first when the allowance is short. Returns false when the approval failed.
export async function ensureAllowance(env, out, token, spender, amount, spenderName) {
  const owner = account(env);
  const allowed = await token.contract.allowance(owner, spender);
  if (allowed >= amount) return true;
  const signer = await signerOf(env);
  const rc = await runTx(env, out, `approve ${spenderName || short(spender)} for ${fmt(amount, token.decimals)} ${token.symbol}`,
    () => token.contract.connect(signer).approve(spender, amount));
  return !!rc;
}

/// A button that runs `fn` with the button disabled and errors shown in `out`.
export function action(text, out, fn, cls = "btn primary sm") {
  const b = h("button", { type: "button", class: cls }, text);
  b.addEventListener("click", async () => {
    b.disabled = true;
    try {
      await fn();
    } catch (e) {
      out.prepend(h("div", { class: "res bad" }, h("span", { class: "rv" }, "Not sent"), h("span", null, errText(e))));
    } finally {
      b.disabled = false;
    }
  });
  return b;
}

/// Seconds as "3 d 4 h" style text.
export function duration(sec) {
  sec = Number(sec);
  if (sec <= 0) return "0 s";
  const d = Math.floor(sec / 86400), hh = Math.floor((sec % 86400) / 3600), m = Math.floor((sec % 3600) / 60), s = sec % 60;
  return [d && `${d} d`, hh && `${hh} h`, m && `${m} min`, !d && !hh && s && `${s} s`].filter(Boolean).join(" ");
}
