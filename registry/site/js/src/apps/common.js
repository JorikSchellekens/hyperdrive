// Shared pieces of the /apps/ pages: ethers over the EIP-1193 provider,
// address and amount inputs, a transaction runner with status, numbers.
// The design system components (tiles, emptyState, skeleton, toast, icon,
// tokenIcon, netPill) live in ds.js and are re-exported here: see the API
// comment at the top of ds.js.

import { BrowserProvider, Contract, Interface, getAddress, isError } from "ethers";
import { h, copyBtn, short, group } from "../ui.js";
import * as F from "../felt.js";

import { tiles, emptyState, skeleton, toast, icon, tokenIcon, netPill, connectButton, openWallet, dataTable, stackTable } from "./ds.js";

export { h, copyBtn, short, group };
export { tiles, emptyState, skeleton, toast, icon, tokenIcon, netPill, connectButton, openWallet, dataTable, stackTable };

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
  const el = h("input", { id, type: "text", class: opts.mono ? "mono" : null, placeholder: opts.placeholder || "", value: opts.value || null, autocomplete: "off", spellcheck: "false",
    inputmode: opts.inputmode || null, autocapitalize: opts.mono || opts.inputmode ? "off" : null });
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
  const f = input({ label, placeholder: "0.0", inputmode: "decimal" });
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
  if (e && (e.code === "ACTION_REJECTED" || e.code === 4001)) return "rejected in the wallet";
  if (e && e.data && typeof e.data === "string" && e.data.length >= 10) {
    // Error(string) and Panic(uint256) decode with any Interface.
    iface ||= [];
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
  const t = txRow(out, label);
  let tx;
  try {
    tx = await send();
  } catch (e) {
    return t.fail("Not sent", errText(e, iface));
  }
  t.sent(env, tx.hash);
  try {
    return t.ok(await tx.wait());
  } catch (e) {
    const reason = e && e.receipt ? await revertReason(env, tx.hash) : null;
    return t.fail("Reverted", reason || errText(e, iface));
  }
}

/// A row in the transaction list: the wallet wait, then the hash, then the
/// outcome. A toast follows the same states, so the outcome shows wherever
/// the user has scrolled; the list (hidden while empty) keeps the history.
function txRow(out, label, ...extra) {
  const row = h("div", { class: "tx" });
  const status = h("span", { class: "pill pending" }, "Waiting for the wallet");
  const head = h("div", { class: "txhead" }, status, h("span", null, label));
  row.append(head, ...extra);
  out.prepend(row);
  const cap = label ? label[0].toUpperCase() + label.slice(1) : "Transaction";
  const t = toast(`${cap}: confirm in your wallet`, { kind: "pending" });
  let link = null;
  return {
    row,
    fail(pill, text) {
      status.className = "pill bad";
      status.textContent = pill;
      row.append(h("div", { class: "note err" }, text));
      t.update(`${cap}: ${pill.toLowerCase()}. ${text}`, "bad", link);
      return null;
    },
    sent(env, hash) {
      status.textContent = "Sent";
      link = env.net.explorer ? `${env.net.explorer}/tx/${hash}` : null;
      head.append(link ? h("a", { class: "mono", href: link, target: "_blank", rel: "noopener" }, short(hash)) : h("span", { class: "mono" }, short(hash)), copyBtn(hash, "transaction hash"));
      t.update(`${cap}: sent, waiting for a block`, "pending", link);
    },
    ok(rc) {
      status.className = "pill ok";
      status.textContent = `Succeeded in block ${group(rc.blockNumber)}`;
      t.update(`${cap}: succeeded in block ${group(rc.blockNumber)}`, "ok", link);
      return rc;
    },
  };
}

/// One call of a batch: the EVM transaction ethers would send, with a label
/// for the list the user sees. `fn` may be a signature for overloaded names.
export async function callOf(contract, fn, args, label, value = 0n) {
  const tx = await contract.getFunction(fn).populateTransaction(...args, ...(value ? [{ value }] : []));
  return { to: tx.to, data: tx.data, value, label };
}

/// Run calls as ONE wallet transaction (EIP-5792 wallet_sendCalls: the
/// Starknet account executes them in order, atomically). The row lists the
/// calls while the wallet is open. A provider without wallet_sendCalls
/// (error 4200 or -32601 before anything is sent) gets one eth_sendTransaction
/// per call instead. Returns the receipt, or null when not sent or reverted.
export async function runBatch(env, out, label, calls, iface) {
  const n = calls.length;
  const t = txRow(out, label,
    h("div", { class: "faint sm" }, n === 1 ? "1 transaction, 1 call:" : `1 transaction, ${n} calls, executed in order (if one reverts, none applies):`),
    h("ol", { class: "calls sm" }, calls.map((c) => h("li", { class: "mono" }, c.label))));
  let hash;
  try {
    const r = await env.shim.request({ method: "wallet_sendCalls", params: [{
      version: "2.0.0", chainId: "0x" + BigInt(env.net.chain_id).toString(16), from: account(env), atomicRequired: true,
      calls: calls.map((c) => ({ to: c.to, data: c.data, ...(c.value ? { value: "0x" + BigInt(c.value).toString(16) } : {}) })),
    }] });
    hash = r.id;
  } catch (e) {
    if (e && (e.code === 4200 || e.code === -32601)) {
      t.row.remove();
      return runEach(env, out, calls, iface);
    }
    return t.fail("Not sent", errText(e, iface));
  }
  t.sent(env, hash);
  const rc = await ethersOf(env).waitForTransaction(hash);
  if (rc && rc.status === 1) return t.ok(rc);
  return t.fail("Reverted", (await revertReason(env, hash)) || "reverted");
}

/// Run Starknet calls of native contracts (no EVM layer: the STRK token's
/// `lock_and_delegate`, vSTRK's `delegate`) as ONE wallet transaction.
/// calls: [{ contract_address, entry_point, calldata: hex[], label }]. Checked
/// with starknet_estimateFee first (a failure is shown, nothing sent).
/// Returns the receipt, or null when not sent or reverted.
export async function runStarknet(env, out, label, calls) {
  const t = txRow(out, label,
    h("div", { class: "faint sm" }, calls.length === 1 ? "1 transaction, 1 Starknet call:" : `1 transaction, ${calls.length} Starknet calls, executed in order:`),
    h("ol", { class: "calls sm" }, calls.map((c) => h("li", { class: "mono" }, c.label || c.entry_point))));
  let hash;
  try {
    if (!env.shim.signer) throw new Error("connect a Starknet wallet first");
    const raw = calls.map(({ contract_address, entry_point, calldata }) => ({ contract_address, entry_point, calldata }));
    await env.shim.estimateCalls(raw);
    hash = "0x" + BigInt(await env.shim.signer.execute(raw)).toString(16).padStart(64, "0");
  } catch (e) {
    return t.fail("Not sent", errText(e));
  }
  t.sent(env, hash);
  const rc = await ethersOf(env).waitForTransaction(hash);
  if (rc && rc.status === 1) return t.ok(rc);
  return t.fail("Reverted", (await revertReason(env, hash)) || "reverted");
}

async function runEach(env, out, calls, iface) {
  const s = await signerOf(env);
  let rc = null;
  for (const c of calls) {
    rc = await runTx(env, out, c.label, () => s.sendTransaction({ to: c.to, data: c.data, value: c.value || 0n }), iface);
    if (!rc) return null;
  }
  return rc;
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

/// The approval `spender` needs to pull `amount` of `token` from the
/// account: [] when the allowance already covers it, else [approve call]
/// to put in front of the action's call (runBatch).
export async function approveCalls(env, token, spender, amount, spenderName) {
  const allowed = await token.contract.allowance(account(env), spender);
  if (allowed >= amount) return [];
  return [await callOf(token.contract, "approve", [spender, amount], `${token.symbol}.approve(${spenderName || short(spender)}, ${fmt(amount, token.decimals)} ${token.symbol})`)];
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
