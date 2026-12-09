// ENS helpers without DOM or network: name parsing (ENSIP-15 normalization
// through ethers), node and label hashes, DNS wire names, NameWrapper fuses,
// registration phases and the pending-registration store. Tested in
// test/ens.test.js.

import { ensNormalize, namehash, keccak256, toUtf8Bytes, toUtf8String, getBytes, hexlify } from "ethers";

/// 1 year as the ENS app counts it: 365 days.
export const YEAR = 31536000n;
/// The margin sent on top of the rent price (basis points). The controller
/// refunds what is above the price in the same transaction
/// (ETHRegistrarController.register / renew: payable(msg.sender).transfer).
export const MARGIN_BPS = 300n;

/// The text records the profile shows and edits, in the ENS app's order.
export const TEXT_KEYS = [
  ["avatar", "Avatar URL"], ["description", "Description"], ["url", "Website"], ["email", "Email"],
  ["com.twitter", "X (Twitter)"], ["com.github", "GitHub"], ["com.discord", "Discord"], ["org.telegram", "Telegram"],
];

/// A search box's text -> { name, label, eth2ld } (normalized), or { error }.
/// A bare label gets ".eth". `label` is set for second-level .eth names, the
/// ones ETHRegistrarController registers.
export function parseName(text) {
  let t = String(text || "").trim();
  if (!t) return { error: "enter a name" };
  if (!t.includes(".")) t += ".eth";
  let name;
  try {
    name = ensNormalize(t);
  } catch (e) {
    return { error: `not a valid name: ${(e && (e.shortMessage || e.message)) || e}`.replace(/ \(argument=.*$/, "") };
  }
  const labels = name.split(".");
  if (labels.some((l) => !l)) return { error: "a name has no empty labels" };
  const eth2ld = labels.length === 2 && labels[1] === "eth";
  return { name, label: eth2ld ? labels[0] : null, eth2ld, labels };
}

/// Characters as ENS counts them (StringUtils.strlen: UTF-8 code points).
export function strlen(s) {
  return [...s].length;
}

export function labelhash(label) {
  return keccak256(toUtf8Bytes(label));
}

export { namehash };

/// The reverse node of an address: namehash("<hex without 0x>.addr.reverse").
export function reverseNode(addr) {
  return namehash(addr.toLowerCase().replace(/^0x/, "") + ".addr.reverse");
}

/// A DNS wire-format name (NameWrapper.names) -> "foo.eth"; null when malformed.
export function dnsDecode(hex) {
  const b = getBytes(hex);
  const labels = [];
  let i = 0;
  while (i < b.length) {
    const n = b[i];
    if (n === 0) return i === b.length - 1 ? labels.join(".") : null;
    if (i + 1 + n > b.length) return null;
    labels.push(toUtf8String(b.slice(i + 1, i + 1 + n)));
    i += 1 + n;
  }
  return null;
}

export function dnsEncode(name) {
  const parts = name.split(".").map((l) => toUtf8Bytes(l));
  const out = new Uint8Array(parts.reduce((a, p) => a + p.length + 1, 1));
  let i = 0;
  for (const p of parts) {
    out[i++] = p.length;
    out.set(p, i);
    i += p.length;
  }
  return hexlify(out);
}

/// NameWrapper fuses (wrapper/INameWrapper.sol).
export const FUSES = [
  [1, "CANNOT_UNWRAP", "The name cannot be unwrapped"],
  [2, "CANNOT_BURN_FUSES", "No more fuses can be burned"],
  [4, "CANNOT_TRANSFER", "The name cannot be transferred"],
  [8, "CANNOT_SET_RESOLVER", "The resolver cannot be changed"],
  [16, "CANNOT_SET_TTL", "The TTL cannot be changed"],
  [32, "CANNOT_CREATE_SUBDOMAIN", "No new subnames can be created"],
  [64, "CANNOT_APPROVE", "No approved operator can be set"],
  [1 << 16, "PARENT_CANNOT_CONTROL", "The parent cannot take the name back"],
  [1 << 17, "IS_DOT_ETH", "A .eth second-level name"],
  [1 << 18, "CAN_EXTEND_EXPIRY", "The owner can extend the expiry"],
];

export function fuseList(fuses) {
  const f = Number(fuses);
  return FUSES.map(([bit, name, text]) => ({ bit, name, text, burned: (f & bit) !== 0 }));
}

/// A .eth name's state from the base registrar's expiry (0: never registered)
/// and its grace period, at chain time `now` (all Unix seconds, bigint).
export function nameStatus(expires, grace, now) {
  expires = BigInt(expires);
  if (expires === 0n) return "available";
  if (now < expires) return "registered";
  if (now < expires + BigInt(grace)) return "grace";
  return "available";
}

/// value + margin, rounded up.
export function withMargin(v, bps = MARGIN_BPS) {
  return (BigInt(v) * (10000n + bps) + 9999n) / 10000n;
}

/// Wei of the value token -> USD with 18 decimals, at an 8-decimal
/// STRK/USD answer (the price oracle's own rule: StablePriceOracle.attoUSDToWei).
export function usdOf(wei, answer) {
  return (BigInt(wei) * BigInt(answer)) / 10n ** 8n;
}

/// v (18 decimals) rounded half up to `keep` decimals, still with 18 decimals.
export function round18(v, keep) {
  const step = 10n ** BigInt(18 - keep);
  return ((BigInt(v) + step / 2n) / step) * step;
}

/// USD with 18 decimals -> "$1,234.50" (cents, rounded half up).
export function usdText(v) {
  const cents = (BigInt(v) + 5n * 10n ** 15n) / 10n ** 16n;
  const whole = (cents / 100n).toString().replace(/\B(?=(\d{3})+(?!\d))/g, ",");
  return `$${whole}.${(cents % 100n).toString().padStart(2, "0")}`;
}

/// Where a registration stands: "commit" (nothing on chain yet), "wait"
/// (committed, younger than minCommitmentAge), "ready", or "expired" (older
/// than maxCommitmentAge). committedAt is commitments(c), 0 when absent.
export function phase(committedAt, now, minAge, maxAge) {
  committedAt = BigInt(committedAt);
  if (committedAt === 0n) return "commit";
  if (now < committedAt + BigInt(minAge)) return "wait";
  if (now > committedAt + BigInt(maxAge)) return "expired";
  return "ready";
}

/// Unix seconds -> "8 Dec 2027, 14:03 UTC".
export function dateText(sec) {
  const d = new Date(Number(sec) * 1000);
  const m = ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"][d.getUTCMonth()];
  return `${d.getUTCDate()} ${m} ${d.getUTCFullYear()}, ${String(d.getUTCHours()).padStart(2, "0")}:${String(d.getUTCMinutes()).padStart(2, "0")} UTC`;
}

/// A fresh 32-byte commitment secret.
export function randomSecret() {
  const b = new Uint8Array(32);
  crypto.getRandomValues(b);
  return hexlify(b);
}

// ---------------------------------------------------------------- pending registrations

/// Registrations between commit and register, kept in localStorage so a
/// reload does not lose the secret: { [label]: { owner, duration, secret,
/// resolver, data, reverseRecord, fuses, commitment, at } }. bigint fields
/// are decimal strings.
export class PendingStore {
  constructor(storage, key) {
    this.storage = storage;
    this.key = key;
  }

  all() {
    try {
      const v = JSON.parse(this.storage.getItem(this.key) || "{}");
      return v && typeof v === "object" ? v : {};
    } catch (e) {
      return {};
    }
  }

  get(label) {
    const p = this.all()[label];
    return p ? { ...p, duration: BigInt(p.duration) } : null;
  }

  put(label, p) {
    const all = this.all();
    all[label] = { ...p, duration: String(p.duration) };
    this.storage.setItem(this.key, JSON.stringify(all));
  }

  drop(label) {
    const all = this.all();
    delete all[label];
    if (Object.keys(all).length) this.storage.setItem(this.key, JSON.stringify(all));
    else this.storage.removeItem(this.key);
  }
}
