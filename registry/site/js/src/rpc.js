// Starknet JSON-RPC from the browser: endpoints tried in order, batching,
// errors kept whole (revert data lives inside them).

export class RpcError extends Error {
  constructor(err) {
    super(err.message || "RPC error");
    this.code = err.code;
    this.data = err.data;
    this.raw = err;
  }
}

export class Rpc {
  constructor(urls) {
    this.urls = Array.isArray(urls) ? urls : [urls];
    this.good = 0;
    this.id = 1;
  }

  async post(body) {
    let last;
    for (let k = 0; k < this.urls.length; k++) {
      const i = (this.good + k) % this.urls.length;
      try {
        const r = await fetch(this.urls[i], {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify(body),
        });
        if (r.status === 429) throw new Error("rate limited by the RPC endpoint (429)");
        if (!r.ok) throw new Error(`RPC endpoint answered HTTP ${r.status}`);
        const j = await r.json();
        this.good = i;
        return j;
      } catch (e) {
        last = e;
      }
    }
    throw last || new Error("no RPC endpoint");
  }

  async call(method, params) {
    const j = await this.post({ jsonrpc: "2.0", id: this.id++, method, params });
    if (j.error) throw new RpcError(j.error);
    return j.result;
  }

  /// Several requests in one HTTP round trip. Returns results or RpcError per entry.
  async batch(reqs) {
    if (!reqs.length) return [];
    const base = this.id;
    this.id += reqs.length;
    const body = reqs.map(([method, params], i) => ({ jsonrpc: "2.0", id: base + i, method, params }));
    let j;
    try {
      j = await this.post(body);
    } catch (e) {
      j = null;
    }
    if (!Array.isArray(j)) {
      // Endpoint without batch support: one by one.
      return Promise.all(reqs.map(([m, p]) => this.call(m, p).catch((e) => (e instanceof RpcError ? e : new RpcError({ message: String(e.message || e) })))));
    }
    const by = new Map(j.map((x) => [x.id, x]));
    return reqs.map((_, i) => {
      const x = by.get(base + i);
      if (!x) return new RpcError({ message: "missing response" });
      return x.error ? new RpcError(x.error) : x.result;
    });
  }
}

/// The text of an RPC failure, including nested revert errors.
export function errorText(e) {
  if (!e) return "";
  const parts = [e.message || String(e)];
  if (e.data !== undefined) parts.push(typeof e.data === "string" ? e.data : JSON.stringify(e.data));
  return parts.join(" ");
}
