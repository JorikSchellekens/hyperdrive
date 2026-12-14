"""JSON-RPC proxy for a devnet fork of a rate-limited public node.

    python3 fork-proxy.py <port> <upstream url>

Retries with backoff when the upstream throttles or fails, and answers a
repeated request from memory (a fork reads one pinned block, so its
requests always have the same answer). Only result replies are cached.
"""
import json, sys, threading, time, urllib.error, urllib.request
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

PORT, URL = int(sys.argv[1]), sys.argv[2]
CACHE, GATE = {}, threading.Semaphore(4)
THROTTLED = ("too many", "rate limit", "timeout", "temporar", "compute units")


def forward(body):
    for n in range(12):
        try:
            req = urllib.request.Request(URL, body, {"content-type": "application/json", "user-agent": "hyperdrive"})
            with GATE, urllib.request.urlopen(req, timeout=60) as r:
                out = json.load(r)
            if not any(w in json.dumps(out.get("error", "")).lower() for w in THROTTLED):
                return out
            why = out["error"]
        except (urllib.error.URLError, OSError, ValueError) as e:
            why = e
        print(f"retry {n + 1}: {why}", file=sys.stderr, flush=True)
        time.sleep(min(2**n, 30))
    return {"jsonrpc": "2.0", "error": {"code": -32603, "message": f"fork-proxy: upstream failed: {why}"}}


class Handler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def do_POST(self):
        body = self.rfile.read(int(self.headers["content-length"]))
        req = json.loads(body)
        key = json.dumps([req.get("method"), req.get("params")], sort_keys=True)
        out = CACHE.get(key)
        if out is None:
            out = forward(body)
            # "latest" moves: only requests about a fixed block are kept.
            if "result" in out and "latest" not in key and req.get("method") != "starknet_blockNumber":
                CACHE[key] = out
        data = json.dumps({**out, "id": req.get("id")}).encode()
        self.send_response(200)
        self.send_header("content-type", "application/json")
        self.send_header("content-length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def log_message(self, *a):
        pass


ThreadingHTTPServer(("127.0.0.1", PORT), Handler).serve_forever()
