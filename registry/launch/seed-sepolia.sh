#!/bin/sh
# Seed activity on the registry's Starknet Sepolia deployments, so the apps
# (ENS, Seaport, Uniswap, Morpho, Morpho Vault V2, governance, EAS) show live
# state. Runs after registry/launch/sepolia.sh.
#
# PREREQUISITES
#   - `cargo build -p hyperdrive` (target/debug/hyperdrive), python3 3.11+,
#     Foundry's `cast` (ABI encoding, keccak): https://getfoundry.sh
#   - --account: the deployer (sncast account `test`): owner of tUSD and of
#     the MetaMorpho vault, the account that ran the launch. Measured on a
#     Sepolia fork (2026-12-10, defaults): its STRK fell by 41,264.7:
#     40,000 Morpho collateral, 493.2 ENS rent (4 x 123.3 STRK; the price is
#     in USD, so the STRK amount moves), 493.4 into the Uniswap position and
#     swaps, 200 to the timelock, 77 locked as vSTRK, about 1.1 in fees.
#     The collateral, the position and the vSTRK stay the account's.
#     Hold 41,500 STRK (or lower MORPHO_COLLATERAL_STRK and the borrow).
#   - --voter NAME (repeatable): sncast accounts you created and funded;
#     each locks VOTER_STRK (10) STRK into vSTRK and votes on both
#     proposals. Measured: 10 STRK locked plus 0.046 in fees; hold 11 STRK.
#   - --buyer NAME: an sncast account that buys the tUSD listing (the
#     deployer mints it the tUSD). Measured: 0.0195 STRK in fees; hold 1 STRK.
#   - vault2 and eas cost fees only. Measured on a Sepolia fork (2026-12-11):
#     vault2 0.43 STRK in 7 transactions (the 10,000 tUSD is minted); eas
#     1.57 STRK in 22 transactions, 1.27 of it the 4 multiAttest of the 64
#     build attestations; a --voter that attests pays about 0.025 STRK.
#   The script never creates accounts or reads keys: it passes the names to
#   `hyperdrive --account`.
#
# SECTIONS (--only ens,seaport,uniswap,vault,morpho,gov,vault2,eas; all by default)
#   ens      four .eth names, 365 days each: commit, minCommitmentAge,
#            register with the PublicResolver (addr, url, description), the
#            primary name of the first
#   seaport  a native STRK listing (BaseRegistrar ERC721, 60 days), a tUSD
#            offer (NameWrapper ERC1155, 30 days), and a tUSD listing that
#            --buyer fills (fulfillBasicOrder): each order recorded with
#            Seaport.validate, as the Seaport app does
#   uniswap  a narrow-range position around the current price of the tUSD /
#            native STRK pool, then SWAPS: small swaps in both directions
#            through the UniversalRouter (V4_SWAP, Permit2 approvals); prints
#            each swap's price impact
#   vault    MetaMorpho: acceptCap on the tUSD / STRK market, setSupplyQueue,
#            deposit 10,000 tUSD
#   morpho   the market: the deployer's direct supply down to
#            MORPHO_SUPPLY_KEEP_TUSD, STRK collateral, a tUSD borrow; prints
#            utilization and APYs
#   gov      a treasury top-up (STRK and tUSD to the timelock); voters and
#            the deployer lock STRK into vSTRK and delegate to themselves;
#            proposal 1 (Morpho enableLltv 91.5% and a 7-day STRK stream from
#            the treasury) through propose, votes For / Against / Abstain with
#            reasons, queue, execute; then proposal 2 (enableLltv 86%) is
#            proposed and voted at the end of the run and left Active. Run
#            it before registry/governance/handover-sepolia.sh, which sets
#            the governor to 1 day + 5 days + 2 days: after that each
#            proposal here waits 8 days
#   vault2   Morpho Vault V2 over tUSD, owned and curated by the deployer:
#            createVaultV2 with a fixed salt, name and symbol, curator and
#            allocator, a MorphoMarketV1AdapterV2, caps on the adapter, STRK
#            collateral and the tUSD / STRK market (timelocks are 0: submit and
#            the call in one vault multicall), a 10,000 tUSD deposit, 6,000
#            allocated to the market, which is also the liquidity market
#   eas      EAS: the naming schema (bytes32 schemaId,string name) and three
#            schemas, each named under it; a build attestation of every
#            contract in the deployment record (its class hash and the
#            hyperdrive commit that built it, recipient the contract); 8
#            attestations by the deployer and the --voter accounts to the
#            deployer, voters and --buyer: one revoked, one expiring after a
#            day, one referencing another; a timestamp of keccak256("hyperdrive")
#
# DRY RUN BY DEFAULT: every read runs and every transaction is simulated
# with its fee estimated, per section (a transaction that needs an earlier
# one cannot be simulated before it and says so); nothing is sent and
# nothing waits. --send sends. Each step is skipped when the chain shows it
# done, so the script can be run again after a failure. The waits are
# wall-clock: about 1 min for ENS and 9 min for governance.
#
#   registry/launch/seed-sepolia.sh                                        # dry run
#   registry/launch/seed-sepolia.sh --account test --voter v1 --voter v2 --buyer b1 --send
#   registry/launch/seed-sepolia.sh --account test --only uniswap,morpho --send
#
# On a devnet fork of Sepolia (--state reads the deployments' addresses
# from registry/state/sepolia.json; devnet:N are devnet's predeployed accounts):
#
#   ~/.hyperdrive/bin/starknet-devnet --seed 0 --port 5090 --fork-network https://starknet-sepolia.drpc.org
#   registry/launch/seed-sepolia.sh --network http://127.0.0.1:5090/rpc --state registry/state/sepolia.json \
#     --account test --voter devnet:1 --voter devnet:2 --voter devnet:3 --buyer devnet:4 --send
set -e
ACCOUNT=test
NET=sepolia
SEND=""
STATE=""
VOTERS=""
BUYER=""
ONLY=ens,seaport,uniswap,vault,morpho,gov,vault2,eas
while [ $# -gt 0 ]; do
  case "$1" in
    --send) SEND=1 ;;
    --dry-run) SEND="" ;;
    --account) ACCOUNT=$2; shift ;;
    --voter) VOTERS="$VOTERS $2"; shift ;;
    --buyer) BUYER=$2; shift ;;
    --only) ONLY=$2; shift ;;
    --network) NET=$2; shift ;;
    --state) STATE=$2; shift ;;
    -h|--help) sed -n '2,/^set -e/p' "$0" | sed '$d'; exit 0 ;;
    *) echo "unknown option $1"; exit 2 ;;
  esac
  shift
done
on() { case ",$ONLY," in *",$1,"*) return 0 ;; *) return 1 ;; esac; }
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
REG="$ROOT/registry"
HD=${HD:-"$ROOT/target/debug/hyperdrive"}
ABI="$REG/launch/SeedAbi.sol"
[ -x "$HD" ] || { echo "missing $HD: cargo build -p hyperdrive"; exit 3; }
command -v cast >/dev/null || { echo "needs Foundry's cast (ABI encoding, keccak): https://getfoundry.sh"; exit 3; }

# ---------------------------------------------------------------- parameters
NAMES="hyperdrive starknet-port solidity-cairo hyperdrive-registry"
PRIMARY=hyperdrive                                # reverse record (primary name)
LIST_NAME=starknet-port                           # listed for native STRK (ERC721)
OFFER_NAME=solidity-cairo                         # tUSD offer on its NameWrapper ERC1155
SALE_NAME=hyperdrive-registry                     # listed for tUSD (ERC721), filled by --buyer
SITE=https://hyperdrive.mempoolsurfer.com
REPO=https://github.com/JorikSchellekens/hyperdrive
desc_of() {
  case "$1" in
    hyperdrive) echo "hyperdrive compiles unmodified Solidity to Starknet. Source: $REPO" ;;
    starknet-port) echo "ENS on Starknet Sepolia: the ENS contracts compiled by hyperdrive, unmodified. $SITE" ;;
    solidity-cairo) echo "Solidity in, Cairo out: solc Yul lowered to Cairo by hyperdrive. $REPO" ;;
    hyperdrive-registry) echo "The hyperdrive registry: Ethereum protocols deployed on Starknet Sepolia, each checked against revm. $SITE" ;;
  esac
}
YEAR=31536000
LIST_STRK=${LIST_STRK:-100}                       # native STRK listing price
OFFER_TUSD=${OFFER_TUSD:-25}                      # offer
SALE_TUSD=${SALE_TUSD:-50}                        # tUSD listing that the buyer fills
POS_STRK=${POS_STRK:-500}                         # STRK in the narrow position (plus the tUSD it is worth)
POS_HALF_WIDTH=600                                # ticks either side of the current tick (10 spacings, about 6%)
# Swaps: <token in>:<amount>, in order. Both directions, net about zero.
SWAPS=${SWAPS:-"strk:10 tusd:0.5 strk:25 tusd:1 strk:5 tusd:2 strk:40 tusd:0.25"}
VAULT_DEPOSIT_TUSD=${VAULT_DEPOSIT_TUSD:-10000}
MORPHO_SUPPLY_KEEP_TUSD=${MORPHO_SUPPLY_KEEP_TUSD:-0}
MORPHO_COLLATERAL_STRK=${MORPHO_COLLATERAL_STRK:-40000}
MORPHO_BORROW_TUSD=${MORPHO_BORROW_TUSD:-1000}
VOTER_STRK=${VOTER_STRK:-10}
TREASURY_STRK=${TREASURY_STRK:-200}               # the timelock's STRK after the top-up
TREASURY_TUSD=${TREASURY_TUSD:-1000}
STREAM_RATE=100000000000000                       # 0.0001 STRK per second
STREAM_SECONDS=604800                             # 7 days: 60.48 STRK
LLTV_P1=915000000000000000                        # 91.5%
LLTV_P2=860000000000000000                        # 86%
LLTV_MARKET=770000000000000000
STRK=0x04718f5a0fc34cc1af16a1cdee98ffb20c31f5cd61d6ab07201858f4287c938d
STRK_EVM=0xEe98Ffb20C31f5cD61d6AB07201858F4287C938d
VSTRK=0x035c332b8de00874e702b4831c84b22281fb3246f714475496d74e644f35d492
ZERO=0x0000000000000000000000000000000000000000
MSG_SENDER=0x0000000000000000000000000000000000000001   # Uniswap v4 periphery: the caller
Z32=0x0000000000000000000000000000000000000000000000000000000000000000
MAX256=115792089237316195423570985008687907853269984665640564039457584007913129639935
MAX160=1461501637330902918203684832716283019655932542975
MARGIN=20                                         # seconds past a chain deadline before acting
# vault2
V2_NAME="hyperdrive tUSD Vault V2"
V2_SYMBOL=hdtUSDv2
V2_SALT=$(cast keccak "hyperdrive seed vault v2")  # fixed: the vault's address is the same on every run
V2_DEPOSIT_TUSD=${V2_DEPOSIT_TUSD:-10000}
V2_ALLOCATE_TUSD=${V2_ALLOCATE_TUSD:-6000}
V2_CAP_TUSD=${V2_CAP_TUSD:-1000000}               # absolute cap on each of the three ids
WAD=1000000000000000000                           # relative cap 1e18: no limit as a share of the vault
V2_MAX_RATE=63419583967                           # MAX_MAX_RATE, 200e16 / 365 days: interest reaches the share price
# eas
S_NAME="bytes32 schemaId,string name"             # EAS's naming schema (its UID on Ethereum below)
S_NAME_UID=0x44d562ac1d7cd77e232978687fea027ace48f719cf1d58c7888e509663bb87fc
S_SCORE="uint256 score,string comment"
S_HUMAN="bool isHuman"
S_BUILD="string projectName,string repo,bytes32 commitHash,bytes32 classHash"
BUILD_BATCH=${BUILD_BATCH:-16}                    # build attestations per multiAttest
EXPIRE_SECONDS=86400                              # the expiring attestation: valid for a day

# ---------------------------------------------------------------- plumbing
say() { printf '\n== %s\n' "$*"; }
STATE=${STATE:-"$REG/state/$(printf '%s' "$NET" | sed 's/[^A-Za-z0-9_-]/_/g').json"}
[ -f "$STATE" ] || { echo "no deployment record $STATE (pass --state)"; exit 3; }
st() {
  python3 -c "import json,sys
try: d=json.load(open(sys.argv[1]))['contracts'].get(sys.argv[2])
except Exception: d=None
print((d or {}).get(sys.argv[3]) or '')" "$STATE" "$1" "$2"
}
case "$NET" in
  http://127.0.0.1*|http://localhost*) LOCAL=1 ;;
  *) LOCAL="" ;;
esac
# A URL network (a fork) has no registry entry in ~/.hyperdrive/networks.toml:
# use the recorded one, in a networks file of this run.
case "$NET" in
  http*)
    if [ -z "$HD_NETWORKS_FILE" ]; then
      HD_NETWORKS_FILE=$(mktemp -t hd-seed-networks)
      python3 -c "import json,sys;print('[networks.\"%s\"]\nregistry = \"%s\"' % (sys.argv[2], json.load(open(sys.argv[1]))['hd_registry']))" "$STATE" "$NET" > "$HD_NETWORKS_FILE"
      export HD_NETWORKS_FILE
    fi ;;
esac
RPC=$(python3 - "$NET" <<'EOF'
import os, sys, tomllib
net = sys.argv[1]
if net.startswith("http"): print(net); sys.exit()
p = os.environ.get("HD_NETWORKS_FILE") or os.path.expanduser("~/.hyperdrive/networks.toml")
try: print(tomllib.load(open(p, "rb"))["networks"][net]["rpc"])
except Exception: sys.exit(f"no rpc for network {net} in {p}")
EOF
)
# An account name's Starknet address (sncast accounts file, or a devnet predeployed account).
acct_sn() {
  python3 - "$1" "$RPC" <<'EOF'
import json, os, sys, urllib.request
name, rpc = sys.argv[1], sys.argv[2]
if name == "devnet" or name.startswith("devnet:"):
    i = int(name.split(":")[1]) if ":" in name else 0
    req = {"jsonrpc": "2.0", "id": 1, "method": "devnet_getPredeployedAccounts", "params": {}}
    r = json.load(urllib.request.urlopen(urllib.request.Request(rpc, json.dumps(req).encode(), {"content-type": "application/json", "user-agent": "hyperdrive"})))
    print(r["result"][i]["address"]); sys.exit()
d = json.load(open(os.path.expanduser("~/.starknet_accounts/starknet_open_zeppelin_accounts.json")))
hits = [n[name] for n in d.values() if name in n]
sepolia = d.get("alpha-sepolia", {}).get(name)
a = sepolia or (hits[0] if len(hits) == 1 else None)
if not a: sys.exit(f"no account {name} in the sncast accounts file")
print(a["address"])
EOF
}
evm_of() { python3 -c "import sys;print('0x%040x' % (int(sys.argv[1],16) & ((1<<160)-1)))" "$1"; }
ME_SN=$(acct_sn "$ACCOUNT")
ME=$(evm_of "$ME_SN")

# snc CONTRACT ENTRY ARGS...: a native Starknet view (starknet_call), felts in decimal.
snc() {
  python3 - "$RPC" "$@" <<'EOF'
import json, subprocess, sys, time, urllib.request
rpc, to, entry, args = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4:]
sel = int(subprocess.check_output(["cast", "keccak", entry]).decode().strip(), 16) & ((1 << 250) - 1)
req = {"jsonrpc": "2.0", "id": 1, "method": "starknet_call", "params": {"request": {"contract_address": to, "entry_point_selector": hex(sel),
       "calldata": [hex(int(a, 0)) for a in args]}, "block_id": "latest"}}
for attempt in range(6):  # an RPC failure (a timeout, a fork's upstream error) is read again
    try:
        r = json.load(urllib.request.urlopen(urllib.request.Request(rpc, json.dumps(req).encode(), {"content-type": "application/json", "user-agent": "hyperdrive"}), timeout=120))
    except OSError as e:
        r = {"error": str(e)}
    if "error" not in r or not any(w in json.dumps(r["error"]) for w in ("forking origin", "imed out", "imeout", "onnection")):
        break
    time.sleep(5)
if "error" in r: sys.exit(f"starknet_call {entry}: {r['error']}")
print(" ".join(str(int(x, 16)) for x in r["result"]))
EOF
}
# EVM logs a contract emitted (Starknet events keyed by the topics' 128-bit
# halves): count CONTRACT_SN FROM_BLOCK TOPIC0 [TOPIC1].
count_logs() {
  python3 - "$RPC" "$@" <<'EOF'
import json, sys, time, urllib.request
rpc, addr, frm, topics = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4:]
keys = []
for t in topics:
    v = int(t, 16)
    keys += [[hex(v >> 128)], [hex(v & ((1 << 128) - 1))]]
n, token = 0, None
while True:
    f = {"from_block": {"block_number": frm}, "to_block": "latest", "address": addr, "keys": keys, "chunk_size": 1000}
    if token: f["continuation_token"] = token
    req = {"jsonrpc": "2.0", "id": 1, "method": "starknet_getEvents", "params": {"filter": f}}
    for attempt in range(6):
        try:
            r = json.load(urllib.request.urlopen(urllib.request.Request(rpc, json.dumps(req).encode(), {"content-type": "application/json", "user-agent": "hyperdrive"}), timeout=120))
            if "error" not in r: break
        except OSError as e:
            r = {"error": str(e)}
        time.sleep(5)
    if "error" in r: sys.exit(f"starknet_getEvents: {r['error']}")
    n += len(r["result"]["events"])
    token = r["result"].get("continuation_token")
    if not token: break
print(n)
EOF
}
# EVM logs a contract emitted, one line each: the topics after topic0 (as
# 0x and 64 hex digits) then the data. evm_logs CONTRACT_SN FROM_BLOCK TOPIC0
# [TOPIC1|- ...]; "-" matches any value. The data is the event's data felts
# [byte length, 16-byte chunks...], as the site's eip1193.js reads them.
evm_logs() {
  python3 - "$RPC" "$@" <<'EOF'
import json, sys, time, urllib.request
rpc, addr, frm, topics = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4:]
keys = []
for t in topics:
    if t == "-": keys += [[], []]; continue
    v = int(t, 16)
    keys += [[hex(v >> 128)], [hex(v & ((1 << 128) - 1))]]
while keys and keys[-1] == []: keys.pop()
token = None
while True:
    f = {"from_block": {"block_number": frm}, "to_block": "latest", "address": addr, "keys": keys, "chunk_size": 1000}
    if token: f["continuation_token"] = token
    req = {"jsonrpc": "2.0", "id": 1, "method": "starknet_getEvents", "params": {"filter": f}}
    for attempt in range(6):
        try:
            r = json.load(urllib.request.urlopen(urllib.request.Request(rpc, json.dumps(req).encode(), {"content-type": "application/json", "user-agent": "hyperdrive"}), timeout=120))
            if "error" not in r: break
        except OSError as e:
            r = {"error": str(e)}
        time.sleep(5)
    if "error" in r: sys.exit(f"starknet_getEvents: {r['error']}")
    for ev in r["result"]["events"]:
        k = [int(x, 16) for x in ev["keys"]]
        if len(k) < 2 * len(topics) or len(k) % 2: continue
        tp = [(k[i] << 128) | k[i + 1] for i in range(0, len(k), 2)]
        if any(t != "-" and int(t, 16) != v for t, v in zip(topics, tp)): continue
        d = [int(x, 16) for x in ev["data"]]
        n = d[0] if d else 0
        raw = b"".join(c.to_bytes(16, "big") for c in d[1:])[:n]
        print(" ".join("0x%064x" % v for v in tp[1:]), "0x" + raw.hex())
    token = r["result"].get("continuation_token")
    if not token: break
EOF
}
pad32() { python3 -c "import sys;print('0x%064x' % int(sys.argv[1], 16))" "$1"; }
# The Starknet address of a contract's EVM address (the hyperdrive registry's resolve_with).
HD_REG=$(python3 -c "import json,sys;print(json.load(open(sys.argv[1])).get('hd_registry',''))" "$STATE")
sn_of() {
  r=$(snc "$HD_REG" resolve_with $(python3 -c "import sys;v=int(sys.argv[1],16);print(v & ((1<<128)-1), v >> 128)" "$1") 3)
  python3 -c "import sys;print('0x%064x' % int(sys.argv[1]))" "${r%% *}"
}
# A u256 (low, high) result as one number.
u256() { set -- $1; python3 -c "import sys;print(int(sys.argv[1]) + (int(sys.argv[2]) << 128))" "$1" "$2"; }
strk_of() { u256 "$(snc $STRK balance_of "$1")"; }
# Wei -> "12.3456".
tok() { python3 -c "import sys;print(f'{int(sys.argv[1]) / 1e18:,.4f}')" "$1"; }
wei() { python3 -c "import sys;from decimal import Decimal;print(int(Decimal(sys.argv[1]) * 10**18))" "$1"; }
py() { python3 -c "import sys;a=[int(x) for x in sys.argv[2:]];print($1)" "$@"; }
lt() { python3 -c "import sys;sys.exit(0 if int(sys.argv[1] or 0) < int(sys.argv[2]) else 1)" "$1" "$2"; }

# view STUB SLUG "sig(args)": the decoded return line of `hyperdrive call`.
# An RPC failure (a timeout, a fork's upstream error) is read again.
view() { view_at "$1" "$(st "$2" address)" "$3"; }
# view_at STUB STARKNET_ADDRESS "sig(args)": the same, for a contract not in the record.
view_at() {
  for _ in 1 2 3 4 5 6 7 8; do
    o=$("$HD" call "$ABI" -c "$1" --at "$2" --network "$NET" "$3" 2>&1) || true
    case "$o" in *ommunication*|*"forking origin"*|*"read from state"*|*imed?out*|*imeout*|*onnection*|*"error sending request"*) sleep 10 ;; *) break ;; esac
  done
  printf '%s\n' "$o" | tail -1
}
LOG=$(mktemp -t hd-seed-log)
trap 'rm -f "$LOG"' EXIT
DRY=--dry-run; [ -z "$SEND" ] || DRY=""
# run WHAT CMD...: a transaction command; its output is printed and logged.
# Without --send a failed simulation is reported and the run goes on.
run() {
  what=$1; shift
  o=$(mktemp -t hd-seed-out)
  for _ in 1 2 3 4; do
    if "$@" >"$o" 2>&1; then rc=0; else rc=$?; fi
    # An RPC failure in the simulation (a timeout, a fork's upstream error;
    # nothing was sent) is tried again.
    [ "$rc" != 0 ] && grep -q "nothing sent" "$o" && grep -qE "ommunication|forking origin|read from state|imed out|imeout|error sending request" "$o" || break
    cat "$o"; echo "  (RPC error; trying again in 10 s)"; sleep 10
  done
  grep -v '^  account ' "$o" || true
  cat "$o" >> "$LOG"; rm -f "$o"
  if [ "$rc" != 0 ] && [ -z "$SEND" ]; then echo "  (not simulated: $what)"; return 0; fi
  return "$rc"
}
# send_as ACCOUNT STUB SLUG "call" [why it may not simulate]: `hyperdrive invoke` (simulated first).
send_as() { send_at_as "$1" "$2" "$(st "$3" address)" "$4" "$5"; }
# send_at_as ACCOUNT STUB STARKNET_ADDRESS "call" [why]: the same, for a contract not in the record.
send_at_as() {
  run "${5:-it needs an earlier transaction of this run}" "$HD" invoke "$ABI" -c "$2" --at "$3" --network "$NET" --account "$1" $DRY "$4"
}
send() { send_as "$ACCOUNT" "$@"; }
# A native Starknet transaction: native_as ACCOUNT CONTRACT ENTRY ARGS...
native_as() { a=$1; shift; run "it needs an earlier transaction of this run" "$HD" starknet-invoke "$@" --network "$NET" --account "$a" $DRY; }
# A transaction that needs the chain clock past a deadline: retried while
# the latest block is still before it. retry_as ACCOUNT STUB SLUG "call".
retry_as() {
  i=0
  until send_as "$@"; do
    i=$((i + 1)); [ "$i" -lt 12 ] || { echo "gave up after $i attempts"; exit 1; }
    echo "  not yet; retry in 15 s"; sleep 15; tick
  done
}
retry() { retry_as "$ACCOUNT" "$@"; }
ret() { printf '%s\n' "$1" | sed -n 's/.*->//p'; }
# The i-th integer (1-based, signed) of a `view` line's return values; hex values are skipped.
nth() { ret "$1" | python3 -c "import re,sys;v=re.findall(r'-?\d+', re.sub(r'0x[0-9a-fA-F]*', ' ', sys.stdin.read()));i=int(sys.argv[1]);print(v[i-1] if len(v)>=i else '')" "$2"; }
addr_of() { ret "$1" | grep -io '0x[0-9a-f]\{40\}' | head -1; }
# Every address of a `view` line's return values, in order (not the prefixes of longer hex).
addrs_of() { ret "$1" | python3 -c "import re,sys;print(' '.join(re.findall(r'0x[0-9a-fA-F]{40}(?![0-9a-fA-F])', sys.stdin.read())))"; }
b32_of() { ret "$1" | grep -io '0x[0-9a-f]\{64\}' | head -1; }
dec() { cast to-dec "$1"; }
lc() { printf '%s' "$1" | tr 'A-F' 'a-f'; }
same() { [ "$(lc "$1")" = "$(lc "$2")" ]; }
# Wait until wall-clock time T (Unix seconds) + MARGIN. A devnet makes a
# block afterwards, so its chain time (the latest block's) catches up.
wait_until() {
  [ -n "$SEND" ] || { echo "  (dry run: would wait until $(date -r "$1" 2>/dev/null || echo "$1") + ${MARGIN} s)"; return 0; }
  t=$(( $1 + MARGIN - $(date +%s) ))
  if [ "$t" -gt 0 ]; then echo "  waiting $t s ($2)"; sleep "$t"; fi
  tick
}
tick() {
  [ -n "$LOCAL" ] || return 0
  curl -s -X POST "$RPC" -H 'content-type: application/json' -d '{"jsonrpc":"2.0","id":1,"method":"devnet_createBlock","params":{}}' >/dev/null
}

# Per-section accounting: every account's STRK before and after (--send),
# or the fee estimates of the simulated transactions (dry run).
ALL_SN="$ME_SN"
for v in $VOTERS $BUYER; do ALL_SN="$ALL_SN $(acct_sn "$v")"; done
strk_all() { s=0; for a in $ALL_SN; do s=$(py "a[0]+a[1]" "$s" "$(strk_of "$a")"); done; echo "$s"; }
SUMMARY=""
section() { SECTION=$1; say "$2"; L0=$(wc -l < "$LOG"); [ -z "$SEND" ] || B0=$(strk_all); }
section_end() {
  if [ -n "$SEND" ]; then
    d=$(py "a[0]-a[1]" "$B0" "$(strk_all)")
    echo "  [$SECTION] STRK spent, all accounts (balances before - after): $(tok "$d")${1:+ ($1)}"
  else
    d=$(tail -n +"$((L0 + 1))" "$LOG" | python3 -c "import re,sys;print(int(sum(float(m) for m in re.findall(r'estimated (?:fee )?([0-9.]+) STRK', sys.stdin.read()))*1e18))")
    echo "  [$SECTION] estimated fees of the simulated transactions: $(tok "$d") STRK${1:+ (plus $1)}"
  fi
  SUMMARY="$SUMMARY
$SECTION|$d|$1"
}

CTL_EVM=$(st ens-eth-registrar-controller evm_address)
BASE_EVM=$(st ens-base-registrar evm_address)
WRAPPER_EVM=$(st ens-name-wrapper evm_address)
RESOLVER_EVM=$(st ens-public-resolver evm_address)
SEAPORT_EVM=$(st seaport-1-6 evm_address)
TUSD_EVM=$(st test-usd evm_address)
MORPHO_EVM=$(st morpho-blue evm_address)
ORACLE_EVM=$(st pragma-strk-usd evm_address)
IRM_EVM=$(st morpho-adaptive-curve-irm evm_address)
VAULT_EVM=$(st metamorpho-steakhouse-usdc evm_address)
PERMIT2_EVM=$(st uniswap-permit2 evm_address)
ROUTER_EVM=$(st uniswap-universal-router-v2 evm_address)
POSM_EVM=$(st uniswap-v4-position-manager evm_address)
TIMELOCK_EVM=$(st gov-timelock evm_address)
STREAMS_EVM=$(st token-streams evm_address)
PARAMS="($TUSD_EVM, $STRK_EVM, $ORACLE_EVM, $IRM_EVM, $LLTV_MARKET)"
MID=$(cast keccak "$(cast abi-encode 'p(address,address,address,address,uint256)' "$TUSD_EVM" $STRK_EVM "$ORACLE_EVM" "$IRM_EVM" $LLTV_MARKET)")
if [ -n "$SEND" ]; then mode=sending; else mode="dry run"; fi
echo "network $NET (rpc $RPC); deployments $STATE; $mode; sections $ONLY"
echo "deployer $ACCOUNT: $ME_SN (msg.sender $ME), $(tok "$(strk_of "$ME_SN")") STRK"
for v in $VOTERS; do a=$(acct_sn "$v"); echo "voter $v: $a, $(tok "$(strk_of "$a")") STRK"; done
[ -z "$BUYER" ] || { BUYER_SN=$(acct_sn "$BUYER"); BUYER_EVM=$(evm_of "$BUYER_SN"); echo "buyer $BUYER: $BUYER_SN, $(tok "$(strk_of "$BUYER_SN")") STRK"; }

# tUSD for an account: mint_tusd TO AMOUNT_WEI (the deployer owns TestToken).
mint_tusd() {
  bal=$(nth "$(view TestUsd test-usd "balanceOf($1)")" 1)
  if lt "$bal" "$2"; then
    need=$(py "a[0]-a[1]" "$2" "${bal:-0}")
    echo "tUSD: mint $(tok "$need") to $1"
    send TestUsd test-usd "mint($1, $need)"
  fi
}
# ERC20 tUSD allowance: approve_tusd ACCOUNT OWNER_EVM SPENDER AMOUNT_WEI
approve_tusd() {
  if lt "$(nth "$(view TestUsd test-usd "allowance($2, $3)")" 1)" "$4"; then send_as "$1" TestUsd test-usd "approve($3, $4)"; fi
}
node_of() { cast namehash "$1.eth"; }
label_id() { dec "$(cast keccak "$1")"; }

# ---------------------------------------------------------------- ens
if on ens; then
section ens "ENS: $(echo $NAMES | sed 's/\([a-z-]*\)/\1.eth/g')"
MIN_AGE=$(nth "$(view EnsController ens-eth-registrar-controller "minCommitmentAge()")" 1)
RENT_TOTAL=0
TODO=""
secret_of() { cast keccak "hyperdrive seed $1.eth $ME"; }
data_of() {
  n=$(node_of "$1")
  printf '[%s, %s, %s]' "$(cast calldata 'setAddr(bytes32,address)' "$n" "$ME")" \
    "$(cast calldata 'setText(bytes32,string,string)' "$n" url "$SITE")" \
    "$(cast calldata 'setText(bytes32,string,string)' "$n" description "$(desc_of "$1")")"
}
args_of() {
  rev=false; [ "$1" = "$PRIMARY" ] && rev=true
  printf '"%s", %s, %s, %s, %s, %s, %s, 0' "$1" "$ME" "$YEAR" "$(secret_of "$1")" "$RESOLVER_EVM" "$(data_of "$1")" "$rev"
}
for n in $NAMES; do
  if view EnsController ens-eth-registrar-controller "available(\"$n\")" | grep -q true; then
    c=$(b32_of "$(view EnsController ens-eth-registrar-controller "makeCommitment($(args_of "$n"))")")
    at=$(nth "$(view EnsController ens-eth-registrar-controller "commitments($c)")" 1)
    if [ "${at:-0}" != 0 ]; then
      echo "$n.eth: committed at $at"
    else
      echo "$n.eth: commit $c"
      send EnsController ens-eth-registrar-controller "commit($c)"
    fi
    TODO="$TODO $n"
  else
    holder=$(addr_of "$(view EnsBaseRegistrar ens-base-registrar "ownerOf($(label_id "$n"))")")
    if same "$holder" "$WRAPPER_EVM"; then holder=$(addr_of "$(view EnsNameWrapper ens-name-wrapper "ownerOf($(dec "$(node_of "$n")"))")"); fi
    echo "$n.eth: registered (holder ${holder:-unknown})"
  fi
done
if [ -n "$TODO" ]; then
  wait_until "$(($(date +%s) + MIN_AGE))" "minCommitmentAge $MIN_AGE s"
  for n in $TODO; do
    p=$(view EnsController ens-eth-registrar-controller "rentPrice(\"$n\", $YEAR)")
    price=$(py "a[0]+a[1]" "$(nth "$p" 1)" "$(nth "$p" 2)")
    value=$(py "a[0]*10300//10000+1" "$price")
    echo "$n.eth: rent $(tok "$price") STRK for 365 days (sent $(tok "$value"), the controller refunds the rest)"
    RENT_TOTAL=$(py "a[0]+a[1]" "$RENT_TOTAL" "$price")
    retry EnsController ens-eth-registrar-controller "register{value: $value}($(args_of "$n"))" "register needs its commit to be ${MIN_AGE} s old"
  done
  echo "rent paid: $(tok "$RENT_TOTAL") STRK"
fi
if [ -n "$SEND" ]; then
  for n in $NAMES; do
    node=$(node_of "$n")
    echo "$n.eth: addr $(addr_of "$(view EnsResolver ens-public-resolver "addr($node)")"), url$(ret "$(view EnsResolver ens-public-resolver "text($node, \"url\")")")"
  done
  rn=$(cast namehash "$(lc "${ME#0x}").addr.reverse")
  echo "primary name of $ME:$(ret "$(view EnsResolver ens-public-resolver "name($rn)")")"
fi
section_end "rent $(tok "$RENT_TOTAL") STRK"
fi

# ---------------------------------------------------------------- seaport
if on seaport; then
section seaport "Seaport: $LIST_NAME.eth for $LIST_STRK STRK, an offer of $OFFER_TUSD tUSD for $OFFER_NAME.eth, $SALE_NAME.eth for $SALE_TUSD tUSD${BUYER:+ (bought by $BUYER)}"
COUNTER=$(nth "$(view SeaportStub seaport-1-6 "getCounter($ME)")" 1)
# Each order starts at its name's registration (expiry - 365 days) and has a
# fixed salt, so its hash is the same on every run (the idempotence check).
reg_time() { e=$(nth "$(view EnsBaseRegistrar ens-base-registrar "nameExpires($(label_id "$1"))")" 1); echo $((${e:-0} - YEAR)); }
status() { view SeaportStub seaport-1-6 "getOrderStatus($1)"; }
# The seller holds a name's BaseRegistrar ERC721: unwrap it when wrapped.
erc721() {
  holder=$(addr_of "$(view EnsBaseRegistrar ens-base-registrar "ownerOf($(label_id "$1"))")")
  if same "$holder" "$WRAPPER_EVM"; then
    echo "$1.eth is wrapped: NameWrapper.unwrapETH2LD (the account holds its BaseRegistrar ERC721 afterwards)"
    send EnsNameWrapper ens-name-wrapper "unwrapETH2LD($(cast keccak "$1"), $ME, $ME)"
  elif same "$holder" "$ME"; then
    echo "$1.eth: the account holds its ERC721"
  else
    echo "$1.eth: ERC721 held by ${holder:-nobody}"
  fi
}
# validate_order WHAT HEAD (OrderParameters without totalOriginalConsiderationItems): validate unless validated.
validate_order() {
  h=$(b32_of "$(view SeaportStub seaport-1-6 "getOrderHash(($2, $COUNTER))")")
  if status "$h" | grep -q '(true'; then echo "$1: validated ($h)"; else echo "$1: validate ($h)"; send SeaportStub seaport-1-6 "validate([(($2, 1), 0x)])"; fi
  OHASH_LAST=$h
}
if view EnsBaseRegistrar ens-base-registrar "isApprovedForAll($ME, $SEAPORT_EVM)" | grep -q true; then
  echo "BaseRegistrar: Seaport approved"
else
  send EnsBaseRegistrar ens-base-registrar "setApprovalForAll($SEAPORT_EVM, true)"
fi

erc721 "$LIST_NAME"
T0=$(reg_time "$LIST_NAME")
if [ "$T0" -gt 0 ]; then
  LP=$(wei "$LIST_STRK")
  validate_order "listing $LIST_NAME.eth for $LIST_STRK STRK, 60 days" \
    "$ME, $ZERO, [(2, $BASE_EVM, $(label_id "$LIST_NAME"), 1, 1)], [(0, $ZERO, 0, $LP, $LP, $ME)], 0, $T0, $((T0 + 60 * 86400)), $Z32, $(dec "$(cast keccak "hyperdrive seed listing $LIST_NAME.eth")"), $Z32"
else echo "(the listing needs $LIST_NAME.eth registered: --only ens)"; fi

OP=$(wei "$OFFER_TUSD")
T1=$(reg_time "$OFFER_NAME")
if [ "$T1" -gt 0 ]; then
  mint_tusd "$ME" "$OP"
  approve_tusd "$ACCOUNT" "$ME" "$SEAPORT_EVM" "$OP"
  validate_order "offer of $OFFER_TUSD tUSD for $OFFER_NAME.eth, 30 days" \
    "$ME, $ZERO, [(1, $TUSD_EVM, 0, $OP, $OP)], [(3, $WRAPPER_EVM, $(dec "$(node_of "$OFFER_NAME")"), 1, 1, $ME)], 0, $T1, $((T1 + 30 * 86400)), $Z32, $(dec "$(cast keccak "hyperdrive seed offer $OFFER_NAME.eth")"), $Z32"
else echo "(the offer needs $OFFER_NAME.eth registered: --only ens)"; fi

T2=$(reg_time "$SALE_NAME")
if [ "$T2" -gt 0 ]; then
  SP=$(wei "$SALE_TUSD")
  SID=$(label_id "$SALE_NAME")
  SSALT=$(dec "$(cast keccak "hyperdrive seed sale $SALE_NAME.eth")")
  SEND_T=$((T2 + 30 * 86400))
  SHEAD="$ME, $ZERO, [(2, $BASE_EVM, $SID, 1, 1)], [(1, $TUSD_EVM, 0, $SP, $SP, $ME)], 0, $T2, $SEND_T, $Z32, $SSALT, $Z32"
  SHASH=$(b32_of "$(view SeaportStub seaport-1-6 "getOrderHash(($SHEAD, $COUNTER))")")
  filled=$(nth "$(status "$SHASH")" 1)
  if [ "${filled:-0}" != 0 ]; then
    echo "listing $SALE_NAME.eth for $SALE_TUSD tUSD: sold ($SHASH)"
  else
    erc721 "$SALE_NAME"
    validate_order "listing $SALE_NAME.eth for $SALE_TUSD tUSD, 30 days" "$SHEAD"
    if [ -n "$BUYER" ]; then
      # The buyer pays in tUSD (minted to it by the deployer) through
      # fulfillBasicOrder, ERC20_TO_ERC721 (basicOrderType 8), as the app does.
      mint_tusd "$BUYER_EVM" "$SP"
      approve_tusd "$BUYER" "$BUYER_EVM" "$SEAPORT_EVM" "$SP"
      echo "$BUYER buys $SALE_NAME.eth for $SALE_TUSD tUSD"
      send_as "$BUYER" SeaportStub seaport-1-6 "fulfillBasicOrder(($TUSD_EVM, 0, $SP, $ME, $ZERO, $BASE_EVM, $SID, 1, 8, $T2, $SEND_T, $Z32, $SSALT, $Z32, $Z32, 0, [], 0x))" "the buyer fills the listing validated above"
      [ -z "$SEND" ] || echo "$SALE_NAME.eth ERC721 owner: $(addr_of "$(view EnsBaseRegistrar ens-base-registrar "ownerOf($SID)")") (buyer $BUYER_EVM)"
    else
      echo "(no --buyer: the tUSD listing stays open)"
    fi
  fi
else echo "(the tUSD listing needs $SALE_NAME.eth registered: --only ens)"; fi
section_end ""
fi

# ---------------------------------------------------------------- uniswap
if on uniswap; then
section uniswap "Uniswap v4 tUSD / native STRK pool: a narrow position around the price, then $(echo $SWAPS | wc -w | tr -d ' ') swaps"
KEY="($ZERO, $TUSD_EVM, 3000, 60, $ZERO)"
POOL_ID=$(cast keccak "$(cast abi-encode 'k(address,address,uint24,int24,address)' $ZERO "$TUSD_EVM" 3000 60 $ZERO)")
slot0() { view StateViewStub uniswap-v4-state-view "getSlot0($POOL_ID)"; }
# tUSD per STRK at a sqrtPriceX96.
price_of() { python3 -c "import sys;print(f'{(int(sys.argv[1]) / 2**96) ** 2:.6f}')" "$1"; }
s=$(slot0); SQRT=$(nth "$s" 1); TICK=$(nth "$s" 2)
echo "pool $POOL_ID: price $(price_of "$SQRT") tUSD per STRK (tick $TICK), liquidity $(nth "$(view StateViewStub uniswap-v4-state-view "getLiquidity($POOL_ID)")" 1)"
EXP=$(($(date +%s) + 30 * 86400))
DEADLINE=$(($(date +%s) + 7200))
# Permit2: tUSD approve(Permit2) once, then Permit2.approve(tUSD, SPENDER) for an amount.
permit2() {
  approve_tusd "$ACCOUNT" "$ME" "$PERMIT2_EVM" "$MAX160"
  a=$(view Permit2Stub uniswap-permit2 "allowance($ME, $TUSD_EVM, $1)")
  if lt "$(nth "$a" 1)" "$2" || lt "$(nth "$a" 2)" "$(($(date +%s) + 600))"; then
    send Permit2Stub uniswap-permit2 "approve($TUSD_EVM, $1, $2, $EXP)"
  fi
}
# The narrow position: skipped once the deployer holds a second position (the launch minted the first).
npos=$(nth "$(view PositionManagerStub uniswap-v4-position-manager "balanceOf($ME)")" 1)
if [ "${npos:-0}" -ge 2 ]; then
  echo "positions held: $npos (the narrow position exists)"
else
  eval "$(python3 - "$SQRT" "$TICK" "$POS_STRK" "$POS_HALF_WIDTH" <<'EOF'
import math, sys
sp, tick, strk, w = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
Q = 2**96
lo = (tick // 60) * 60 - w
hi = lo + 2 * w + 60
sa, sb = int(1.0001 ** (lo / 2) * Q), int(1.0001 ** (hi / 2) * Q)
a0 = strk * 10**18
L = a0 * sp * sb // (Q * (sb - sp)) * 99 // 100
a1 = L * (sp - sa) // Q
print(f"LO={lo} HI={hi} LIQ={L} MAX0={a0} MAX1={a1 * 101 // 100 + 1}")
EOF
)"
  echo "mint: ticks [$LO, $HI], $(tok "$MAX0") STRK and up to $(tok "$MAX1") tUSD, liquidity $LIQ"
  mint_tusd "$ME" "$MAX1"
  permit2 "$POSM_EVM" "$MAX1"
  MINT=$(cast abi-encode 'm((address,address,uint24,int24,address),int24,int24,uint256,uint128,uint128,address,bytes)' \
    "$KEY" "$LO" "$HI" "$LIQ" "$MAX0" "$MAX1" $MSG_SENDER 0x)
  DATA=$(cast abi-encode 'u(bytes,bytes[])' 0x020d14 "[$MINT,$(cast abi-encode 's(address,address)' $ZERO "$TUSD_EVM"),$(cast abi-encode 'w(address,address)' $ZERO $MSG_SENDER)]")
  send PositionManagerStub uniswap-v4-position-manager "modifyLiquidities{value: $MAX0}($DATA, $DEADLINE)" "the mint needs the approvals above"
fi
# Swaps: skipped once the pool has as many Swap logs as SWAPS lists.
T_SWAP=$(cast keccak "Swap(bytes32,address,int128,int128,uint160,uint128,int24,uint24)")
done_n=$(count_logs "$(st uniswap-v4-pool-manager address)" "$(st uniswap-v4-pool-manager deploy_block)" "$T_SWAP" "$POOL_ID")
echo "swaps on the pool so far: $done_n"
i=0
for sw in $SWAPS; do
  i=$((i + 1))
  [ "$i" -gt "$done_n" ] || continue
  side=${sw%%:*}; amt=$(wei "${sw#*:}")
  s=$(slot0); before=$(nth "$s" 1)
  # Minimum out: the pool price less the 0.3% fee, with 10% for price impact.
  if [ "$side" = strk ]; then
    min=$(python3 -c "import sys;print(int(int(sys.argv[1]) * (int(sys.argv[2]) / 2**96) ** 2 * 0.997 * 0.9))" "$amt" "$before")
    zf=true; cin=$ZERO; cout=$TUSD_EVM; val="{value: $amt}"; label="${sw#*:} STRK -> tUSD"
  else
    min=$(python3 -c "import sys;print(int(int(sys.argv[1]) / (int(sys.argv[2]) / 2**96) ** 2 * 0.997 * 0.9))" "$amt" "$before")
    zf=false; cin=$TUSD_EVM; cout=$ZERO; val=""; label="${sw#*:} tUSD -> STRK"
    mint_tusd "$ME" "$amt"
    permit2 "$ROUTER_EVM" "$amt"
  fi
  P=$(cast abi-encode 'p(((address,address,uint24,int24,address),bool,uint128,uint128,bytes))' "($KEY,$zf,$amt,$min,0x)")
  IN=$(cast abi-encode 'u(bytes,bytes[])' 0x060c0f "[$P,$(cast abi-encode 's(address,uint256)' $cin "$amt"),$(cast abi-encode 't(address,uint256)' $cout "$min")]")
  echo "swap $i: $label"
  send RouterStub uniswap-universal-router-v2 "execute${val}(0x10, [$IN], $DEADLINE)" "a tUSD swap needs the approvals above"
  if [ -n "$SEND" ]; then
    after=$(nth "$(slot0)" 1)
    python3 -c "import sys
b,a=[(int(x)/2**96)**2 for x in sys.argv[1:3]]
print(f'  price {b:.6f} -> {a:.6f} tUSD per STRK: impact {(a/b-1)*100:+.3f}%')" "$before" "$after"
  fi
done
echo "pool now: price $(price_of "$(nth "$(slot0)" 1)") tUSD per STRK, liquidity $(nth "$(view StateViewStub uniswap-v4-state-view "getLiquidity($POOL_ID)")" 1)"
section_end "swap inputs and $POS_STRK STRK into the position"
fi

# ---------------------------------------------------------------- vault
if on vault; then
section vault "MetaMorpho vault: acceptCap, supply queue, deposit $VAULT_DEPOSIT_TUSD tUSD"
cfg=$(view MetaMorphoStub metamorpho-steakhouse-usdc "config($MID)")
pend=$(view MetaMorphoStub metamorpho-steakhouse-usdc "pendingCap($MID)")
if [ "$(nth "$cfg" 1)" != 0 ]; then
  echo "cap: $(tok "$(nth "$cfg" 1)") tUSD"
elif [ "$(nth "$pend" 2)" != 0 ]; then
  echo "pending cap $(tok "$(nth "$pend" 1)") tUSD, valid at $(nth "$pend" 2) (now $(date +%s))"
  send MetaMorphoStub metamorpho-steakhouse-usdc "acceptCap($PARAMS)"
else
  echo "no cap and none pending: registry/launch/sepolia.sh submits it"
fi
if [ "$(nth "$(view MetaMorphoStub metamorpho-steakhouse-usdc "supplyQueueLength()")" 1)" != 0 ]; then
  echo "supply queue set"
else
  send MetaMorphoStub metamorpho-steakhouse-usdc "setSupplyQueue([$MID])" "setSupplyQueue needs the cap accepted above"
fi
VD=$(wei "$VAULT_DEPOSIT_TUSD")
if [ "$(nth "$(view MetaMorphoStub metamorpho-steakhouse-usdc "balanceOf($ME)")" 1)" != 0 ]; then
  echo "the account holds vault shares: deposit done"
else
  mint_tusd "$ME" "$VD"
  approve_tusd "$ACCOUNT" "$ME" "$VAULT_EVM" "$VD"
  send MetaMorphoStub metamorpho-steakhouse-usdc "deposit($VD, $ME)" "the deposit needs the cap and supply queue above"
fi
[ -z "$SEND" ] || echo "vault total assets: $(tok "$(nth "$(view MetaMorphoStub metamorpho-steakhouse-usdc "totalAssets()")" 1)") tUSD"
section_end "tUSD only (minted)"
fi

# ---------------------------------------------------------------- morpho
market() {
  m=$(view MorphoStub morpho-blue "market($MID)")
  ms=$(ret "$m" | tr -d '() ')
  r=$(nth "$(view IrmStub morpho-adaptive-curve-irm "borrowRateView($PARAMS, ($ms))")" 1)
  python3 -c "import math,sys
s,b,r=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
u=b/s if s else 0; ba=math.expm1(r*31536000/1e18)
print(f'supplied {s/1e18:,.2f} tUSD, borrowed {b/1e18:,.2f} tUSD, utilization {u*100:.2f}%, borrow APY {ba*100:.3f}%, supply APY {ba*u*100:.4f}% (no fee)')" "$(nth "$m" 1)" "$(nth "$m" 3)" "$r"
}
if on morpho; then
section morpho "Morpho Blue tUSD / STRK market: supply down to $MORPHO_SUPPLY_KEEP_TUSD tUSD, $MORPHO_COLLATERAL_STRK STRK collateral, borrow $MORPHO_BORROW_TUSD tUSD"
echo "now: $(market)"
pos=$(view MorphoStub morpho-blue "position($MID, $ME)")
m=$(view MorphoStub morpho-blue "market($MID)")
mine=$(py "a[0]*a[1]//a[2] if a[2] else 0" "$(nth "$pos" 1)" "$(nth "$m" 1)" "$(nth "$m" 2)")
KEEP=$(wei "$MORPHO_SUPPLY_KEEP_TUSD")
if [ "$(nth "$pos" 2)" != 0 ]; then
  echo "the account already borrows on this market (borrow shares $(nth "$pos" 2))"
else
  C=$(wei "$MORPHO_COLLATERAL_STRK")
  B=$(wei "$MORPHO_BORROW_TUSD")
  # Withdraw down to KEEP, leaving the market at least 10x the borrow (the
  # vault's deposit supplies the rest): utilization up to 10%.
  w=$(py "max(0, min(a[0]-a[1], a[2]-10*a[3]))" "$mine" "$KEEP" "$(nth "$m" 1)" "$B")
  if [ "$w" != 0 ]; then
    echo "withdraw $(tok "$w") of the account's $(tok "$mine") tUSD supply"
    send MorphoStub morpho-blue "withdraw($PARAMS, $w, 0, $ME, $ME)"
  fi
  price=$(nth "$(view OracleStub pragma-strk-usd "price()")" 1)
  python3 -c "import sys
c,b,p=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
print(f'collateral {c/1e18:,.0f} STRK at {p/1e36:.5f} tUSD = {c*p/1e36/1e18:,.2f} tUSD; borrow {b/1e18:,.0f} tUSD: LTV {b/(c*p/1e36)*100:.1f}% (LLTV 77%)')" "$C" "$B" "$price"
  if [ "$(nth "$pos" 3)" = 0 ]; then
    # Morpho pulls the collateral with STRK.transferFrom: a native approve to Morpho's Starknet address.
    native_as "$ACCOUNT" $STRK approve "$(st morpho-blue address)" "$C" 0
    send MorphoStub morpho-blue "supplyCollateral($PARAMS, $C, $ME, 0x)" "supplyCollateral needs the approve above"
  fi
  send MorphoStub morpho-blue "borrow($PARAMS, $B, 0, $ME, $ME)" "borrow needs the collateral supplied above"
fi
[ -z "$SEND" ] || echo "after: $(market)"
section_end "$MORPHO_COLLATERAL_STRK STRK collateral, kept by the account"
fi

# ---------------------------------------------------------------- gov
# The proposal's state: none (GovernorNonexistentProposal, 0x6ad06075) or
# 0..7 (0 Pending, 1 Active, 2 Canceled, 3 Defeated, 4 Succeeded, 5 Queued,
# 6 Expired, 7 Executed). Any other failure (an RPC error) is read again.
state() {
  for _ in 1 2 3 4 5 6; do
    s=$(view GovernorStub hyper-governor "state($1)")
    case "$s" in
      *6ad06075*) echo none; return ;;
      *reverted*|*rror*) sleep 5 ;;
      *) nth "$s" 1; return ;;
    esac
  done
  echo "cannot read the proposal state: $s" >&2; exit 1
}
# proposal_id ACT DESC: the id; a proposal with the same text that was
# canceled, defeated or expired keeps its id, so it is submitted again with
# a resubmission note. Sets PID, PDESC, PHASH.
proposal_id() {
  PDESC=$2; rev=1
  while :; do
    PHASH=$(cast keccak "$PDESC")
    PID=$(nth "$(view GovernorStub hyper-governor "hashProposal($1, $PHASH)")" 1)
    S=$(state "$PID")
    case "$S" in
      2|3|6)
        rev=$((rev + 1))
        [ "$rev" -le 5 ] || { echo "proposal $PID: state $S after 4 resubmissions: stopping"; exit 1; }
        echo "proposal $PID: state $S (2 Canceled, 3 Defeated, 6 Expired): submitting it again"
        PDESC="$2

Resubmission $rev: an earlier submission of this text did not pass." ;;
      *) return ;;
    esac
  done
}
SUPPORT_NAME() { case "$1" in 0) echo Against ;; 1) echo For ;; 2) echo Abstain ;; esac; }
# vote PID SUPPORT ACCOUNT ACCOUNT_EVM REASON: castVoteWithReason unless voted.
vote() {
  if view GovernorStub hyper-governor "hasVoted($1, $4)" | grep -q true; then
    echo "$3 has voted"
  else
    echo "$3 votes $(SUPPORT_NAME "$2"): $5"
    retry_as "$3" GovernorStub hyper-governor "castVoteWithReason($1, $2, \"$5\")"
  fi
}
# Voters: support and reason by position (Against, Abstain, For, ...).
voter_support() { case $(( $1 % 3 )) in 1) echo 0 ;; 2) echo 2 ;; 0) echo 1 ;; esac; }
voter_reason_p1() {
  case "$1" in
    0) echo "A 91.5% LLTV leaves little room for oracle lag on a testnet feed; I would wait for a correlated-asset market that needs it." ;;
    2) echo "No objection to the LLTV; abstaining on the stream until the treasury has a spending policy." ;;
    1) echo "Standard Morpho tier, no funds move, and the stream is small and cancellable." ;;
  esac
}
voter_reason_p2() {
  case "$1" in
    0) echo "86% is enough for liquid staking pairs; one tier fewer to monitor." ;;
    2) echo "Abstain: no market planned for this tier yet." ;;
    1) echo "86% is Morpho's usual tier for LST / ETH markets." ;;
  esac
}
voters_vote() {
  k=0
  for v in $VOTERS; do
    k=$((k + 1)); s=$(voter_support "$k")
    vote "$1" "$s" "$v" "$(evm_of "$(acct_sn "$v")")" "$($2 "$s")"
  done
}

if on gov; then
section gov "Governance: treasury top-up, votes, proposal 1 (enableLltv 91.5% and a STRK stream) to execution"
TL_SN=$(st gov-timelock address)
# Votes: voters lock VOTER_STRK each; the deployer locks so its own votes
# reach 5% of the vSTRK supply (quorum is 4% at the snapshot: 25% margin).
lock_for() {
  a=$(acct_sn "$1"); locked=$(u256 "$(snc $VSTRK balance_of "$a")"); dlg=$(snc $VSTRK delegates "$a")
  if [ "$locked" != 0 ] && [ "$dlg" != "$(python3 -c "import sys;print(int(sys.argv[1],16))" "$a")" ]; then
    echo "$1: vSTRK.delegate(self)"; native_as "$1" $VSTRK delegate "$a"
  fi
  if lt "$locked" "$2"; then
    add=$(py "a[0]-a[1]" "$2" "$locked")
    echo "$1: STRK.lock_and_delegate(self, $(tok "$add") STRK)"; native_as "$1" $STRK lock_and_delegate "$a" "$add" 0
  else echo "$1: $(tok "$locked") vSTRK locked"; fi
}
CALL_LLTV=$(cast calldata 'enableLltv(uint256)' $LLTV_P1)
STREAM_TOTAL=$(py "a[0]*a[1]" $STREAM_RATE $STREAM_SECONDS)   # past 2^63: not shell arithmetic
CALL_APPROVE=$(cast calldata 'approve(address,uint256)' "$STREAMS_EVM" "$STREAM_TOTAL")
CALL_STREAM=$(cast calldata 'create(address,address,uint128,uint64)' "$ME" $STRK_EVM $STREAM_RATE $STREAM_SECONDS)
ACT1="[$MORPHO_EVM, $STRK_EVM, $STREAMS_EVM], [0, 0, 0], [$CALL_LLTV, $CALL_APPROVE, $CALL_STREAM]"
DESC1="Enable a 91.5% LLTV on Morpho Blue and fund a 7-day maintenance stream

1. Morpho Blue enableLltv(915000000000000000): adds 91.5% to the enabled liquidation LTVs. It is the LLTV Morpho uses on Ethereum for correlated pairs such as stablecoin / stablecoin and LST / ETH. Enabling an LLTV creates no market and moves no funds.
2. STRK approve(TokenStreams, 60.48 STRK) and TokenStreams create(maintainer $ME, STRK, 0.0001 STRK per second, 604800 s): 60.48 STRK from the treasury over 7 days, cancellable by the timelock.

Run by the timelock, which owns Morpho Blue and holds the treasury."
REASON1="Standard Morpho tier for correlated assets, no funds at risk, and a small cancellable stream for maintenance."
proposal_id "$ACT1" "$DESC1"
echo "proposal 1: $PID (state $S)"
S1=$S
if [ "$S1" = none ] && view MorphoStub morpho-blue "isLltvEnabled($LLTV_P1)" | grep -q true; then
  echo "Morpho Blue already has LLTV 91.5% enabled (not through this proposal): proposal 1 skipped"
  S1=skip
fi
# Treasury top-up (STRK by native transfer, tUSD minted), until proposal 1
# has run: its stream draws on it, and a later run does not refill it.
if [ "$S1" != 7 ]; then
  tl=$(strk_of "$TL_SN"); want=$(wei "$TREASURY_STRK")
  if lt "$tl" "$want"; then
    add=$(py "a[0]-a[1]" "$want" "$tl")
    echo "treasury: send $(tok "$add") STRK to the timelock"
    native_as "$ACCOUNT" $STRK transfer "$TL_SN" "$add" 0
  else echo "treasury holds $(tok "$tl") STRK"; fi
  mint_tusd "$TIMELOCK_EVM" "$(wei "$TREASURY_TUSD")"
fi
if [ "$S1" = none ] || [ "$S1" = 0 ] || [ "$S1" = 1 ]; then
  for v in $VOTERS; do lock_for "$v" "$(wei "$VOTER_STRK")"; done
  supply=$(u256 "$(snc $VSTRK total_supply)"); mine=$(u256 "$(snc $VSTRK balance_of "$ME_SN")")
  need=$(py "max(2*10**18, -(-(-(-(a[0]-a[1])*125//2400))//10**18)*10**18)" "$supply" "$mine")
  echo "vSTRK supply $(tok "$supply"); deployer target $(tok "$need")"
  lock_for "$ACCOUNT" "$need"
fi
S=$S1
while :; do
  if [ -z "$SEND" ]; then
    [ "$S" != none ] || send GovernorStub hyper-governor "propose($ACT1, \"$PDESC\")" "propose needs the votes locked above"
    [ "$S" = 7 ] || [ "$S" = skip ] || echo "(dry run: proposal 1 state ${S}; votes, queue and execute follow with --send)"
    break
  fi
  case "$S" in
    skip) break ;;
    none)
      # The proposer's votes are read at clock() - 1: a moment after the lock.
      tick; sleep 2; tick
      retry GovernorStub hyper-governor "propose($ACT1, \"$PDESC\")"
      echo "proposed: Pending for the voting delay" ;;
    0) wait_until "$(nth "$(view GovernorStub hyper-governor "proposalSnapshot($PID)")" 1)" "voting delay" ;;
    1)
      vote "$PID" 1 "$ACCOUNT" "$ME" "$REASON1"
      voters_vote "$PID" voter_reason_p1
      wait_until "$(nth "$(view GovernorStub hyper-governor "proposalDeadline($PID)")" 1)" "voting period" ;;
    4) retry GovernorStub hyper-governor "queue($ACT1, $PHASH)" ;;
    5)
      wait_until "$(nth "$(view GovernorStub hyper-governor "proposalEta($PID)")" 1)" "timelock delay"
      retry GovernorStub hyper-governor "execute($ACT1, $PHASH)" ;;
    7) echo "proposal 1 executed"; break ;;
    *) echo "proposal 1 state $S (2 Canceled, 3 Defeated, 6 Expired): stopping; a new run submits it again"; exit 1 ;;
  esac
  S=$(state "$PID")
  echo "  state: $S (0 Pending, 1 Active, 4 Succeeded, 5 Queued, 7 Executed)"
done
if [ -n "$SEND" ] && [ "$S" != skip ]; then
  v=$(view GovernorStub hyper-governor "proposalVotes($PID)")
  echo "votes against / for / abstain: $(tok "$(nth "$v" 1)") / $(tok "$(nth "$v" 2)") / $(tok "$(nth "$v" 3)")"
  echo "Morpho Blue isLltvEnabled(0.915e18):$(ret "$(view MorphoStub morpho-blue "isLltvEnabled($LLTV_P1)")")"
  echo "TokenStreams streams: $(nth "$(view StreamsStub token-streams "count()")" 1); treasury $(tok "$(strk_of "$TL_SN")") STRK"
fi

# Proposal 2 is proposed last and left Active, so the app shows a vote in
# progress after the run. A later run queues and executes it if it passed.
echo
echo "-- proposal 2 (enableLltv 86%), left Active"
ACT2="[$MORPHO_EVM], [0], [$(cast calldata 'enableLltv(uint256)' $LLTV_P2)]"
DESC2="Enable an 86% LLTV on Morpho Blue

Adds 86% (860000000000000000) to Morpho Blue's enabled liquidation LTVs, the tier Morpho uses on Ethereum for liquid staking / ETH markets. Enabling an LLTV creates no market and moves no funds.

One action, run by the timelock that owns Morpho Blue: MorphoBlue.enableLltv(860000000000000000)."
REASON2="86% is the usual Morpho tier for LST / ETH; it moves no funds."
proposal_id "$ACT2" "$DESC2"
echo "proposal 2: $PID (state $S)"
if [ "$S" = none ] && view MorphoStub morpho-blue "isLltvEnabled($LLTV_P2)" | grep -q true; then
  echo "LLTV 86% is already enabled: proposal 2 skipped"
elif [ -z "$SEND" ]; then
  [ "$S" != none ] || send GovernorStub hyper-governor "propose($ACT2, \"$PDESC\")" "propose needs the votes locked above"
else
  case "$S" in
    none)
      retry GovernorStub hyper-governor "propose($ACT2, \"$PDESC\")"
      S=0 ;;
  esac
  case "$S" in
    0|1)
      wait_until "$(nth "$(view GovernorStub hyper-governor "proposalSnapshot($PID)")" 1)" "voting delay"
      vote "$PID" 1 "$ACCOUNT" "$ME" "$REASON2"
      voters_vote "$PID" voter_reason_p2
      dl=$(nth "$(view GovernorStub hyper-governor "proposalDeadline($PID)")" 1)
      v=$(view GovernorStub hyper-governor "proposalVotes($PID)")
      echo "proposal 2 is Active: against / for / abstain $(tok "$(nth "$v" 1)") / $(tok "$(nth "$v" 2)") / $(tok "$(nth "$v" 3)")"
      echo "voting closes at $dl ($(date -u -r "$dl" 2>/dev/null)); after that queue and execute it (a new run with --only gov does)" ;;
    4) retry GovernorStub hyper-governor "queue($ACT2, $PHASH)"; echo "proposal 2 queued" ;;
    5)
      eta=$(nth "$(view GovernorStub hyper-governor "proposalEta($PID)")" 1)
      if [ "$eta" -lt "$(date +%s)" ]; then retry GovernorStub hyper-governor "execute($ACT2, $PHASH)"; else echo "proposal 2 queued, executable at $eta"; fi ;;
    7) echo "proposal 2 executed" ;;
  esac
fi
section_end "$TREASURY_STRK STRK to the treasury and vSTRK locks, kept"
fi

# ---------------------------------------------------------------- vault2
if on vault2; then
section vault2 "Morpho Vault V2 \"$V2_NAME\": adapter and caps on the tUSD / STRK market, deposit $V2_DEPOSIT_TUSD tUSD, allocate $V2_ALLOCATE_TUSD"
[ -n "$(st morpho-vault-v2-factory address)" ] && [ -n "$(st morpho-market-v1-adapter-v2-factory address)" ] || { echo "no morpho-vault-v2-factory or morpho-market-v1-adapter-v2-factory in $STATE"; exit 3; }
# The adapter supplies only to markets lent in the vault's asset with the
# AdaptiveCurveIrm its factory was built with (LoanAssetMismatch, IrmMismatch):
# check the market's parameters on Morpho Blue before anything is sent.
mp=$(addrs_of "$(view MorphoStub morpho-blue "idToMarketParams($MID)")")
aci=$(addr_of "$(view AdapterFactoryStub morpho-market-v1-adapter-v2-factory "adaptiveCurveIrm()")")
set -- $mp
if ! same "${1:-}" "$TUSD_EVM" || ! same "${2:-}" "$STRK_EVM" || ! same "${4:-}" "$aci"; then
  echo "market $MID on Morpho Blue: ${mp:-not created}; the adapter needs loan token tUSD and irm $aci: stopping"; exit 1
fi
echo "market $MID: loan tUSD, collateral STRK, irm $aci (the adapter factory's AdaptiveCurveIrm): the adapter accepts it"
MPDATA=$(cast abi-encode 'f((address,address,address,address,uint256))' "$PARAMS")   # the adapter's data: abi.encode(marketParams)
v2_addr() { addr_of "$(view VaultV2FactoryStub morpho-vault-v2-factory "vaultV2($ME, $TUSD_EVM, $V2_SALT)")"; }
V2=$(v2_addr)
if [ -z "$V2" ]; then
  echo "createVaultV2(deployer, tUSD, salt $V2_SALT)"
  send VaultV2FactoryStub morpho-vault-v2-factory "createVaultV2($ME, $TUSD_EVM, $V2_SALT)"
  [ -z "$SEND" ] || V2=$(v2_addr)
fi
if [ -z "$V2" ]; then
  echo "(dry run: the rest of the section needs the vault created above)"
else
  V2_SN=$(sn_of "$V2")
  echo "vault $V2 (Starknet $V2_SN)"
  vv() { view_at VaultV2Stub "$V2_SN" "$1"; }
  vsend() { send_at_as "$ACCOUNT" VaultV2Stub "$V2_SN" "$1" "${2:-it needs an earlier transaction of this run}"; }
  A=$(addr_of "$(view AdapterFactoryStub morpho-market-v1-adapter-v2-factory "morphoMarketV1AdapterV2($V2)")")
  if [ -z "$A" ]; then
    echo "createMorphoMarketV1AdapterV2(vault)"
    send AdapterFactoryStub morpho-market-v1-adapter-v2-factory "createMorphoMarketV1AdapterV2($V2)"
    [ -z "$SEND" ] || A=$(addr_of "$(view AdapterFactoryStub morpho-market-v1-adapter-v2-factory "morphoMarketV1AdapterV2($V2)")")
  fi
  echo "adapter: ${A:-(created by the transaction above)}"
  # The setup as one vault.multicall: the owner's setters, then each curator
  # change as submit(data) and data (timelocks are 0 on a new vault; with a
  # timelock above 0 the change is left for the app's Curate page).
  CALLS=""
  add() { CALLS="${CALLS:+$CALLS, }$1"; echo "  + $2"; }
  timelocked() {
    t=$(nth "$(vv "timelock($(printf '%s' "$1" | cut -c1-10))")" 1)
    if [ "${t:-0}" = 0 ]; then add "$(cast calldata 'submit(bytes)' "$1")" "submit: $2"; add "$1" "$2"
    else echo "  $2: timelock $t s; submit and execute it from the Curate page"; fi
  }
  vv "name()" | grep -qF "\"$V2_NAME\"" || add "$(cast calldata 'setName(string)' "$V2_NAME")" "setName(\"$V2_NAME\")"
  vv "symbol()" | grep -qF "\"$V2_SYMBOL\"" || add "$(cast calldata 'setSymbol(string)' "$V2_SYMBOL")" "setSymbol(\"$V2_SYMBOL\")"
  same "$(addr_of "$(vv "curator()")")" "$ME" || add "$(cast calldata 'setCurator(address)' "$ME")" "setCurator(deployer)"
  vv "isAllocator($ME)" | grep -q true || timelocked "$(cast calldata 'setIsAllocator(address,bool)' "$ME" true)" "setIsAllocator(deployer, true)"
  [ "$(nth "$(vv "maxRate()")" 1)" = "$V2_MAX_RATE" ] || add "$(cast calldata 'setMaxRate(uint256)' $V2_MAX_RATE)" "setMaxRate($V2_MAX_RATE) (200% a year, the most: interest reaches the share price)"
  if [ -n "$A" ]; then
    vv "isAdapter($A)" | grep -q true || timelocked "$(cast calldata 'addAdapter(address)' "$A")" "addAdapter($A)"
    CAP=$(wei "$V2_CAP_TUSD")
    # The three ids MorphoMarketV1AdapterV2.ids returns for the market, as the app's idData.
    for k in adapter collateral market; do
      case $k in
        adapter) d=$(cast abi-encode 'f(string,address)' this "$A") ;;
        collateral) d=$(cast abi-encode 'f(string,address)' collateralToken $STRK_EVM) ;;
        market) d=$(cast abi-encode 'f(string,address,(address,address,address,address,uint256))' this/marketParams "$A" "$PARAMS") ;;
      esac
      id=$(cast keccak "$d")
      lt "$(nth "$(vv "absoluteCap($id)")" 1)" "$CAP" && timelocked "$(cast calldata 'increaseAbsoluteCap(bytes,uint256)' "$d" "$CAP")" "increaseAbsoluteCap($k, $V2_CAP_TUSD tUSD)"
      lt "$(nth "$(vv "relativeCap($id)")" 1)" $WAD && timelocked "$(cast calldata 'increaseRelativeCap(bytes,uint256)' "$d" $WAD)" "increaseRelativeCap($k, 1e18)"
      [ $k != market ] || MARKET_CAP_ID=$id
    done
  fi
  if [ -n "$CALLS" ]; then
    send_at_as "$ACCOUNT" VaultV2Stub "$V2_SN" "multicall([$CALLS])" "the setup needs the vault and adapter created above"
  else
    echo "set up: name, symbol, curator, allocator, adapter, caps, max rate"
  fi
  VD=$(wei "$V2_DEPOSIT_TUSD")
  if [ "$(nth "$(vv "balanceOf($ME)")" 1)" != 0 ]; then
    echo "the account holds vault shares: deposit done"
  else
    mint_tusd "$ME" "$VD"
    approve_tusd "$ACCOUNT" "$ME" "$V2" "$VD"
    vsend "deposit($VD, $ME)" "the deposit needs the approve above"
  fi
  if [ -n "$A" ]; then
    CALLS=""
    if [ "$(nth "$(vv "allocation($MARKET_CAP_ID)")" 1)" = 0 ]; then
      add "$(cast calldata 'allocate(address,bytes,uint256)' "$A" "$MPDATA" "$(wei "$V2_ALLOCATE_TUSD")")" "allocate(adapter, tUSD / STRK market, $V2_ALLOCATE_TUSD tUSD)"
    else echo "allocated to the market: $(tok "$(nth "$(vv "allocation($MARKET_CAP_ID)")" 1)") tUSD"; fi
    same "$(addr_of "$(vv "liquidityAdapter()")")" "$A" || add "$(cast calldata 'setLiquidityAdapterAndData(address,bytes)' "$A" "$MPDATA")" "setLiquidityAdapterAndData(adapter, tUSD / STRK market)"
    [ -z "$CALLS" ] || vsend "multicall([$CALLS])" "allocate needs the setup and the deposit above"
  fi
  if [ -n "$SEND" ]; then
    echo "vault: total assets $(tok "$(nth "$(vv "totalAssets()")" 1)") tUSD, in the market $(tok "$(nth "$(vv "allocation($MARKET_CAP_ID)")" 1)"), idle $(tok "$(nth "$(view TestUsd test-usd "balanceOf($V2)")" 1)")"
    echo "market now: $(market)"
  fi
fi
section_end "tUSD only (minted)"
fi

# ---------------------------------------------------------------- eas
if on eas; then
section eas "EAS: 4 schemas and their names, build attestations of the deployment record, 8 attestations (one revoked, one expiring, one referencing another), a timestamp"
EAS_SN=$(st eas address)
[ -n "$EAS_SN" ] && [ -n "$(st eas-schema-registry address)" ] || { echo "no eas or eas-schema-registry in $STATE"; exit 3; }
EAS_FROM=$(st eas deploy_block)
T_ATTESTED=$(cast keccak "Attested(address,address,bytes32,bytes32)")
T_REVOKED=$(cast keccak "Revoked(address,address,bytes32,bytes32)")
# SchemaRegistry's UID: keccak256(abi.encodePacked(schema, resolver, revocable)); no resolver, revocable.
schema_uid() { cast keccak "$(cast abi-encode --packed 'f(string,address,bool)' "$1" $ZERO true)"; }
[ "$(schema_uid "$S_NAME")" = $S_NAME_UID ] || { echo "the naming schema's UID is $(schema_uid "$S_NAME"), not EAS's $S_NAME_UID: stopping"; exit 1; }
for s in "$S_NAME" "$S_SCORE" "$S_HUMAN" "$S_BUILD"; do
  u=$(schema_uid "$s")
  if same "$(b32_of "$(view SchemaRegistryStub eas-schema-registry "getSchema($u)")")" "$u"; then echo "schema \"$s\": registered ($u)"
  else echo "schema \"$s\": register ($u)"; send SchemaRegistryStub eas-schema-registry "register(\"$s\", $ZERO, true)"; fi
done
U_NAME=$S_NAME_UID; U_SCORE=$(schema_uid "$S_SCORE"); U_HUMAN=$(schema_uid "$S_HUMAN"); U_BUILD=$(schema_uid "$S_BUILD")
# An attestation is identified by (recipient, attester, schema), the Attested
# log's topics, and its place among the run's attestations with the same
# three: the k-th is done when the chain has k such logs.
SEEN=$(mktemp -t hd-seed-eas)
LAST_UID=$Z32
uids_of() { evm_logs "$EAS_SN" "$EAS_FROM" "$1" "$(pad32 "$2")" "$(pad32 "$3")" "$4" | awk '{print substr($4, 1, 66)}'; }
attest_once() {
  what=$1; who=$2; who_evm=$3; sch=$4; to=$5; exp=$6; ref=$7; data=$8
  key="$to $who_evm $sch"; echo "$key" >> "$SEEN"; k=$(grep -c "^$key\$" "$SEEN")
  LAST_UID=$(uids_of "$T_ATTESTED" "$to" "$who_evm" "$sch" | sed -n "${k}p")
  if [ -n "$LAST_UID" ]; then echo "$what: attested ($LAST_UID)"; return; fi
  echo "$what"
  why="it needs the schemas registered above"; [ "$ref" = "$Z32" ] || why="it references an attestation of this run"
  send_as "$who" EasStub eas "attest(($sch, ($to, $exp, true, $ref, $data, 0)))" "$why"
  [ -z "$SEND" ] || LAST_UID=$(uids_of "$T_ATTESTED" "$to" "$who_evm" "$sch" | sed -n "${k}p")
  [ -n "$LAST_UID" ] || LAST_UID=$Z32
}
# Build attestations: one per contract in the deployment record, recipient
# the contract, first, so the demo attestations below are the most recent.
# commitHash: the hyperdrive commit of the contract's latest registry
# attestation (left-aligned, as bytes20 in a bytes32; for a build from a
# modified tree, its base commit), zero when it has none.
BUILDS=$(python3 - "$STATE" "$REPO" <<'EOF'
import json, sys
d = json.load(open(sys.argv[1]))["contracts"]
for slug, c in sorted(d.items(), key=lambda kv: (kv[1].get("deploy_block", 0), kv[0])):
    # A build from a modified tree records "<commit>-dirty": its base commit.
    commit = next((a["hyperdrive_commit"] for a in reversed(c.get("attestations") or []) if a.get("hyperdrive_commit")), "").split("-")[0]
    print(slug, c["evm_address"], "0x" + commit.ljust(64, "0"), "0x%064x" % int(c["class_hash"], 16))
EOF
)
done_b=$(evm_logs "$EAS_SN" "$EAS_FROM" "$T_ATTESTED" - "$(pad32 "$ME")" "$U_BUILD" | awk '{print $1}')
TODO_B=""; nb=0; nt=0
while read -r slug evm commit cls <&3; do
  nt=$((nt + 1))
  if printf '%s\n' "$done_b" | grep -qi "^$(pad32 "$evm")\$"; then continue; fi
  nb=$((nb + 1))
  TODO_B="$TODO_B${TODO_B:+, }($evm, 0, true, $Z32, $(cast abi-encode 'f(string,string,bytes32,bytes32)' "$slug" "$REPO" "$commit" "$cls"), 0)"
  if [ $((nb % BUILD_BATCH)) = 0 ]; then
    echo "build attestations: multiAttest of $BUILD_BATCH"; send EasStub eas "multiAttest([($U_BUILD, [$TODO_B])])" "it needs the schemas registered above"; TODO_B=""
  fi
done 3<<EOF
$BUILDS
EOF
if [ -n "$TODO_B" ]; then echo "build attestations: multiAttest of $((nb % BUILD_BATCH))"; send EasStub eas "multiAttest([($U_BUILD, [$TODO_B])])" "it needs the schemas registered above"; fi
echo "build attestations: $((nt - nb)) of $nt contracts were attested before this run"
# Schema names (recipient 0, as the app's "Name this schema").
for pair in "$U_NAME|Name a schema" "$U_SCORE|Score with comment" "$U_HUMAN|Is human" "$U_BUILD|hyperdrive build"; do
  u=${pair%%|*}; n=${pair#*|}
  attest_once "name $u: \"$n\"" "$ACCOUNT" "$ME" "$U_NAME" "$ZERO" 0 "$Z32" "$(cast abi-encode 'f(bytes32,string)' "$u" "$n")"
done
# The demo attestations. Without --voter / --buyer the deployer stands in.
set -- $VOTERS
V1=${1:-}; V2A=${2:-$V1}
R_V1=$ME; [ -z "$V1" ] || R_V1=$(evm_of "$(acct_sn "$V1")")
R_V2=$R_V1; [ -z "${2:-}" ] || R_V2=$(evm_of "$(acct_sn "$2")")
R_B=${BUYER_EVM:-$ME}
A_V1=${V1:-$ACCOUNT}; E_V1=$R_V1; [ -n "$V1" ] || E_V1=$ME
A_V2=${V2A:-$ACCOUNT}; E_V2=$R_V2; [ -n "$V2A" ] || E_V2=$ME
score() { cast abi-encode 'f(uint256,string)' "$1" "$2"; }
human=$(cast abi-encode 'f(bool)' true)
NOW=$(date +%s)
attest_once "isHuman: deployer -> ${V1:-deployer}" "$ACCOUNT" "$ME" "$U_HUMAN" "$R_V1" 0 "$Z32" "$human"
attest_once "isHuman: deployer -> ${2:-${V1:-deployer}}" "$ACCOUNT" "$ME" "$U_HUMAN" "$R_V2" 0 "$Z32" "$human"
attest_once "isHuman: deployer -> ${BUYER:-deployer}, expires in $EXPIRE_SECONDS s" "$ACCOUNT" "$ME" "$U_HUMAN" "$R_B" $((NOW + EXPIRE_SECONDS)) "$Z32" "$human"
attest_once "score 88: deployer -> ${V1:-deployer}" "$ACCOUNT" "$ME" "$U_SCORE" "$R_V1" 0 "$Z32" "$(score 88 "Voted on both governance proposals, with a written reason each time.")"
attest_once "score 75: deployer -> ${BUYER:-deployer}" "$ACCOUNT" "$ME" "$U_SCORE" "$R_B" 0 "$Z32" "$(score 75 "Bought hyperdrive-registry.eth for tUSD through Seaport fulfillBasicOrder.")"
attest_once "score 95: ${V1:-deployer} -> deployer" "$A_V1" "$E_V1" "$U_SCORE" "$ME" 0 "$Z32" "$(score 95 "Deployed $nt Ethereum contracts to Starknet Sepolia, each class rebuilt and checked against revm.")"
REF=$LAST_UID
attest_once "score 90: ${V2A:-deployer} -> deployer, refUID the score above" "$A_V2" "$E_V2" "$U_SCORE" "$ME" 0 "$REF" "$(score 90 "Seconding the review it references: Vault V2 deposit and allocation worked from a Starknet account.")"
attest_once "score 60: deployer -> ${2:-${V1:-deployer}} (revoked below)" "$ACCOUNT" "$ME" "$U_SCORE" "$R_V2" 0 "$Z32" "$(score 60 "Provisional, before the proposal 2 vote closes.")"
REVOKE=$LAST_UID
if [ "$REVOKE" = "$Z32" ]; then
  echo "revoke: (needs the attestation above)"
  send EasStub eas "revoke(($U_SCORE, ($REVOKE, 0)))" "it revokes an attestation of this run"
elif uids_of "$T_REVOKED" "$R_V2" "$ME" "$U_SCORE" | grep -qi "^$REVOKE\$"; then
  echo "revoked $REVOKE"
else
  echo "revoke $REVOKE"; send EasStub eas "revoke(($U_SCORE, ($REVOKE, 0)))"
fi
rm -f "$SEEN"
TS=$(cast keccak hyperdrive)
t=$(nth "$(view EasStub eas "getTimestamp($TS)")" 1)
if [ "${t:-0}" != 0 ]; then echo "timestamp of keccak256(\"hyperdrive\") $TS: $t"
else echo "timestamp keccak256(\"hyperdrive\") $TS"; send EasStub eas "timestamp($TS)"; fi
if [ -n "$SEND" ]; then
  echo "Attested logs: $(evm_logs "$EAS_SN" "$EAS_FROM" "$T_ATTESTED" | wc -l | tr -d ' '), Revoked: $(evm_logs "$EAS_SN" "$EAS_FROM" "$T_REVOKED" | wc -l | tr -d ' ')"
fi
section_end ""
fi

say "STRK per section"
printf '%s\n' "$SUMMARY" | python3 -c "import sys
t=0
for l in sys.stdin:
    l=l.strip()
    if not l: continue
    s,d,n=l.split('|',2); t+=int(d)
    print(f'{s:<10} {int(d)/1e18:>14,.4f} STRK  {n}')
print(f'{\"total\":<10} {t/1e18:>14,.4f} STRK')"
[ -n "$SEND" ] && echo "(--send: every account's STRK balance before and after, so value moved into positions counts)" || echo "(dry run: fee estimates of the transactions that could be simulated before the ones they depend on)"

