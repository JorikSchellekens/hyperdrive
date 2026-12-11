#!/bin/sh
# Fees and ownership of the registry's Sepolia deployments to governance,
# and governance timings for a live network.
#
# Every fee the deployed apps can generate goes to the GovTimelock
# (gov-timelock), and every owner role the deployer still holds moves to
# it, except the ones listed under KEPT below. The current HyperGovernor
# then gets realistic timings by its own proposal (OpenZeppelin
# GovernorSettings and TimelockController.updateDelay), so the governor,
# timelock, vSTRK votes, treasury and streams stay where they are.
#
# PHASE 1  direct transactions by the deployer (what it still owns):
#   MetaMorpho     setFeeRecipient, setSkimRecipient (timelock),
#                  setIsAllocator(deployer) (queues and reallocation stay
#                  operational), then transferOwnership (Ownable2Step: the
#                  timelock accepts in phase 2)
#   ENS            ETHRegistrarController, BaseRegistrar, NameWrapper,
#                  ReverseRegistrar: transferOwnership; ENSRegistry and the
#                  old ENSRegistry: setOwner(root node)
#   LayerZero      EndpointV2 transferOwnership; the Stargate pool
#                  transferOwnership (it is not an OApp: no delegate to move)
#   Chainlink      CCIP Router and the OCR2 aggregator transferOwnership
#                  (ConfirmedOwner: the timelock accepts in phase 2)
#   VaultV2        the demo vault seed-sepolia.sh creates (createVaultV2($deployer,
#                  tUSD, keccak256("hyperdrive seed vault v2"))), when it
#                  exists: curator submits fee recipient = timelock, then
#                  curator and owner = timelock
# PHASE 2  one proposal on the current governor (its timings, read on chain):
#   Morpho Blue setFeeRecipient(timelock); PoolManager
#   setProtocolFeeController(timelock); acceptOwnership on MetaMorpho, the
#   CCIP Router and the aggregator; then HyperGovernor setVotingDelay(1 day),
#   setVotingPeriod(5 days) and GovTimelock updateDelay(2 days), last.
#   Each action is included only while it is not done on chain.
# PHASE 3  the ETHRegistrarController's rent: withdraw() (anyone may call
#   it) pays its balance to its owner, the timelock; then every fee path is
#   read back and printed.
#
# Fee RATES stay as they are (all 0 today). Turning them on is a separate
# proposal, run only when the owner decides:
#   --rates --morpho-fee 0.10 --v4-fee-pips 1000    Morpho Blue setFee on the
#        tUSD / STRK market (fraction of interest, at most 0.25) and the v4
#        pool's protocol fee (pips of the swap amount per direction, at most 1000)
#   --collect                                       PoolManager
#        collectProtocolFees(timelock, currency, 0) for each currency with fees
#
# KEPT by the deployer (no fee flows through them; see README.md):
#   HdRegistry admin (no transfer function), the attestations owner (a
#   native Cairo contract the timelock cannot call without an adapter),
#   tUSD and its faucet (a test token with no value; the owner mints).
#
# DRY RUN BY DEFAULT: every read runs; every transaction is simulated with
# its fee estimated (one that needs an earlier one says so); nothing is sent
# and nothing waits. --send sends. Each step is skipped when the chain shows
# it done, so the script can be run again after a failure or a wait.
#
#   registry/governance/handover-sepolia.sh                                   # dry run
#   registry/governance/handover-sepolia.sh --account test --voter v1 --send
#
# Waits are wall-clock on a public network: the current governor's voting
# delay, voting period and timelock delay (60 + 300 + 60 s on Sepolia
# before this runs). A wait longer than MAX_WAIT seconds (default 1800)
# stops the run with the time to run it again. On a devnet (--network
# http://127.0.0.1...) waits move the devnet clock (devnet_increaseTime;
# WARP=0 waits in wall-clock time as on a public network).
#
# A devnet fork of Sepolia (pass a copy of the state: --send records the
# catalog `after` lines it completed in the state file):
#
#   ~/.hyperdrive/bin/starknet-devnet --seed 0 --port 5090 --fork-network https://starknet-sepolia.drpc.org
#   cp registry/state/sepolia.json /tmp/fork.json
#   registry/governance/handover-sepolia.sh --network http://127.0.0.1:5090/rpc --state /tmp/fork.json \
#     --account test --voter devnet:1 --voter devnet:2 --send
#
# PREREQUISITES: `cargo build -p hyperdrive`, python3 3.11+, Foundry's
# `cast`. --account: the deployer (sncast account `test`), the owner of
# what phase 1 moves. --voter NAME (repeatable): accounts that lock
# VOTER_STRK (10) STRK into vSTRK and vote For. The deployer locks enough
# STRK for 5% of the vSTRK supply (quorum is 4%); the STRK stays its own as
# vSTRK. The script never creates accounts or reads keys.
set -e
ACCOUNT=test
NET=sepolia
SEND=""
STATE=""
VOTERS=""
MODE=handover
MORPHO_FEE=""
V4_FEE_PIPS=""
while [ $# -gt 0 ]; do
  case "$1" in
    --send) SEND=1 ;;
    --dry-run) SEND="" ;;
    --account) ACCOUNT=$2; shift ;;
    --voter) VOTERS="$VOTERS $2"; shift ;;
    --network) NET=$2; shift ;;
    --state) STATE=$2; shift ;;
    --rates) MODE=rates ;;
    --collect) MODE=collect ;;
    --morpho-fee) MORPHO_FEE=$2; shift ;;
    --v4-fee-pips) V4_FEE_PIPS=$2; shift ;;
    -h|--help) sed -n '2,78p' "$0"; exit 0 ;;
    *) echo "unknown option $1"; exit 2 ;;
  esac
  shift
done
if [ "$MODE" = rates ] && [ -z "$MORPHO_FEE$V4_FEE_PIPS" ]; then
  echo "--rates needs --morpho-fee FRACTION and/or --v4-fee-pips PIPS"; exit 2
fi
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
REG="$ROOT/registry"
HD=${HD:-"$ROOT/target/debug/hyperdrive"}
ABI="$REG/governance/src/IOwners.sol"
[ -x "$HD" ] || { echo "missing $HD: cargo build -p hyperdrive"; exit 3; }
command -v cast >/dev/null || { echo "needs Foundry's cast (ABI encoding, keccak): https://getfoundry.sh"; exit 3; }

# ---------------------------------------------------------------- parameters
# Governance timings after the handover (seconds; vSTRK's clock is the block
# timestamp). Justification: README.md, "Timings".
NEW_VOTING_DELAY=86400        # 1 day
NEW_VOTING_PERIOD=432000      # 5 days
NEW_TIMELOCK_DELAY=172800     # 2 days
VOTER_STRK=${VOTER_STRK:-10}
MAX_WAIT=${MAX_WAIT:-1800}
MARGIN=20                     # seconds past a chain deadline before acting
LLTV_MARKET=770000000000000000
STRK=0x04718f5a0fc34cc1af16a1cdee98ffb20c31f5cd61d6ab07201858f4287c938d
STRK_EVM=0xEe98Ffb20C31f5cD61d6AB07201858F4287C938d
VSTRK=0x035c332b8de00874e702b4831c84b22281fb3246f714475496d74e644f35d492
ZERO=0x0000000000000000000000000000000000000000
ROOT_NODE=0x0000000000000000000000000000000000000000000000000000000000000000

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
case "$NET" in
  http*)
    if [ -z "$HD_NETWORKS_FILE" ]; then
      HD_NETWORKS_FILE=$(mktemp -t hd-handover-networks)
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
rpc() {
  python3 - "$RPC" "$1" "$2" <<'EOF'
import json, sys, time, urllib.request
rpc, method, params = sys.argv[1], sys.argv[2], json.loads(sys.argv[3])
req = {"jsonrpc": "2.0", "id": 1, "method": method, "params": params}
for attempt in range(6):
    try:
        r = json.load(urllib.request.urlopen(urllib.request.Request(rpc, json.dumps(req).encode(), {"content-type": "application/json", "user-agent": "hyperdrive"}), timeout=120))
        if "error" not in r: break
    except OSError as e:
        r = {"error": str(e)}
    time.sleep(5)
if "error" in r: sys.exit(f"{method}: {r['error']}")
print(json.dumps(r["result"]))
EOF
}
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
# snc CONTRACT ENTRY ARGS...: a native Starknet view, felts in decimal.
snc() {
  python3 - "$RPC" "$@" <<'EOF2'
import json, subprocess, sys, time, urllib.request
rpc, to, entry, args = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4:]
sel = int(subprocess.check_output(["cast", "keccak", entry]).decode().strip(), 16) & ((1 << 250) - 1)
req = {"jsonrpc": "2.0", "id": 1, "method": "starknet_call", "params": {"request": {"contract_address": to, "entry_point_selector": hex(sel),
       "calldata": [hex(int(a, 0)) for a in args]}, "block_id": "latest"}}
for attempt in range(6):
    try:
        r = json.load(urllib.request.urlopen(urllib.request.Request(rpc, json.dumps(req).encode(), {"content-type": "application/json", "user-agent": "hyperdrive"}), timeout=120))
    except OSError as e:
        r = {"error": str(e)}
    if "error" not in r or not any(w in json.dumps(r["error"]) for w in ("forking origin", "imed out", "imeout", "onnection")):
        break
    time.sleep(5)
if "error" in r: sys.exit(f"starknet_call {entry}: {r['error']}")
print(" ".join(str(int(x, 16)) for x in r["result"]))
EOF2
}
u256() { set -- $1; python3 -c "import sys;print(int(sys.argv[1]) + (int(sys.argv[2]) << 128))" "$1" "$2"; }
strk_of() { u256 "$(snc $STRK balance_of "$1")"; }
tok() { python3 -c "import sys;print(f'{int(sys.argv[1]) / 1e18:,.4f}')" "$1"; }
wei() { python3 -c "import sys;from decimal import Decimal;print(int(Decimal(sys.argv[1]) * 10**18))" "$1"; }
py() { python3 -c "import sys;a=[int(x) for x in sys.argv[2:]];print($1)" "$@"; }
lt() { python3 -c "import sys;sys.exit(0 if int(sys.argv[1] or 0) < int(sys.argv[2]) else 1)" "$1" "$2"; }
lc() { printf '%s' "$1" | tr 'A-F' 'a-f'; }
same() { [ "$(lc "$1")" = "$(lc "$2")" ]; }
chain_now() { rpc starknet_getBlockWithTxHashes '{"block_id":"latest"}' | python3 -c "import json,sys;print(json.load(sys.stdin)['timestamp'])"; }

# view STUB SLUG "sig(args)": the decoded return line of `hyperdrive call`.
view() {
  for _ in 1 2 3 4 5 6 7 8; do
    o=$("$HD" call "$ABI" -c "$1" --at "$(st "$2" address)" --network "$NET" "$3" 2>&1) || true
    case "$o" in *ommunication*|*"forking origin"*|*"read from state"*|*imed?out*|*imeout*|*onnection*|*"error sending request"*) sleep 10 ;; *) break ;; esac
  done
  printf '%s\n' "$o" | tail -1
}
ret() { printf '%s\n' "$1" | sed -n 's/.*->//p'; }
nth() { ret "$1" | python3 -c "import re,sys;v=re.findall(r'-?\d+', re.sub(r'0x[0-9a-fA-F]*', ' ', sys.stdin.read()));i=int(sys.argv[1]);print(v[i-1] if len(v)>=i else '')" "$2"; }
# The first address of a view line; address(0) reads as ZERO.
addr_of() { r=$(ret "$1"); case "$r" in *"address(0)"*) echo $ZERO ;; *) printf '%s\n' "$r" | grep -io '0x[0-9a-f]\{40\}' | head -1 ;; esac; }
# The n-th address of a view line (address(0) counts).
addr_n() { ret "$1" | python3 -c "import re,sys;v=re.findall(r'address\(0\)|0x[0-9a-fA-F]{40}', sys.stdin.read());i=int(sys.argv[1]);x=v[i-1] if len(v)>=i else '';print('0x'+'0'*40 if x=='address(0)' else x)" "$2"; }

LOG=$(mktemp -t hd-handover-log)
trap 'rm -f "$LOG"' EXIT
DRY=--dry-run; [ -z "$SEND" ] || DRY=""
run() {
  what=$1; shift
  o=$(mktemp -t hd-handover-out)
  for _ in 1 2 3 4; do
    if "$@" >"$o" 2>&1; then rc=0; else rc=$?; fi
    [ "$rc" != 0 ] && grep -q "nothing sent" "$o" && grep -qE "ommunication|forking origin|read from state|imed out|imeout|error sending request" "$o" || break
    cat "$o"; echo "  (RPC error; trying again in 10 s)"; sleep 10
  done
  grep -v '^  account ' "$o" || true
  cat "$o" >> "$LOG"; rm -f "$o"
  if [ "$rc" != 0 ] && [ -z "$SEND" ]; then echo "  (not simulated: $what)"; return 0; fi
  return "$rc"
}
send_as() { run "${5:-it needs an earlier transaction of this run}" "$HD" invoke "$ABI" -c "$2" --at "$(st "$3" address)" --network "$NET" --account "$1" $DRY "$4"; }
send() { send_as "$ACCOUNT" "$@"; }
native_as() { a=$1; shift; run "it needs an earlier transaction of this run" "$HD" starknet-invoke "$@" --network "$NET" --account "$a" $DRY; }
retry_as() {
  i=0
  until send_as "$@"; do
    i=$((i + 1)); [ "$i" -lt 12 ] || { echo "gave up after $i attempts"; exit 1; }
    echo "  not yet; retry in 15 s"; sleep 15; tick
  done
}
retry() { retry_as "$ACCOUNT" "$@"; }
tick() {
  [ -n "$LOCAL" ] || return 0
  rpc devnet_createBlock '{}' >/dev/null
}
# wait_until T WHAT: until the chain clock passes T + MARGIN. A public
# network sleeps (stopping when the wait exceeds MAX_WAIT); a devnet moves
# its clock forward.
wait_until() {
  [ -n "$SEND" ] || { echo "  (dry run: would wait for the $2 until $(date -u -r "$1" 2>/dev/null || echo "$1") + ${MARGIN} s)"; return 0; }
  if [ -n "$LOCAL" ] && [ "${WARP:-1}" = 1 ]; then
    t=$(( $1 + MARGIN - $(chain_now) ))
    if [ "$t" -gt 0 ]; then echo "  devnet: clock +$t s ($2)"; rpc devnet_increaseTime "{\"time\":$t}" >/dev/null; fi
    tick; return 0
  fi
  t=$(( $1 + MARGIN - $(date +%s) ))
  if [ "$t" -gt "$MAX_WAIT" ]; then
    echo "  the $2 ends at $(date -u -r "$1" 2>/dev/null || echo "$1") ($t s from now, more than MAX_WAIT $MAX_WAIT s): run this again after it"
    exit 0
  fi
  if [ "$t" -gt 0 ]; then echo "  waiting $t s ($2)"; sleep "$t"; fi
  tick
}

ME_SN=$(acct_sn "$ACCOUNT")
ME=$(evm_of "$ME_SN")
ALL_SN="$ME_SN"
for v in $VOTERS; do ALL_SN="$ALL_SN $(acct_sn "$v")"; done
# STRK plus vSTRK of every account: what fees took (a lock moves STRK into vSTRK).
strk_all() { s=0; for a in $ALL_SN; do s=$(py "a[0]+a[1]+a[2]" "$s" "$(strk_of "$a")" "$(u256 "$(snc $VSTRK balance_of "$a")")"); done; echo "$s"; }
SUMMARY=""
section() { SECTION=$1; say "$2"; L0=$(wc -l < "$LOG"); [ -z "$SEND" ] || B0=$(strk_all); T0=$(date +%s); }
section_end() {
  dt=$(( $(date +%s) - T0 ))
  if [ -n "$SEND" ]; then
    d=$(py "a[0]-a[1]" "$B0" "$(strk_all)")
    echo "  [$SECTION] STRK spent in fees, all accounts (STRK + vSTRK before - after): $(tok "$d")${1:+ ($1)}; $dt s"
  else
    d=$(tail -n +"$((L0 + 1))" "$LOG" | python3 -c "import re,sys;print(int(sum(float(m) for m in re.findall(r'estimated (?:fee )?([0-9.]+) STRK', sys.stdin.read()))*1e18))")
    echo "  [$SECTION] estimated fees of the simulated transactions: $(tok "$d") STRK${1:+ (plus $1)}"
  fi
  SUMMARY="$SUMMARY
$SECTION|$d|$dt|$1"
}
# Records a catalog `after` line of SLUG as done in the state (hdreg then
# does not send it again; the deployer no longer could).
record_wired() {
  [ -n "$SEND" ] || return 0
  python3 - "$STATE" "$1" "$2" <<'EOF'
import json, sys
p, slug, line = sys.argv[1:]
s = json.load(open(p))
d = s["contracts"].get(slug)
if d is not None and line not in d.setdefault("wired", []):
    d["wired"].append(line)
    json.dump(s, open(p, "w"), indent=2); open(p, "a").write("\n")
EOF
}

TL_SN=$(st gov-timelock address)
TL=$(st gov-timelock evm_address)
GOV_EVM=$(st hyper-governor evm_address)
[ -n "$TL" ] && [ -n "$GOV_EVM" ] || { echo "gov-timelock and hyper-governor are not in $STATE: registry/governance/sepolia.sh first"; exit 3; }
MORPHO_EVM=$(st morpho-blue evm_address)
PM_EVM=$(st uniswap-v4-pool-manager evm_address)
MM_EVM=$(st metamorpho-steakhouse-usdc evm_address)
CCIP_EVM=$(st chainlink-ccip-router evm_address)
AGG_EVM=$(st chainlink-eth-usd-aggregator evm_address)
TUSD_EVM=$(st test-usd evm_address)
V2_SALT=$(cast keccak "hyperdrive seed vault v2")  # the salt registry/launch/seed-sepolia.sh creates the demo vault with
ORACLE_EVM=$(st pragma-strk-usd evm_address)
IRM_EVM=$(st morpho-adaptive-curve-irm evm_address)
PARAMS="($TUSD_EVM, $STRK_EVM, $ORACLE_EVM, $IRM_EVM, $LLTV_MARKET)"
MID=$(cast keccak "$(cast abi-encode 'p(address,address,address,address,uint256)' "$TUSD_EVM" $STRK_EVM "$ORACLE_EVM" "$IRM_EVM" $LLTV_MARKET)")
POOL_KEY="($ZERO, $TUSD_EVM, 3000, 60, $ZERO)"

if [ -n "$SEND" ]; then mode=sending; else mode="dry run"; fi
echo "network $NET (rpc $RPC); deployments $STATE; $mode; $MODE"
echo "deployer $ACCOUNT: $ME_SN (msg.sender $ME), $(tok "$(strk_of "$ME_SN")") STRK"
for v in $VOTERS; do a=$(acct_sn "$v"); echo "voter $v: $a, $(tok "$(strk_of "$a")") STRK"; done
VD=$(nth "$(view GovernorStub hyper-governor "votingDelay()")" 1)
VP=$(nth "$(view GovernorStub hyper-governor "votingPeriod()")" 1)
TD=$(nth "$(view TimelockStub gov-timelock "getMinDelay()")" 1)
echo "governor $GOV_EVM: voting delay $VD s, voting period $VP s; timelock $TL ($TL_SN): delay $TD s"

# ---------------------------------------------------------------- reads
# owner_of STUB SLUG [GETTER]: the address a getter returns.
owner_of() { addr_of "$(view "$1" "$2" "${3:-owner()}")"; }
who() {
  if same "$1" "$TL"; then echo "timelock"; elif same "$1" "$ME"; then echo "deployer"; elif same "$1" $ZERO; then echo "none (0)"; else echo "$1"; fi
}
VAULT2=""
vault2() {
  [ -n "$(st morpho-vault-v2-factory address)" ] || return 0
  v=$(addr_of "$(view VaultV2FactoryStub morpho-vault-v2-factory "vaultV2($ME, $TUSD_EVM, $V2_SALT)")")
  same "$v" $ZERO || VAULT2=$v
}
vault2
# VaultV2 is not a state slug: read it at its Starknet address, which the
# hyperdrive registry resolves from its EVM address (resolve_with, mode 3).
HD_REG=$(python3 -c "import json,sys;print(json.load(open(sys.argv[1])).get('hd_registry',''))" "$STATE")
VAULT2_SN=""
if [ -n "$VAULT2" ]; then
  r=$(snc "$HD_REG" resolve_with $(python3 -c "import sys;v=int(sys.argv[1],16);print(v & ((1<<128)-1), v >> 128)" "$VAULT2") 3)
  VAULT2_SN=$(python3 -c "import sys;print('0x%064x' % int(sys.argv[1]))" "${r%% *}")
fi
vview() { "$HD" call "$ABI" -c VaultV2Owner --at "$VAULT2_SN" --network "$NET" "$1" 2>&1 | tail -1; }
vsend() { run "it needs an earlier transaction of this run" "$HD" invoke "$ABI" -c VaultV2Owner --at "$VAULT2_SN" --network "$NET" --account "$ACCOUNT" $DRY "$1"; }

report() {
  say "fee paths and their controllers ($1)"
  row() { printf '  %-44s %s\n' "$1" "$2"; }
  row "Morpho Blue owner" "$(who "$(owner_of MorphoOwner morpho-blue)")"
  row "Morpho Blue feeRecipient" "$(who "$(owner_of MorphoOwner morpho-blue "feeRecipient()")")"
  row "Morpho Blue tUSD/STRK market fee (wad)" "$(nth "$(view MorphoOwner morpho-blue "market($MID)")" 6)"
  row "Morpho Blue timelock supply shares" "$(nth "$(view MorphoOwner morpho-blue "position($MID, $TL)")" 1)"
  row "PoolManager owner" "$(who "$(owner_of OwnedOwner uniswap-v4-pool-manager)")"
  row "PoolManager protocolFeeController" "$(who "$(owner_of OwnedOwner uniswap-v4-pool-manager "protocolFeeController()")")"
  row "PoolManager protocolFeesAccrued STRK / tUSD" "$(nth "$(view OwnedOwner uniswap-v4-pool-manager "protocolFeesAccrued($ZERO)")" 1) / $(nth "$(view OwnedOwner uniswap-v4-pool-manager "protocolFeesAccrued($TUSD_EVM)")" 1)"
  row "MetaMorpho owner / pendingOwner" "$(who "$(owner_of MetaMorphoOwner metamorpho-steakhouse-usdc)") / $(who "$(owner_of MetaMorphoOwner metamorpho-steakhouse-usdc "pendingOwner()")")"
  row "MetaMorpho curator / guardian" "$(who "$(owner_of MetaMorphoOwner metamorpho-steakhouse-usdc "curator()")") / $(who "$(owner_of MetaMorphoOwner metamorpho-steakhouse-usdc "guardian()")")"
  row "MetaMorpho fee (wad) / feeRecipient" "$(nth "$(view MetaMorphoOwner metamorpho-steakhouse-usdc "fee()")" 1) / $(who "$(owner_of MetaMorphoOwner metamorpho-steakhouse-usdc "feeRecipient()")")"
  row "MetaMorpho skimRecipient" "$(who "$(owner_of MetaMorphoOwner metamorpho-steakhouse-usdc "skimRecipient()")")"
  if [ -n "$VAULT2" ]; then
    row "VaultV2 $VAULT2 owner / curator" "$(who "$(addr_of "$(vview "owner()")")") / $(who "$(addr_of "$(vview "curator()")")")"
    row "VaultV2 performance / management fee recipient" "$(who "$(addr_of "$(vview "performanceFeeRecipient()")")") / $(who "$(addr_of "$(vview "managementFeeRecipient()")")")"
  else
    row "VaultV2 demo vault (deployer, tUSD, seed salt)" "not created"
  fi
  row "ENS ETHRegistrarController owner (rent)" "$(who "$(owner_of EnsControllerOwner ens-eth-registrar-controller)")"
  row "ENS ETHRegistrarController STRK balance" "$(tok "$(strk_of "$(st ens-eth-registrar-controller address)")")"
  row "ENS root (ENSRegistry / old ENSRegistry)" "$(who "$(owner_of EnsRegistryOwner ens-registry "owner($ROOT_NODE)")") / $(who "$(owner_of EnsRegistryOwner ens-registry-old "owner($ROOT_NODE)")")"
  row "ENS BaseRegistrar / NameWrapper / ReverseRegistrar" "$(who "$(owner_of OwnableOwner ens-base-registrar)") / $(who "$(owner_of OwnableOwner ens-name-wrapper)") / $(who "$(owner_of OwnableOwner ens-reverse-registrar)")"
  row "LayerZero EndpointV2 owner" "$(who "$(owner_of OwnableOwner layerzero-endpoint-v2)")"
  row "Stargate pool owner / treasurer" "$(who "$(owner_of OwnableOwner stargate-pool-usdc)") / $(who "$(addr_n "$(view StargateOwner stargate-pool-usdc "getAddressConfig()")" 3)")"
  row "CCIP Router / ETH-USD aggregator owner" "$(who "$(owner_of OwnableOwner chainlink-ccip-router)") / $(who "$(owner_of OwnableOwner chainlink-eth-usd-aggregator)")"
  row "tUSD / faucet owner (kept)" "$(who "$(owner_of OwnableOwner test-usd)") / $(who "$(owner_of OwnableOwner faucet-tusd)")"
  row "timelock STRK / tUSD" "$(tok "$(strk_of "$TL_SN")") / $(tok "$(nth "$(view Erc20Stub test-usd "balanceOf($TL)")" 1)")"
  row "governor voting delay / period; timelock delay" "$(nth "$(view GovernorStub hyper-governor "votingDelay()")" 1) / $(nth "$(view GovernorStub hyper-governor "votingPeriod()")" 1); $(nth "$(view TimelockStub gov-timelock "getMinDelay()")" 1) s"
}

# ---------------------------------------------------------------- proposals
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
vote() {
  if view GovernorStub hyper-governor "hasVoted($1, $3)" | grep -q true; then
    echo "$2 has voted"
  else
    echo "$2 votes For"
    retry_as "$2" GovernorStub hyper-governor "castVoteWithReason($1, 1, \"$4\")"
  fi
}
# run_proposal "ACTIONS" "DESCRIPTION" "REASON": propose, vote, queue and
# execute, resuming from the proposal's state.
run_proposal() {
  proposal_id "$1" "$2"
  echo "proposal $PID (state $S: none, 0 Pending, 1 Active, 4 Succeeded, 5 Queued, 7 Executed)"
  if [ "$S" = none ] || [ "$S" = 0 ] || [ "$S" = 1 ]; then
    for v in $VOTERS; do lock_for "$v" "$(wei "$VOTER_STRK")"; done
    supply=$(u256 "$(snc $VSTRK total_supply)"); mine=$(u256 "$(snc $VSTRK balance_of "$ME_SN")")
    need=$(py "max(2*10**18, -(-(-(-(a[0]-a[1])*125//2400))//10**18)*10**18)" "$supply" "$mine")
    echo "vSTRK supply $(tok "$supply"); deployer target $(tok "$need") (5% of the supply; quorum 4%)"
    lock_for "$ACCOUNT" "$need"
  fi
  while :; do
    if [ -z "$SEND" ]; then
      [ "$S" != none ] || send GovernorStub hyper-governor "propose($1, \"$PDESC\")" "propose needs the votes locked above"
      [ "$S" = 7 ] || echo "(dry run: proposal state ${S}; votes, queue and execute follow with --send)"
      return 0
    fi
    case "$S" in
      none)
        tick; sleep 2; tick
        retry GovernorStub hyper-governor "propose($1, \"$PDESC\")"
        echo "proposed: Pending for the voting delay"
        # The RPC can answer the next read from a block before the proposal
        # (GovernorNonexistentProposal): wait for it instead of proposing
        # again, which reverts GovernorUnexpectedProposalState.
        for _ in 1 2 3 4 5 6 7 8 9 10 11 12; do
          [ "$(state "$PID")" != none ] && break
          sleep 10
        done ;;
      0) wait_until "$(nth "$(view GovernorStub hyper-governor "proposalSnapshot($PID)")" 1)" "voting delay" ;;
      1)
        vote "$PID" "$ACCOUNT" "$ME" "$3"
        for v in $VOTERS; do vote "$PID" "$v" "$(evm_of "$(acct_sn "$v")")" "$3"; done
        wait_until "$(nth "$(view GovernorStub hyper-governor "proposalDeadline($PID)")" 1)" "voting period" ;;
      4) retry GovernorStub hyper-governor "queue($1, $PHASH)" ;;
      5)
        wait_until "$(nth "$(view GovernorStub hyper-governor "proposalEta($PID)")" 1)" "timelock delay"
        retry GovernorStub hyper-governor "execute($1, $PHASH)" ;;
      7) echo "proposal executed"; return 0 ;;
      *) echo "proposal state $S (2 Canceled, 3 Defeated, 6 Expired): stopping; a new run submits it again"; exit 1 ;;
    esac
    S=$(state "$PID")
    echo "  state: $S"
  done
}
# ACTIONS from lines "target|calldata|description".
actions() {
  python3 -c "import sys
rows=[l.split('|',2) for l in sys.stdin.read().splitlines() if l.strip()]
print('[%s], [%s], [%s]' % (', '.join(r[0] for r in rows), ', '.join('0' for r in rows), ', '.join(r[1] for r in rows)))"
}
listing() { awk -F'|' 'NF{printf "%d. %s\n", ++n, $3}'; }

report "before"

# ================================================================ handover
if [ "$MODE" = handover ]; then
section direct "Phase 1: direct transactions by the deployer"
# step LABEL CURRENT WANT STUB SLUG CALL: send CALL unless CURRENT is WANT.
step() {
  if same "$2" "$3"; then echo "$1: done ($(who "$2"))"
  elif ! same "$2" "$ME"; then echo "$1: held by $(who "$2"), not the deployer: skipped"
  else echo "$1: $(who "$2") -> timelock"; send "$4" "$5" "$6"
  fi
}
MM_OWNER=$(owner_of MetaMorphoOwner metamorpho-steakhouse-usdc)
if same "$MM_OWNER" "$ME"; then
  for r in feeRecipient skimRecipient; do
    cur=$(owner_of MetaMorphoOwner metamorpho-steakhouse-usdc "$r()")
    if same "$cur" "$TL"; then echo "MetaMorpho $r: timelock"
    else
      setter=$(printf 'set%s%s' "$(printf '%s' "$r" | cut -c1 | tr a-z A-Z)" "$(printf '%s' "$r" | cut -c2-)")
      echo "MetaMorpho $r: $(who "$cur") -> timelock"; send MetaMorphoOwner metamorpho-steakhouse-usdc "$setter($TL)"
    fi
  done
  # The deployer stays an allocator (supply and withdraw queues,
  # reallocation among the markets governance caps): no say over fees or
  # roles, revocable by the timelock (setIsAllocator).
  if view MetaMorphoOwner metamorpho-steakhouse-usdc "isAllocator($ME)" | grep -q true; then echo "MetaMorpho allocator: deployer"
  else echo "MetaMorpho: setIsAllocator(deployer, true) (allocation stays operational)"; send MetaMorphoOwner metamorpho-steakhouse-usdc "setIsAllocator($ME, true)"; fi
  if same "$(owner_of MetaMorphoOwner metamorpho-steakhouse-usdc "pendingOwner()")" "$TL"; then echo "MetaMorpho pendingOwner: timelock (accepted in phase 2)"
  else echo "MetaMorpho: transferOwnership(timelock), accepted in phase 2"; send MetaMorphoOwner metamorpho-steakhouse-usdc "transferOwnership($TL)"; fi
else
  echo "MetaMorpho owner: $(who "$MM_OWNER")"
fi
step "ENS ETHRegistrarController owner" "$(owner_of EnsControllerOwner ens-eth-registrar-controller)" "$TL" EnsControllerOwner ens-eth-registrar-controller "transferOwnership($TL)"
step "ENS BaseRegistrar owner" "$(owner_of OwnableOwner ens-base-registrar)" "$TL" OwnableOwner ens-base-registrar "transferOwnership($TL)"
step "ENS NameWrapper owner" "$(owner_of OwnableOwner ens-name-wrapper)" "$TL" OwnableOwner ens-name-wrapper "transferOwnership($TL)"
step "ENS ReverseRegistrar owner" "$(owner_of OwnableOwner ens-reverse-registrar)" "$TL" OwnableOwner ens-reverse-registrar "transferOwnership($TL)"
step "ENS root (ENSRegistry)" "$(owner_of EnsRegistryOwner ens-registry "owner($ROOT_NODE)")" "$TL" EnsRegistryOwner ens-registry "setOwner($ROOT_NODE, $TL)"
step "ENS root (old ENSRegistry)" "$(owner_of EnsRegistryOwner ens-registry-old "owner($ROOT_NODE)")" "$TL" EnsRegistryOwner ens-registry-old "setOwner($ROOT_NODE, $TL)"
step "LayerZero EndpointV2 owner" "$(owner_of OwnableOwner layerzero-endpoint-v2)" "$TL" OwnableOwner layerzero-endpoint-v2 "transferOwnership($TL)"
step "Stargate pool owner" "$(owner_of OwnableOwner stargate-pool-usdc)" "$TL" OwnableOwner stargate-pool-usdc "transferOwnership($TL)"
# ConfirmedOwner has no pendingOwner getter: transferOwnership is sent
# while the deployer owns it (sending it again only rewrites the pending owner).
step "CCIP Router owner (accepted in phase 2)" "$(owner_of OwnableOwner chainlink-ccip-router)" "$TL" TwoStepOwner chainlink-ccip-router "transferOwnership($TL)"
step "ETH/USD aggregator owner (accepted in phase 2)" "$(owner_of OwnableOwner chainlink-eth-usd-aggregator)" "$TL" TwoStepOwner chainlink-eth-usd-aggregator "transferOwnership($TL)"
if [ -n "$VAULT2" ]; then
  # VaultV2: fee recipients are curator actions behind the vault's own
  # timelock (0 by default: submit, then call); the owner sets the curator.
  vo=$(addr_of "$(vview "owner()")")
  if same "$vo" "$ME"; then
    for f in PerformanceFeeRecipient ManagementFeeRecipient; do
      g=$(printf '%s' "$f" | cut -c1 | tr A-Z a-z)$(printf '%s' "$f" | cut -c2-)
      if same "$(addr_of "$(vview "$g()")")" "$TL"; then echo "VaultV2 $g: timelock"; continue; fi
      same "$(addr_of "$(vview "curator()")")" "$ME" || { echo "VaultV2: setCurator(deployer)"; vsend "setCurator($ME)"; }
      data=$(cast calldata "set$f(address)" "$TL")
      echo "VaultV2 $g -> timelock: submit + set$f"
      vsend "submit($data)"; vsend "set$f($TL)"
    done
    echo "VaultV2 curator and owner -> timelock"; vsend "setCurator($TL)"; vsend "setOwner($TL)"
  else
    echo "VaultV2 owner: $(who "$vo")"
  fi
else
  echo "VaultV2 demo vault: not created. Created later, route it with: registry/launch/seed-sepolia.sh --only vault2 (createVaultV2 with the seed salt), then run this script again"
fi
section_end

section proposal "Phase 2: one proposal on the current governor (fee recipients, pending owners, timings)"
LINES=""
add() { LINES="$LINES
$1|$2|$3"; }
same "$(owner_of MorphoOwner morpho-blue "feeRecipient()")" "$TL" || add "$MORPHO_EVM" "$(cast calldata 'setFeeRecipient(address)' "$TL")" "Morpho Blue setFeeRecipient(timelock): market fees accrue to the timelock as supply shares."
same "$(owner_of OwnedOwner uniswap-v4-pool-manager "protocolFeeController()")" "$TL" || add "$PM_EVM" "$(cast calldata 'setProtocolFeeController(address)' "$TL")" "Uniswap v4 PoolManager setProtocolFeeController(timelock): the timelock sets protocol fees and collects them (setProtocolFee, collectProtocolFees)."
same "$(owner_of MetaMorphoOwner metamorpho-steakhouse-usdc)" "$TL" || add "$MM_EVM" "$(cast calldata 'acceptOwnership()')" "MetaMorpho hdtUSD acceptOwnership(): the timelock becomes the vault's owner (fee, fee recipient, curator, guardian)."
same "$(owner_of OwnableOwner chainlink-ccip-router)" "$TL" || add "$CCIP_EVM" "$(cast calldata 'acceptOwnership()')" "Chainlink CCIP Router acceptOwnership()."
same "$(owner_of OwnableOwner chainlink-eth-usd-aggregator)" "$TL" || add "$AGG_EVM" "$(cast calldata 'acceptOwnership()')" "Chainlink ETH / USD aggregator acceptOwnership()."
[ "$VD" = $NEW_VOTING_DELAY ] || add "$GOV_EVM" "$(cast calldata 'setVotingDelay(uint48)' $NEW_VOTING_DELAY)" "HyperGovernor setVotingDelay($NEW_VOTING_DELAY): 1 day between a proposal and its vote."
[ "$VP" = $NEW_VOTING_PERIOD ] || add "$GOV_EVM" "$(cast calldata 'setVotingPeriod(uint32)' $NEW_VOTING_PERIOD)" "HyperGovernor setVotingPeriod($NEW_VOTING_PERIOD): votes stay open 5 days."
[ "$TD" = $NEW_TIMELOCK_DELAY ] || add "$TL" "$(cast calldata 'updateDelay(uint256)' $NEW_TIMELOCK_DELAY)" "GovTimelock updateDelay($NEW_TIMELOCK_DELAY): 2 days between a passed proposal and its execution."
if [ -z "$(printf '%s' "$LINES" | tr -d '\n')" ]; then
  echo "nothing left to propose: fee recipients, owners and timings are set"
else
  printf '%s\n' "$LINES" | listing
  ACT=$(printf '%s\n' "$LINES" | actions)
  DESC="Route protocol fees to the timelock and set live governance timings

Every fee the registry's deployed apps can generate goes to this timelock, and the governor gets the timings of a live network.

$(printf '%s\n' "$LINES" | listing)

Fee rates are unchanged (0): turning them on is a separate proposal. The deployer has already moved the ENS, LayerZero and Stargate owners to the timelock and started the two-step transfers accepted here."
  run_proposal "$ACT" "$DESC" "Routes every fee to the timelock and gives governance the timings of a live network."
fi
section_end
fi

# ================================================================ rates
if [ "$MODE" = rates ]; then
section rates "Proposal: turn on fee rates (owner's decision)"
LINES=""
add() { LINES="$LINES
$1|$2|$3"; }
if [ -n "$MORPHO_FEE" ]; then
  f=$(wei "$MORPHO_FEE")
  cur=$(nth "$(view MorphoOwner morpho-blue "market($MID)")" 6)
  [ "$cur" = "$f" ] || add "$MORPHO_EVM" "$(cast calldata 'setFee((address,address,address,address,uint256),uint256)' "$PARAMS" "$f")" "Morpho Blue setFee(tUSD / STRK market, $f): $MORPHO_FEE of the market's interest accrues to the fee recipient, the timelock."
fi
if [ -n "$V4_FEE_PIPS" ]; then
  pf=$(py "a[0] | (a[0] << 12)" "$V4_FEE_PIPS")
  add "$PM_EVM" "$(cast calldata 'setProtocolFee((address,address,uint24,int24,address),uint24)' "$POOL_KEY" "$pf")" "Uniswap v4 PoolManager setProtocolFee(tUSD / STRK pool, $pf): $V4_FEE_PIPS pips (1/1,000,000) of each swap's input, both directions, for the timelock to collect."
fi
if [ -z "$(printf '%s' "$LINES" | tr -d '\n')" ]; then echo "rates already set"; else
  printf '%s\n' "$LINES" | listing
  run_proposal "$(printf '%s\n' "$LINES" | actions)" "Turn on protocol fees

$(printf '%s\n' "$LINES" | listing)

Fees accrue to the timelock (Morpho Blue's fee recipient and the PoolManager's protocol fee controller)." "Turns on protocol fees paid to the timelock."
fi
section_end
fi

# ================================================================ collect
if [ "$MODE" = collect ]; then
section collect "Proposal: collect Uniswap v4 protocol fees to the timelock"
LINES=""
for c in $ZERO $TUSD_EVM; do
  n=$(nth "$(view OwnedOwner uniswap-v4-pool-manager "protocolFeesAccrued($c)")" 1)
  [ "${n:-0}" = 0 ] || LINES="$LINES
$PM_EVM|$(cast calldata 'collectProtocolFees(address,address,uint256)' "$TL" "$c" 0)|PoolManager collectProtocolFees(timelock, $c, 0): all of it ($n wei accrued when proposed)."
done
if [ -z "$(printf '%s' "$LINES" | tr -d '\n')" ]; then echo "no protocol fees accrued"; else
  printf '%s\n' "$LINES" | listing
  run_proposal "$(printf '%s\n' "$LINES" | actions)" "Collect Uniswap v4 protocol fees to the treasury

$(printf '%s\n' "$LINES" | listing)" "Moves accrued protocol fees into the treasury."
fi
section_end
fi

# ================================================================ phase 3
section rent "Phase 3: ENS rent to its owner"
c_sn=$(st ens-eth-registrar-controller address)
rent=$(strk_of "$c_sn")
if [ "$rent" = 0 ]; then echo "ETHRegistrarController holds no rent"
elif same "$(owner_of EnsControllerOwner ens-eth-registrar-controller)" "$TL"; then
  echo "withdraw $(tok "$rent") STRK of rent to the timelock"; send EnsControllerOwner ens-eth-registrar-controller "withdraw()"
else echo "ETHRegistrarController holds $(tok "$rent") STRK; its owner is not the timelock yet: not withdrawn"; fi
section_end

# Catalog `after` lines (fees to the timelock from day one) that the chain
# now shows done: recorded so `hdreg deploy` does not send them again.
if [ -n "$SEND" ]; then
  same "$(owner_of MorphoOwner morpho-blue "feeRecipient()")" "$TL" && record_wired morpho-blue '$morpho-blue: setFeeRecipient($gov-timelock)'
  same "$(owner_of OwnedOwner uniswap-v4-pool-manager "protocolFeeController()")" "$TL" && record_wired uniswap-v4-pool-manager '$uniswap-v4-pool-manager: setProtocolFeeController($gov-timelock)'
  same "$(owner_of MetaMorphoOwner metamorpho-steakhouse-usdc "feeRecipient()")" "$TL" && record_wired metamorpho-steakhouse-usdc '$metamorpho-steakhouse-usdc: setFeeRecipient($gov-timelock)'
  same "$(owner_of MetaMorphoOwner metamorpho-steakhouse-usdc "skimRecipient()")" "$TL" && record_wired metamorpho-steakhouse-usdc '$metamorpho-steakhouse-usdc: setSkimRecipient($gov-timelock)'
  same "$(owner_of EnsControllerOwner ens-eth-registrar-controller)" "$TL" && record_wired ens-eth-registrar-controller '$ens-eth-registrar-controller: transferOwnership($gov-timelock)'
  true
fi

report "after"

say "STRK per phase"
printf '%s\n' "$SUMMARY" | python3 -c "import sys
t=0
for l in sys.stdin:
    l=l.strip()
    if not l: continue
    s,d,dt,n=l.split('|',3); t+=int(d)
    print(f'{s:<10} {int(d)/1e18:>12,.4f} STRK  {int(dt):>6} s  {n}')
print(f'{\"total\":<10} {t/1e18:>12,.4f} STRK')"
[ -n "$SEND" ] && echo "(--send: fees, as every account's STRK + vSTRK before and after; wall time per phase)" || echo "(dry run: fee estimates of the transactions that could be simulated before the ones they depend on)"
