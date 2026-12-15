#!/bin/zsh
# Pendle v2 on Starknet Sepolia: the set of registry/pendle over the live
# Vault V2 (tUSD), owned by the GovTimelock, one market and its first
# liquidity. No swaps.
#
#   registry/launch/pendle-sepolia.sh                         # what is deployed, what is left; sends nothing
#   registry/launch/pendle-sepolia.sh --account test --send
#
# Safe to rerun: contracts recorded in out/<Contract>/deployments.json
# (registry/pendle and registry/work/<slug>) are kept, and every other step reads the chain first. --account must be the
# HdRegistry admin (deployments register the classes the factories create)
# and the owner of tUSD (it mints the liquidity). About 3,450 STRK at an L2
# gas price of 22 gfri (registry/pendle/README.md, Status).
set -e
NET=sepolia; ACCOUNT=test; SEND=0
while [ $# -gt 0 ]; do
  case "$1" in
    --network) NET=$2; shift ;;
    --account) ACCOUNT=$2; shift ;;
    --send) SEND=1 ;;
    *) sed -n '2,15p' "$0"; exit 2 ;;
  esac
  shift
done
case "$NET" in *mainnet*) echo "not for mainnet"; exit 2 ;; esac
LAUNCH=${0:A:h}; DIR=${LAUNCH:h}/pendle; ROOT=${LAUNCH:h:h}
H=${HYPERDRIVE:-$ROOT/target/debug/hyperdrive}
SOL=$DIR/Pendle.sol
TOKEN=$ROOT/registry/oracles/src/TestToken.sol
ADMIN=0x03d53ff2d49e32c690fc87670dbaaf49179b675dc6fb1a23aa13ae32f526e736
TUSD=0x062bb37a654af9136efdce6007a5a57fb4b50660c4723ee9a6a667830735efb
VAULT=0x03cf8b6c04d8b0f2d57c923f6474d237228ffcec7f3a035dc671a0e74b258fc7   # hdtUSDv2
TL=0x0609174890e576e66c1f170185618a666b6c1542864862cf49e225dcdbe4cce5      # GovTimelock
TL_EVM=0xbe4b1E3036602Ad28c41171383C0a34F28781A3e
EXPIRY=${EXPIRY:-1813795200}                     # 2027-06-24 00:00 UTC, a multiple of a day
SCALAR=30000000000000000000; ANCHOR=1050000000000000000; FEE=1000000000000000
E18=000000000000000000
DEPOSIT=40000$E18; SPLIT=20000$E18; LIQ=20000$E18
ME=$(python3 -c "print('0x%040x' % (int('$ADMIN',16) & ((1<<160)-1)))")

die() { echo "STOP: $*"; exit 1; }
# Built from the Ethereum deployment's own Sourcify sources and solc (`hdreg
# sync <slug>` writes registry/work/<slug>), so the class on Starknet is the
# one `hyperdrive verify` rebuilds. The rest come from Pendle.sol: the
# factories hold creation code, and the SY and proxies are this set's own.
typeset -A SLUG
SLUG=(PendleGaugeControllerUpg pendle-gauge-controller ActionStorageV4 pendle-action-storage-v4 PendleRouterV4 pendle-router-v4
  ActionSimple pendle-action-simple ActionMiscV3 pendle-action-misc-v3 ActionAddRemoveLiqV3 pendle-action-add-remove-liq-v3
  ActionSwapPTV3 pendle-action-swap-pt-v3 ActionSwapYTV3 pendle-action-swap-yt-v3 ActionCallbackV3 pendle-action-callback-v3
  PendlePYLpOracle pendle-py-lp-oracle)
out() { [ -n "${SLUG[$1]}" ] && echo "$ROOT/registry/work/${SLUG[$1]}/out/$1" || echo "$DIR/out/$1"; }
# source <contract>: "<solc> <file>" of a synced contract.
source_of() { python3 -I -c 'import json,sys
r=json.load(open(sys.argv[1]+"/out/"+sys.argv[2]+"/result.json"))["verify"]; b=r["build"]
assert b["ok"] and b["fits"] and r["ethereum"]["match"], "not a verified build"
print(b["solc"], sys.argv[1]+"/work/"+sys.argv[2]+"/"+r["ethereum"]["compilation_target"].rsplit(":",1)[0])' "$ROOT/registry" "${SLUG[$1]}"; }
addr() { python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))[sys.argv[2]]["address"])' "$(out "$1")/deployments.json" "$NET"; }
recorded() { addr "$1" > /dev/null 2>&1; }
left() { echo "== to do: $*"; echo "(dry run: later steps depend on this one; pass --send)"; exit 0; }
deploy() {
  local c=$1; shift
  if recorded "$c"; then echo "== $c at $(addr "$c")"; return 0; fi
  [ $SEND = 1 ] || left "deploy $c $*"
  local src="- $SOL"
  [ -z "${SLUG[$c]}" ] || src=$(source_of "$c") || die "$c: no verified build; run hdreg sync ${SLUG[$c]}"
  local pin=(); [ "${src%% *}" = - ] || pin=(--solc "${src%% *}")
  echo "== deploy $c $*"; "$H" "${pin[@]}" deploy "${src#* }" -c "$c" --network "$NET" --account "$ACCOUNT" "$@"
}
# view <source> <contract> <address> <call>: the decoded result, retried
# (public RPC nodes lag and throttle); fails loudly.
view() {
  local out i
  for i in 1 2 3 4 5 6; do
    out=$("$H" call "$1" -c "$2" --at "$3" --network "$NET" "$4" 2>&1) && { echo "$out" | tail -1 | sed 's/.*->[[:space:]]*//; s/^(//; s/)$//'; return 0; }
    sleep $((i * 3))
  done
  echo "$out" >&2; return 1
}
pv() { view "$SOL" "$@"; }
low() { echo "$1" | tr 'A-F' 'a-f'; }
# want <expected> <contract> <address> <call>: wait for the chain to say so.
want() {
  local w=$1 got i; shift
  for i in $(seq 20); do got=$(pv "$@"); [ "$(low "$got")" = "$(low "$w")" ] && { echo "   ok: $1 $3 = $got"; return 0; }; sleep 5; done
  die "$1 $3 is $got, expected $w"
}
send() { # <source> <contract> <address> <call>
  [ $SEND = 1 ] || left "$2 $4"
  echo "== $2 at $3: $4"; "$H" invoke "$1" -c "$2" --at "$3" --network "$NET" --account "$ACCOUNT" "$4"
}
ge() { python3 -c "import sys; sys.exit(0 if int('$1') >= int('$2') else 1)"; }

deploy PendleERC4626SYV2 --args "\"SY hdtUSDv2\", \"SY-hdtUSDv2\", $VAULT"; SY=$(addr PendleERC4626SYV2)
deploy PendleGaugeControllerUpg --args "0x0000000000000000000000000000000000000000"; GAUGE=$(addr PendleGaugeControllerUpg)
# The creation codes, each in two code-data contracts.
halves() { # <contract> <half size a> <half size b>
  deploy "$1"; local at=$(addr "$1") h i
  h=$(pv "$1" "$at" "halves()")
  [[ "$h" == *", $2, "*", $3" ]] || send "$SOL" "$1" "$at" "save()"
  for i in $(seq 20); do h=$(pv "$1" "$at" "halves()"); [[ "$h" == *", $2, "*", $3" ]] && { HALVES=$h; echo "   ok: $1 $h"; return 0; }; sleep 5; done
  die "$1 halves() is $h"
}
halves YieldTokenCode 7988 7989; YTH=$HALVES
halves MarketCode 10499 10499; MH=$HALVES
deploy ProxyAdmin; PADMIN=$(addr ProxyAdmin)
[ "$(low "$(pv ProxyAdmin "$PADMIN" "owner()")")" = "$(low $TL_EVM)" ] || send "$SOL" ProxyAdmin "$PADMIN" "transferOwnership($TL)"
want $TL_EVM ProxyAdmin "$PADMIN" "owner()"
deploy PendleYieldContractFactoryUpg --args "$YTH"
deploy YieldFactoryProxy --args "$(addr PendleYieldContractFactoryUpg), $PADMIN, 86400, 30000000000000000, 30000000000000000, $TL, $TL"; YF=$(addr YieldFactoryProxy)
want $TL_EVM PendleYieldContractFactoryUpg "$YF" "owner()"
want $TL_EVM PendleYieldContractFactoryUpg "$YF" "treasury()"
deploy PendleMarketFactoryV7Upg --args "$YF, $MH, $GAUGE"
deploy MarketFactoryProxy --args "$(addr PendleMarketFactoryV7Upg), $PADMIN, $TL, $TL, 80"; MF=$(addr MarketFactoryProxy)
want $TL_EVM PendleMarketFactoryV7Upg "$MF" "owner()"
deploy ActionStorageV4
deploy PendleRouterV4 --args "\$deployer, $(addr ActionStorageV4)"; ROUTER=$(addr PendleRouterV4)
for f in ActionSimple ActionMiscV3 ActionAddRemoveLiqV3 ActionSwapPTV3 ActionSwapYTV3 ActionCallbackV3; do deploy $f; done
deploy PendlePYLpOracle
if [ "$(low "$(pv ActionStorageV4 "$ROUTER" "owner()")")" != "$(low $TL_EVM)" ]; then
  SELS=$(python3 -I "$DIR/facet-selectors.py" "$(addr ActionStorageV4)" "$(addr ActionSimple)" "$(addr ActionMiscV3)" "$(addr ActionAddRemoveLiqV3)" "$(addr ActionSwapPTV3)" "$(addr ActionSwapYTV3)" "$(addr ActionCallbackV3)")
  send "$SOL" ActionStorageV4 "$ROUTER" "setSelectorToFacets($SELS)"
  send "$SOL" ActionStorageV4 "$ROUTER" "transferOwnership($TL, true, false)"
fi
want $TL_EVM ActionStorageV4 "$ROUTER" "owner()"

echo "== market: SY $SY, expiry $EXPIRY"
ZERO="address(0)"
PT=$(pv PendleYieldContractFactoryUpg "$YF" "getPT($SY, $EXPIRY)")
if [ "$PT" = "$ZERO" ]; then
  send "$SOL" PendleYieldContractFactoryUpg "$YF" "createYieldContract($SY, $EXPIRY, false)"
  for i in $(seq 20); do PT=$(pv PendleYieldContractFactoryUpg "$YF" "getPT($SY, $EXPIRY)"); [ "$PT" != "$ZERO" ] && break; sleep 5; done
fi
YT=$(pv PendleYieldContractFactoryUpg "$YF" "getYT($SY, $EXPIRY)")
[[ "$PT" == 0x* && "$YT" == 0x* ]] || die "PT $PT, YT $YT"
sel() { python3 -c "print(hex(int('$(cast keccak "$1")',16)&((1<<250)-1)))"; }
REG=0x05864ea7dd67d9d32de279336bc55681c9b2fc60e7e77aa125cfd339e4cd0f75
RPC=${RPC:-https://starknet-sepolia.drpc.org}
sn() { # Starknet address of an EVM alias (HdRegistry.resolve)
  local i out
  for i in $(seq 20); do
    out=$(curl -s -X POST "$RPC" -H 'content-type: application/json' -d "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"starknet_call\",\"params\":{\"request\":{\"contract_address\":\"$REG\",\"entry_point_selector\":\"$(sel resolve)\",\"calldata\":$(python3 -c "a=int('$1',16); print('[\"%#x\",\"%#x\"]' % (a & ((1<<128)-1), a >> 128))")},\"block_id\":\"latest\"}}" \
      | python3 -I -c 'import json,sys; a=json.load(sys.stdin)["result"][0]; int(a,16) or sys.exit(1); print(a)' 2>/dev/null) && { echo "$out"; return 0; }
    sleep 5
  done
  return 1
}
PT=$(sn "$PT"); YT=$(sn "$YT"); echo "   PT $PT, YT $YT"
MARKET_FILE=$DIR/out/market-$NET.json
if [ ! -f "$MARKET_FILE" ]; then
  [ $SEND = 1 ] || left "createNewMarket"
  OUT=$(send "$SOL" PendleMarketFactoryV7Upg "$MF" "createNewMarket($PT, $SCALAR, $ANCHOR, $FEE)" 2>&1) || { echo "$OUT"; exit 1; }
  echo "$OUT"
  # From the event: an RPC without simulateTransactions gives no return value.
  M=$(echo "$OUT" | grep -oE 'CreateNewMarket\(market: 0x[0-9a-fA-F]{40}' | head -1 | awk '{print $2}')
  [[ "$M" == 0x* ]] || die "no CreateNewMarket event in the output; write $MARKET_FILE by hand before a rerun, or it creates a second market"
  MKT=$(sn "$M"); TX=$(echo "$OUT" | grep -m1 -oE 'tx +0x[0-9a-f]+' | awk '{print $2}')
  echo "{\"sy\":\"$SY\",\"pt\":\"$PT\",\"yt\":\"$YT\",\"market\":\"$MKT\",\"market_evm\":\"$M\",\"expiry\":$EXPIRY,\"tx\":\"$TX\"}" > "$MARKET_FILE"
fi
MKT=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["market"])' "$MARKET_FILE"); echo "   market $MKT"
want true PendleMarketFactoryV7Upg "$MF" "isValidMarket($MKT)"

echo "== first liquidity"
LP=$(pv PendleMarketV7 "$MKT" "balanceOf($ME)")
if [ "$LP" = 0 ]; then
  PTB=$(pv PendlePrincipalToken "$PT" "balanceOf($ME)"); SYB=$(pv PendleERC4626SYV2 "$SY" "balanceOf($ME)")
  if ! ge "$PTB" "$LIQ"; then
    if ! ge "$SYB" "$DEPOSIT"; then
      ge "$(view "$TOKEN" TestToken "$TUSD" "balanceOf($ME)")" "$DEPOSIT" || send "$TOKEN" TestToken "$TUSD" "mint($ME, $DEPOSIT)"
      send "$TOKEN" TestToken "$TUSD" "approve($SY, $DEPOSIT)"
      send "$SOL" PendleERC4626SYV2 "$SY" "deposit($ME, $TUSD, $DEPOSIT, 0)"
    fi
    send "$SOL" PendleERC4626SYV2 "$SY" "approve($ROUTER, $DEPOSIT)"
    send "$SOL" ActionMiscV3 "$ROUTER" "mintPyFromSy($ME, $YT, $SPLIT, 0)"
  fi
  PTB=$(pv PendlePrincipalToken "$PT" "balanceOf($ME)"); SYB=$(pv PendleERC4626SYV2 "$SY" "balanceOf($ME)")
  MINE=$(python3 -c "print(min($LIQ, $PTB, $SYB))"); echo "   PT $PTB, SY $SYB, adding $MINE of each"
  send "$SOL" PendleERC4626SYV2 "$SY" "approve($ROUTER, $MINE)"
  send "$SOL" PendlePrincipalToken "$PT" "approve($ROUTER, $MINE)"
  send "$SOL" ActionAddRemoveLiqV3 "$ROUTER" "addLiquidityDualSyAndPt($ME, $MKT, $MINE, $MINE, 0)"
fi
echo "   LP $(pv PendleMarketV7 "$MKT" "balanceOf($ME)"), PT in SY $(pv PendlePYLpOracle "$(addr PendlePYLpOracle)" "getPtToSyRate($MKT, 0)")"
echo "== done"
