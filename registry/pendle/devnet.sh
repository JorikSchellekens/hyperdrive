#!/bin/zsh
# Pendle v2 on a starknet-devnet fork of Starknet Sepolia, over the live
# ERC4626 vault of tUSD ("hyperdrive tUSD Vault V2" by default; the
# MetaMorpho vault takes no deposits until its supply queue is set),
# with the fees and ownership on the live GovTimelock.
#
#   ~/.hyperdrive/bin/starknet-devnet --seed 0 --port 5093 \
#       --fork-network https://starknet-sepolia.drpc.org &
#   registry/pendle/devnet.sh --network http://127.0.0.1:5093/rpc
#
# Every transaction is sent by the HdRegistry admin, impersonated (devnet
# skips its signature): deploying a factory registers the classes it
# creates (PT, YT, the market, HdClone) in the HdRegistry, which only the
# admin may do. It refuses any network that is not a local devnet. The
# deployments are recorded in out/<Contract>/deployments.json under the
# RPC URL; HD_NETWORKS_FILE points `hyperdrive` at the fork's registry so
# ~/.hyperdrive/networks.toml is not read or written.
#
# Sepolia addresses (read from the chain, 2026-12-11):
#   HdRegistry  0x05864ea7dd67d9d32de279336bc55681c9b2fc60e7e77aa125cfd339e4cd0f75
#   its admin   0x03d53ff2d49e32c690fc87670dbaaf49179b675dc6fb1a23aa13ae32f526e736
#   tUSD        0x062bb37a654af9136efdce6007a5a57fb4b50660c4723ee9a6a667830735efb (alias 0x23ee...2f80)
#   hdtUSD      0x04d531430e04e32ea5a6e1cb8760312bc21ad46296ed5a78d8413a0fba00de53 (MetaMorpho, alias 0xf15f...188b)
#   hdtUSDv2    0x03cf8b6c04d8b0f2d57c923f6474d237228ffcec7f3a035dc671a0e74b258fc7 (Vault V2, alias 0x8757...0d)
#   GovTimelock 0x0609174890e576e66c1f170185618a666b6c1542864862cf49e225dcdbe4cce5 (alias 0xbe4b...3e)
set -e
NET=""
VAULT=0x03cf8b6c04d8b0f2d57c923f6474d237228ffcec7f3a035dc671a0e74b258fc7
while [ $# -gt 0 ]; do
  case "$1" in
    --network) NET=$2; shift ;;
    --vault) VAULT=$2; shift ;;
    -h|--help) sed -n '2,26p' "$0"; exit 0 ;;
    *) echo "unknown option $1"; exit 2 ;;
  esac
  shift
done
case "$NET" in
  http://127.0.0.1:*|http://localhost:*) ;;
  *) echo "devnet.sh runs on a local starknet-devnet only (--network http://127.0.0.1:<port>/rpc)"; exit 2 ;;
esac
REG=0x05864ea7dd67d9d32de279336bc55681c9b2fc60e7e77aa125cfd339e4cd0f75
ADMIN=0x03d53ff2d49e32c690fc87670dbaaf49179b675dc6fb1a23aa13ae32f526e736
TUSD=0x062bb37a654af9136efdce6007a5a57fb4b50660c4723ee9a6a667830735efb
TL=0x0609174890e576e66c1f170185618a666b6c1542864862cf49e225dcdbe4cce5
DIR=${0:A:h}
ROOT=${DIR:h:h}
H=${HYPERDRIVE:-$ROOT/target/debug/hyperdrive}
SOL=$DIR/Pendle.sol
export HD_NETWORKS_FILE=${HD_NETWORKS_FILE:-/tmp/hd-pendle-devnet-networks.toml}
printf '[networks."%s"]\nregistry = "%s"\n' "$NET" "$REG" > "$HD_NETWORKS_FILE"
export HD_FORK_IMPERSONATED=0x1
AS=(--network "$NET" --address "$ADMIN" --private-key-env HD_FORK_IMPERSONATED)
rpc() { curl -s -X POST "$NET" -H 'content-type: application/json' -d "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"$1\",\"params\":$2}"; }
rpc devnet_impersonateAccount "{\"account_address\":\"$ADMIN\"}" > /dev/null
rpc devnet_mint "{\"address\":\"$ADMIN\",\"amount\":1000000000000000000000000,\"unit\":\"FRI\"}" > /dev/null

# Starknet address and alias of a deployment this script recorded.
addr() { python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))[sys.argv[2]][sys.argv[3]])' "$DIR/out/$1/deployments.json" "$NET" "${2:-address}"; }
# A contract already recorded on this network is not deployed again (a rerun
# resumes).
recorded() { python3 -I -c 'import json,sys; sys.exit(0 if sys.argv[2] in json.load(open(sys.argv[1])) else 1)' "$DIR/out/$1/deployments.json" "$NET" 2>/dev/null; }
deploy() { local c=$1; shift; if recorded "$c"; then echo "== $c recorded at $(addr "$c")"; return 0; fi; echo "== deploy $c $*"; $H deploy "$SOL" -c "$c" "${AS[@]}" "$@"; }
invoke() { local c=$1 at=$2; shift 2; echo "== $c at $at: $*"; $H invoke "$SOL" -c "$c" --at "$at" "${AS[@]}" "$@"; }
# The decoded result of a view call: "(a, b, ...)".
call() { local c=$1 at=$2; shift 2; $H call "$SOL" -c "$c" --at "$at" --network "$NET" "$@" 2>&1 | tail -1 | sed 's/.*->[[:space:]]*//'; }

TL_EVM=$(rpc starknet_call "{\"request\":{\"contract_address\":\"$REG\",\"entry_point_selector\":\"$(python3 -c "print(hex(int('$(cast keccak contract_alias_of)',16)&((1<<250)-1)))")\",\"calldata\":[\"$TL\"]},\"block_id\":\"latest\"}" | python3 -I -c 'import json,sys; r=json.load(sys.stdin)["result"]; print("0x%040x" % ((int(r[1],16)<<128)|int(r[0],16)))')
echo "GovTimelock alias $TL_EVM"

# `--vault test`: a plain ERC4626 over tUSD. Over the live Vault V2 the
# first addLiquidity counts 2.44e9 sierra gas with the code of every class it
# runs, over devnet 0.12.0's fixed block capacity of 2e9 (the sequencer's
# published configuration allows 5e9).
if [ "$VAULT" = test ]; then deploy TestVault --args "$TUSD"; VAULT=$(addr TestVault); fi
deploy PendleERC4626SYV2 --args "\"SY hdtUSDv2\", \"SY-hdtUSDv2\", $VAULT"
SY=$(addr PendleERC4626SYV2)
deploy PendleGaugeControllerUpg --args "0x0000000000000000000000000000000000000000"
GAUGE=$(addr PendleGaugeControllerUpg)
recorded YieldTokenCode || { deploy YieldTokenCode; invoke YieldTokenCode "$(addr YieldTokenCode)" "save()"; }
YTC=$(addr YieldTokenCode)
recorded MarketCode || { deploy MarketCode; invoke MarketCode "$(addr MarketCode)" "save()"; }
MC=$(addr MarketCode)
halves() { call "$1" "$2" "halves()" | tr -d '()' ; }
YTH=$(halves YieldTokenCode "$YTC"); MH=$(halves MarketCode "$MC")
echo "YT code: $YTH; market code: $MH"
recorded ProxyAdmin || { deploy ProxyAdmin; invoke ProxyAdmin "$(addr ProxyAdmin)" "transferOwnership($TL)"; }
PADMIN=$(addr ProxyAdmin)
deploy PendleYieldContractFactoryUpg --args "$YTH"
deploy YieldFactoryProxy --args "$(addr PendleYieldContractFactoryUpg), $PADMIN, 86400, 30000000000000000, 30000000000000000, $TL, $TL"
YF=$(addr YieldFactoryProxy)
deploy PendleMarketFactoryV7Upg --args "$YF, $MH, $GAUGE"
deploy MarketFactoryProxy --args "$(addr PendleMarketFactoryV7Upg), $PADMIN, $TL, $TL, 80"
MF=$(addr MarketFactoryProxy)
deploy ActionStorageV4
deploy PendleRouterV4 --args "\$deployer, $(addr ActionStorageV4)"
ROUTER=$(addr PendleRouterV4)
for f in ActionSimple ActionMiscV3 ActionAddRemoveLiqV3 ActionSwapPTV3 ActionSwapYTV3 ActionCallbackV3; do deploy $f; done
SELS=$(python3 -I "$DIR/facet-selectors.py" "$(addr ActionStorageV4)" "$(addr ActionSimple)" "$(addr ActionMiscV3)" "$(addr ActionAddRemoveLiqV3)" "$(addr ActionSwapPTV3)" "$(addr ActionSwapYTV3)" "$(addr ActionCallbackV3)")
if [ "$(call ActionStorageV4 "$ROUTER" "owner()")" != "($TL_EVM)" ]; then
  invoke ActionStorageV4 "$ROUTER" "setSelectorToFacets($SELS)"
  invoke ActionStorageV4 "$ROUTER" "transferOwnership($TL, true, false)"
fi
echo "router owner: $(call ActionStorageV4 "$ROUTER" "owner()")"
echo "yield factory: owner $(call PendleYieldContractFactoryUpg "$YF" "owner()"), treasury $(call PendleYieldContractFactoryUpg "$YF" "treasury()")"
echo "market factory: owner $(call PendleMarketFactoryV7Upg "$MF" "owner()"), config $(call PendleMarketFactoryV7Upg "$MF" "getMarketConfig($MF, $ROUTER)")"

# The flow, with the admin as the trader: tUSD (the admin owns tUSD on
# Sepolia and mints it) -> SY over the vault, PT and YT for an expiry 30
# days out, a market, liquidity, swaps through the router, yield, expiry.
[ "${FLOW:-1}" = 1 ] || exit 0
sel() { python3 -c "print(hex(int('$(cast keccak "$1")',16)&((1<<250)-1)))"; }
# Starknet address of a 160-bit alias (HdRegistry.resolve; a u256 is two
# felts, low and high 128 bits).
sn() {
  local out; out=$(rpc starknet_call "{\"request\":{\"contract_address\":\"$REG\",\"entry_point_selector\":\"$(sel resolve)\",\"calldata\":$(python3 -c "a=int('$1',16); print('[\"%#x\",\"%#x\"]' % (a & ((1<<128)-1), a >> 128))")},\"block_id\":\"latest\"}")
  python3 -I -c 'import json,sys; r=json.loads(sys.argv[1]); a=r.get("result",["0x0"])[0]; int(a,16) or sys.exit("no Starknet address for alias %s: %s" % (sys.argv[2], r)); print(a)' "$out" "$1"
}
ORACLES=$ROOT/registry/oracles/src/TestToken.sol
ME=$(python3 -c "print('0x%040x' % (int('$ADMIN',16) & ((1<<160)-1)))")
NOW=$(rpc starknet_getBlockWithTxHashes '["latest"]' | python3 -I -c 'import json,sys; print(json.load(sys.stdin)["result"]["timestamp"])')
EXP=$(( (NOW / 86400 + 30) * 86400 ))
echo "== now $NOW, expiry $EXP"
# From here a failed step is counted and the flow goes on, so one run shows
# every step that fails; the script then exits 1.
FAILED=()
step() { local c=$1 at=$2; shift 2; echo "== $c at $at: $*"; $H invoke "$SOL" -c "$c" --at "$at" "${AS[@]}" "$@" || FAILED+=("$c $1"); }
echo "== tUSD mint"; $H invoke "$ORACLES" -c TestToken --at "$TUSD" "${AS[@]}" "mint($ME, 1000000000000000000000000)"
echo "== tUSD approve"; $H invoke "$ORACLES" -c TestToken --at "$TUSD" "${AS[@]}" "approve($SY, 1000000000000000000000000)"
step PendleERC4626SYV2 "$SY" "deposit($ME, $TUSD, 100000000000000000000000, 0)"
step PendleYieldContractFactoryUpg "$YF" "createYieldContract($SY, $EXP, false)"
PT=$(sn "$(call PendleYieldContractFactoryUpg "$YF" "getPT($SY, $EXP)" | tr -d '()')")
YT=$(sn "$(call PendleYieldContractFactoryUpg "$YF" "getYT($SY, $EXP)" | tr -d '()')")
echo "== PT $PT ($(call PendlePrincipalToken "$PT" "name()")), YT $YT ($(call PendleYieldToken "$YT" "symbol()"))"
OUT=$($H invoke "$SOL" -c PendleMarketFactoryV7Upg --at "$MF" "${AS[@]}" "createNewMarket($PT, 30000000000000000000, 1050000000000000000, 1000000000000000)" 2>&1) || { echo "$OUT"; exit 1; }; echo "$OUT" | grep -E "createNewMarket|event|tx"
MKT=$(sn "$(echo "$OUT" | grep -m1 'createNewMarket' | sed 's/.*->[[:space:]]*//' | tr -d '()')")
echo "== market $MKT ($(call PendleMarketV7 "$MKT" "symbol()")), valid $(call PendleMarketFactoryV7Upg "$MF" "isValidMarket($MKT)")"
for t in "PendleERC4626SYV2 $SY" "PendlePrincipalToken $PT" "PendleYieldToken $YT" "PendleMarketV7 $MKT"; do
  step ${=t} "approve($ROUTER, 1000000000000000000000000)"
done
step ActionMiscV3 "$ROUTER" "mintPyFromSy($ME, $YT, 50000000000000000000000, 0)"
step ActionAddRemoveLiqV3 "$ROUTER" "addLiquidityDualSyAndPt($ME, $MKT, 20000000000000000000000, 20000000000000000000000, 0)"
step ActionSimple "$ROUTER" "swapExactSyForPtSimple($ME, $MKT, 1000000000000000000000, 0)"
step ActionSimple "$ROUTER" "swapExactSyForYtSimple($ME, $MKT, 100000000000000000000, 0)"
step ActionSwapPTV3 "$ROUTER" "swapExactPtForSy($ME, $MKT, 500000000000000000000, 0, (0x0000000000000000000000000000000000000000, 0, [], [], 0x))"
step ActionSwapYTV3 "$ROUTER" "swapExactYtForSy($ME, $MKT, 50000000000000000000, 0, (0x0000000000000000000000000000000000000000, 0, [], [], 0x))"
echo "== PT $(call PendlePrincipalToken "$PT" "balanceOf($ME)"), YT $(call PendleYieldToken "$YT" "balanceOf($ME)"), LP $(call PendleMarketV7 "$MKT" "balanceOf($ME)")"
echo "== GovTimelock SY (reserve fee) $(call PendleERC4626SYV2 "$SY" "balanceOf($TL)")"
deploy PendlePYLpOracle
echo "== oracle PT/SY $(call PendlePYLpOracle "$(addr PendlePYLpOracle)" "getPtToSyRate($MKT, 0)")"
# The vault's assets earn in Morpho Blue, so YT interest here is what the live vault earns; the revm
# scenario covers interest and its fee. Expiry: move the devnet clock.
rpc devnet_setTime "{\"time\": $((EXP + 1)), \"generate_block\": true}" > /dev/null
echo "== expired $(call PendlePrincipalToken "$PT" "isExpired()")"
step ActionMiscV3 "$ROUTER" "redeemPyToSy($ME, $YT, 10000000000000000000000, 0)"
step ActionAddRemoveLiqV3 "$ROUTER" "removeLiquidityDualSyAndPt($ME, $MKT, 5000000000000000000000, 0, 0)"
step PendleYieldToken "$YT" "redeemInterestAndRewardsPostExpiryForTreasury()"
echo "== GovTimelock SY $(call PendleERC4626SYV2 "$SY" "balanceOf($TL)")"
step PendleERC4626SYV2 "$SY" "redeem($ME, 20000000000000000000000, $TUSD, 0, false)"
if [ ${#FAILED} -gt 0 ]; then echo "== ${#FAILED} steps failed:"; printf '   %s\n' "${FAILED[@]}"; exit 1; fi
echo "== done"
