#!/bin/sh
# The registry's Starknet Sepolia launch, in one run, in dependency order:
#
#   0  HdRegistry (value token STRK; created by the first `hyperdrive deploy`)
#      and the shared classes every `hyperdrive deploy` declares and registers
#      when the registry lacks them (hd-lower runtime::PRECOMPILE_CLASSES:
#      HdPrecompiles, HdPrecompilesBls, HdAbi, HdTloadProbe, which
#      Seaport's constructor creates, and HdClone, the EIP-1167 clones
#      factories create), and NativeTokens (links native STRK,
#      ETH and USDC)
#   1  hyperdrive Test USD (tUSD) and its faucet, funded with 1,000,000 tUSD
#   2  Pragma STRK/USD: PragmaOracle (Morpho) and PragmaAggregatorV3 (ENS)
#   3  Multicall3, Permit2
#   4  Uniswap v4: PoolManager, StateView, V4Quoter, PositionManager,
#      UniversalRouter v2; a tUSD / native STRK pool (fee 0.3%, tick spacing
#      60, no hooks) initialized at Pragma's STRK/USD price and seeded with a
#      full-range position of $SEED_STRK STRK and the tUSD it is worth
#   5  Morpho Blue and AdaptiveCurveIrm; enableIrm, enableLltv(77%),
#      createMarket(tUSD loan, native STRK collateral, PragmaOracle, IRM,
#      77%), seeded with 50,000 tUSD
#   6  MetaMorpho "hyperdrive Test USD Vault" (hdtUSD); submitCap on the
#      market (the vault's timelock is 24 h: acceptCap and setSupplyQueue
#      follow later, printed at the end)
#   7  ENS: registries, registrars, price oracle (PragmaAggregatorV3),
#      NameWrapper, ETHRegistrarController, PublicResolver; their wiring is
#      each entry's `after` in registry/catalog.toml
#   8  Seaport 1.6 over the ConduitController (its constructor creates a
#      TLOAD probe: HdTloadProbe, registered in step 0)
#   9  Ready for integration (on-chain only): Chainlink aggregator and CCIP
#      router, LayerZero EndpointV2 and the Stargate pool, ERC-4337 entry
#      points and SimpleAccountFactories (Across needs a proxy: skipped)
#  10  Governance: registry/governance/sepolia.sh hands Morpho Blue and the
#      PoolManager to the STRK holders' timelock (last: enableIrm and
#      enableLltv are governance actions afterwards). The timelock is the
#      fee recipient of Morpho Blue, MetaMorpho, the PoolManager (protocol
#      fee controller) and the ENS controller (owner) from their `after`
#      wiring in registry/catalog.toml, so it deploys with the first of them
#  11  Handover: registry/governance/handover-sepolia.sh moves the owners
#      the deployer still holds (ENS, LayerZero, Stargate, Chainlink,
#      MetaMorpho) to the timelock and proposes the two-step acceptances;
#      the proposal runs on the governor's timings (8 days), so the script
#      stops at the first long wait: run it again to finish
#
# DRY RUN BY DEFAULT: `hdreg plan` estimates every deployment (a deployment
# whose constructor calls a contract that does not exist yet is estimated
# with a placeholder address and says so), and the wiring calls are listed;
# nothing is sent. --send deploys and wires. Each step is skipped when it is
# done (a deployment recorded in registry/state/<network>.json on the
# current HdRegistry, a wiring line recorded there, or on-chain state that
# shows it), so the script can be run again after a failure.
#
#   registry/launch/sepolia.sh                       # dry run, account `test`
#   registry/launch/sepolia.sh --account test --send
#   registry/launch/sepolia.sh --network http://127.0.0.1:5090/rpc --account devnet --send
#                                                    # a devnet fork of Sepolia
#
# Needs: `cargo build -p hyperdrive -p hd-registry`, `hdreg sync` results
# for the catalog contracts (registry/out), python3 and Foundry's `cast`
# (ABI encoding and keccak for pool and market ids). The account must be
# the HdRegistry admin (it is, for a new registry: the first deployment
# creates it) and pays every fee.
set -e
ACCOUNT=test
NET=sepolia
SEND=""
while [ $# -gt 0 ]; do
  case "$1" in
    --send) SEND=1 ;;
    --dry-run) SEND="" ;;
    --account) ACCOUNT=$2; shift ;;
    --network) NET=$2; shift ;;
    -h|--help) sed -n '2,52p' "$0"; exit 0 ;;
    *) echo "unknown option $1"; exit 2 ;;
  esac
  shift
done
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
REG="$ROOT/registry"
HD=${HD:-"$ROOT/target/debug/hyperdrive"}
HDREG=${HDREG:-"$ROOT/target/debug/hdreg"}
for b in "$HD" "$HDREG"; do [ -x "$b" ] || { echo "missing $b: cargo build -p hyperdrive -p hd-registry"; exit 3; }; done
command -v cast >/dev/null || { echo "needs Foundry's cast (ABI encoding, keccak): https://getfoundry.sh"; exit 3; }
export HYPERDRIVE_BIN="$HD"

SEED_STRK=${SEED_STRK:-1000}                     # STRK in the Uniswap pool's seed position
FAUCET_FUND=1000000000000000000000000            # 1,000,000 tUSD
MORPHO_SEED=50000000000000000000000              # 50,000 tUSD supplied to the market
LLTV=770000000000000000                          # 77%
VAULT_CAP=1000000000000000000000000              # 1,000,000 tUSD
STRK_EVM=0xEe98Ffb20C31f5cD61d6AB07201858F4287C938d
ZERO=0x0000000000000000000000000000000000000000
MSG_SENDER=0x0000000000000000000000000000000000000001   # Uniswap v4 periphery: the caller
STRK_USD=0x5354524b2f555344                     # 'STRK/USD'

say() { printf '\n== %s\n' "$*"; }
# The state file hdreg writes for this network (crates/hd-registry/src/state.rs `path`).
STATE="$REG/state/$(printf '%s' "$NET" | sed 's/[^A-Za-z0-9_-]/_/g').json"
# A field of a slug's recorded deployment, or nothing.
st() {
  python3 -c "import json,sys
try: d=json.load(open(sys.argv[1]))['contracts'].get(sys.argv[2])
except Exception: d=None
print((d or {}).get(sys.argv[3]) or '')" "$STATE" "$1" "$2"
}
# solc, source file and contract name of a slug (catalog result or local).
src() {
  python3 - "$REG" "$1" <<'EOF'
import json, sys, tomllib
reg, slug = sys.argv[1], sys.argv[2]
cat = tomllib.load(open(f"{reg}/catalog.toml", "rb"))
for l in cat.get("local", []):
    if l["slug"] == slug:
        print(l.get("solc") or "0.8.38", f"{reg}/{l['source']}", l["contract"]); sys.exit()
r = json.load(open(f"{reg}/out/{slug}/result.json"))
path, name = r["verify"]["ethereum"]["compilation_target"].rsplit(":", 1)
print(r["verify"]["build"]["solc"], f"{reg}/work/{slug}/{path.lstrip('/')}", name)
EOF
}
# view SLUG "sig(args)": the decoded return line of `hyperdrive call`.
view() {
  set -- "$1" "$2" $(src "$1")
  "$HD" --solc "$3" call "$4" -c "$5" --at "$(st "$1" address)" --network "$NET" "$2" 2>&1 | tail -1
}
# send SLUG "call": `hyperdrive invoke` (simulated first; reverts cost nothing).
send() {
  set -- "$1" "$2" $(src "$1")
  "$HD" --solc "$3" invoke "$4" -c "$5" --at "$(st "$1" address)" --network "$NET" --account "$ACCOUNT" "$2"
}
# The returned values of a `view` line (after `->`), and the first number among them.
ret() { printf '%s\n' "$1" | sed -n 's/.*->//p'; }
num() { ret "$1" | sed 's/[^0-9]/ /g' | awk '{print $1}'; }
deploy() { for s in "$@"; do "$HDREG" deploy "$s" --network "$NET" --account "$ACCOUNT"; done; }

LAUNCH="native-tokens test-usd faucet-tusd pragma-strk-usd pragma-strk-usd-aggregator
multicall3 uniswap-permit2 uniswap-v4-pool-manager uniswap-v4-state-view uniswap-v4-quoter
uniswap-v4-position-manager uniswap-universal-router-v2
morpho-blue morpho-adaptive-curve-irm metamorpho-steakhouse-usdc
ens-registry-old ens-registry ens-reverse-registrar ens-base-registrar ens-price-oracle
ens-name-wrapper ens-eth-registrar-controller ens-public-resolver
seaport-conduit-controller seaport-1-6
chainlink-eth-usd-aggregator chainlink-ccip-router layerzero-endpoint-v2 stargate-pool-usdc
erc4337-entrypoint-v0-7 erc4337-simple-account-factory-v0-7 erc4337-entrypoint-v0-6 erc4337-simple-account-factory-v0-6"

if [ -z "$SEND" ]; then
  say "dry run on $NET (account $ACCOUNT): deployment fees"
  PLAN_JSON=${PLAN_JSON:-$(mktemp -t hd-launch-plan)}
  "$HDREG" plan --network "$NET" --account "$ACCOUNT" --json "$PLAN_JSON" || true
  say "after the deployments (not estimated: they need the new addresses)"
  cat <<EOF
- each catalog entry's \`after\` wiring (ENS nodes and controllers, the aggregator's access check)
- tUSD: mint 1,000,000 tUSD to the faucet; mint the pool and market seeds to the deployer
- Uniswap v4: PoolManager.initialize(tUSD / native STRK, fee 3000, tick spacing 60) at Pragma's
  STRK/USD price; PositionManager.modifyLiquidities{value: ~$SEED_STRK STRK}(MINT_POSITION full range,
  SETTLE_PAIR, SWEEP) after tUSD approves Permit2 and Permit2 approves the PositionManager
- Morpho Blue: enableIrm(AdaptiveCurveIrm), enableLltv($LLTV), createMarket(tUSD, STRK, PragmaOracle,
  IRM, $LLTV), supply 50,000 tUSD
- MetaMorpho: submitCap(market, 1,000,000 tUSD); 24 h later acceptCap and setSupplyQueue
- governance: registry/governance/sepolia.sh $ACCOUNT --send
- handover: registry/governance/handover-sepolia.sh --account $ACCOUNT --send (owners to the timelock)
EOF
  say "governance (dry run)"
  NET="$NET" "$REG/governance/sepolia.sh" "$ACCOUNT" --dry-run || true
  echo
  echo "dry run only; --send deploys and wires. Plan JSON: $PLAN_JSON"
  exit 0
fi

say "0-3. NativeTokens, tUSD and faucet, Pragma oracles, Multicall3, Permit2"
deploy native-tokens test-usd faucet-tusd pragma-strk-usd pragma-strk-usd-aggregator multicall3 uniswap-permit2
TUSD_EVM=$(st test-usd evm_address)
FAUCET_EVM=$(st faucet-tusd evm_address)
bal=$(num "$(view test-usd "balanceOf($FAUCET_EVM)")")
if [ "${bal:-0}" = 0 ]; then
  send test-usd "mint($FAUCET_EVM, $FAUCET_FUND)"
else
  echo "faucet holds $bal tUSD wei"
fi
# Pragma's STRK/USD median: price and decimals.
read_out=$(view pragma-strk-usd "read($STRK_USD)")
echo "Pragma STRK/USD: $read_out"
P=$(ret "$read_out" | sed 's/[^0-9]/ /g' | awk '{for(i=1;i<=NF;i++) if($i!="") a[++n]=$i} END{print a[n-1]}')
D=$(ret "$read_out" | sed 's/[^0-9]/ /g' | awk '{for(i=1;i<=NF;i++) if($i!="") a[++n]=$i} END{print a[n]}')

say "4. Uniswap v4"
deploy uniswap-v4-pool-manager uniswap-v4-state-view uniswap-v4-quoter uniswap-v4-position-manager uniswap-universal-router-v2
PM_EVM=$(st uniswap-v4-pool-manager evm_address)
POSM_EVM=$(st uniswap-v4-position-manager evm_address)
PERMIT2_EVM=$(st uniswap-permit2 evm_address)
KEY="($ZERO, $TUSD_EVM, 3000, 60, $ZERO)"
POOL_ID=$(cast keccak "$(cast abi-encode 'k(address,address,uint24,int24,address)' $ZERO "$TUSD_EVM" 3000 60 $ZERO)")
# sqrtPriceX96 of tUSD per STRK (both 18 decimals), full-range ticks, liquidity for SEED_STRK.
eval "$(python3 - "$P" "$D" "$SEED_STRK" <<'EOF'
import math, sys
p, d, strk = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
Q = 2**96
sp = math.isqrt(p * 2**192 // 10**d)
lo, hi = -887220, 887220
sa, sb = int(1.0001 ** (lo / 2) * Q), int(1.0001 ** (hi / 2) * Q)
a0 = strk * 10**18
L = a0 * sp * sb // (Q * (sb - sp))
L = L * 99 // 100
a1 = L * (sp - sa) // Q
print(f"SQRT_PRICE={sp} LIQ={L} MAX0={a0} MAX1={a1 * 101 // 100 + 1}")
EOF
)"
slot0=$(view uniswap-v4-state-view "getSlot0($POOL_ID)")
if [ "$(num "$slot0")" != 0 ] && [ -n "$(num "$slot0")" ]; then
  echo "pool initialized: $slot0"
else
  send uniswap-v4-pool-manager "initialize($KEY, $SQRT_PRICE)"
fi
liq=$(num "$(view uniswap-v4-state-view "getLiquidity($POOL_ID)")")
if [ "${liq:-0}" != 0 ]; then
  echo "pool has liquidity $liq"
else
  send test-usd "mint(\$deployer, $MAX1)"
  send test-usd "approve($PERMIT2_EVM, $MAX1)"
  send uniswap-permit2 "approve($TUSD_EVM, $POSM_EVM, $MAX1, 281474976710655)"
  ACTIONS=0x020d14
  MINT=$(cast abi-encode 'm((address,address,uint24,int24,address),int24,int24,uint256,uint128,uint128,address,bytes)' \
    "$KEY" -887220 887220 "$LIQ" "$MAX0" "$MAX1" $MSG_SENDER 0x)
  SETTLE=$(cast abi-encode 's(address,address)' $ZERO "$TUSD_EVM")
  SWEEP=$(cast abi-encode 'w(address,address)' $ZERO $MSG_SENDER)
  DATA=$(cast abi-encode 'u(bytes,bytes[])' $ACTIONS "[$MINT,$SETTLE,$SWEEP]")
  send uniswap-v4-position-manager "modifyLiquidities{value: $MAX0}($DATA, 281474976710655)"
fi

say "5. Morpho Blue market: tUSD loan, native STRK collateral, LLTV 77%"
deploy morpho-blue morpho-adaptive-curve-irm
MORPHO_EVM=$(st morpho-blue evm_address)
IRM_EVM=$(st morpho-adaptive-curve-irm evm_address)
ORACLE_EVM=$(st pragma-strk-usd evm_address)
PARAMS="($TUSD_EVM, $STRK_EVM, $ORACLE_EVM, $IRM_EVM, $LLTV)"
MARKET_ID=$(cast keccak "$(cast abi-encode 'p(address,address,address,address,uint256)' "$TUSD_EVM" $STRK_EVM "$ORACLE_EVM" "$IRM_EVM" $LLTV)")
if view morpho-blue "isIrmEnabled($IRM_EVM)" | grep -q true; then echo "IRM enabled"; else send morpho-blue "enableIrm($IRM_EVM)"; fi
if view morpho-blue "isLltvEnabled($LLTV)" | grep -q true; then echo "LLTV enabled"; else send morpho-blue "enableLltv($LLTV)"; fi
m=$(view morpho-blue "market($MARKET_ID)")
# market(): totalSupplyAssets, totalSupplyShares, totalBorrowAssets, totalBorrowShares, lastUpdate, fee
last=$(ret "$m" | sed 's/[^0-9]/ /g' | awk '{for(i=1;i<=NF;i++) a[++n]=$i} END{print a[n-1]}')
if [ "${last:-0}" != 0 ]; then echo "market exists: $MARKET_ID"; else send morpho-blue "createMarket($PARAMS)"; fi
supplied=$(num "$(view morpho-blue "market($MARKET_ID)")")
if [ "${supplied:-0}" != 0 ]; then
  echo "market supply: $supplied tUSD wei"
else
  send test-usd "mint(\$deployer, $MORPHO_SEED)"
  send test-usd "approve($MORPHO_EVM, $MORPHO_SEED)"
  send morpho-blue "supply($PARAMS, $MORPHO_SEED, 0, \$deployer, 0x)"
fi

say "6. MetaMorpho vault over the market"
deploy metamorpho-steakhouse-usdc
cfg=$(num "$(view metamorpho-steakhouse-usdc "config($MARKET_ID)")")
pending=$(view metamorpho-steakhouse-usdc "pendingCap($MARKET_ID)")
pend_at=$(ret "$pending" | sed 's/[^0-9]/ /g' | awk '{for(i=1;i<=NF;i++) a[++n]=$i} END{print a[n]}')
if [ "${cfg:-0}" != 0 ]; then
  echo "cap set: $cfg"
elif [ "${pend_at:-0}" != 0 ]; then
  echo "cap pending, valid at $pend_at"
else
  send metamorpho-steakhouse-usdc "submitCap($PARAMS, $VAULT_CAP)"
fi

say "7. ENS (wiring: the entries' \`after\`)"
deploy ens-registry-old ens-registry ens-reverse-registrar ens-base-registrar ens-price-oracle ens-name-wrapper ens-eth-registrar-controller ens-public-resolver

say "8. Seaport"
deploy seaport-conduit-controller seaport-1-6

say "9. Ready for integration (on-chain contracts)"
deploy chainlink-eth-usd-aggregator chainlink-ccip-router layerzero-endpoint-v2 stargate-pool-usdc \
  erc4337-entrypoint-v0-7 erc4337-simple-account-factory-v0-7 erc4337-entrypoint-v0-6 erc4337-simple-account-factory-v0-6

say "10. Governance: Morpho Blue and the PoolManager to the STRK holders' timelock"
NET="$NET" "$REG/governance/sepolia.sh" "$ACCOUNT" --send

say "11. Handover: the deployer's remaining owners to the timelock (proposal on the governor's timings)"
"$REG/governance/handover-sepolia.sh" --network "$NET" --account "$ACCOUNT" --send

say "done"
"$HDREG" status --network "$NET" | grep -v "not launched" || true
MM=$(st metamorpho-steakhouse-usdc address)
MM_SRC=$(src metamorpho-steakhouse-usdc)
cat <<EOF

The vault's cap becomes valid 24 h after submitCap (timelock 86400 s). Then, as $ACCOUNT:

  $HD --solc $(echo $MM_SRC | cut -d' ' -f1) invoke $(echo $MM_SRC | cut -d' ' -f2) -c MetaMorpho --at $MM --network $NET --account $ACCOUNT "acceptCap($PARAMS)"
  $HD --solc $(echo $MM_SRC | cut -d' ' -f1) invoke $(echo $MM_SRC | cut -d' ' -f2) -c MetaMorpho --at $MM --network $NET --account $ACCOUNT "setSupplyQueue([$MARKET_ID])"
EOF
