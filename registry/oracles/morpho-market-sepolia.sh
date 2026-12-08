#!/bin/sh
# A Morpho Blue market on Starknet Sepolia, on the registry's Morpho Blue:
#
#   loan token        USDe (registry slug ethena-usde; the deployer owns it and
#                     makes itself the minter)
#   collateral token  tETH, "hyperdrive Test ETH": a TEST TOKEN with no value
#                     (src/TestToken.sol, OpenZeppelin ERC20, owner mints),
#                     priced as ETH
#   oracle            PragmaOracle: Pragma's ETH/USD spot median, USDe taken as
#                     1 USD, at most 3600 s old, at least 3 sources
#   rate model        AdaptiveCurveIrm (registry slug morpho-adaptive-curve-irm)
#   LLTV              86%
#
# Run from anywhere, after `cargo build -p hyperdrive -p hd-registry` and
# `hdreg sync morpho-blue ethena-usde morpho-adaptive-curve-irm`:
#
#   registry/oracles/morpho-market-sepolia.sh <sncast account> --dry-run   # fee estimates, sends nothing
#   registry/oracles/morpho-market-sepolia.sh <sncast account>             # deploys and sets up
#   registry/oracles/morpho-market-sepolia.sh <sncast account> --seed      # also mints and supplies
#                                                                          # 100,000 USDe, mints 100 tETH
#
# Each step is skipped when it is already done (a recorded deployment, an
# enabled IRM or LLTV, an existing market, the minter already set), so the
# script can be run again after a failure. The deploying account must own
# Morpho Blue and USDe and be the HdRegistry admin (it links Pragma's alias).
# The dry run estimates the deployments and the steps that do not need them;
# the market's own steps need the new addresses and are printed instead.
set -e
ACCOUNT=${1:?usage: $0 <sncast account> [--dry-run] [--seed]}
shift
DRY=""
SEED=""
for a in "$@"; do
  case "$a" in
    --dry-run) DRY=--dry-run ;;
    --seed) SEED=1 ;;
    *) echo "unknown option $a"; exit 2 ;;
  esac
done
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
HD="$ROOT/target/debug/hyperdrive"
HDREG="$ROOT/target/debug/hdreg"
NET=sepolia

# Deployed on Starknet Sepolia (registry/state/sepolia.json).
# Deployed addresses, from the registry's record for this network.
STATE="$ROOT/registry/state/sepolia.json"
addr() { python3 -c "import json,sys;c=json.load(open(sys.argv[1]))['contracts'].get(sys.argv[2]) or sys.exit('not deployed: '+sys.argv[2]);print(c[sys.argv[3]])" "$STATE" "$1" "$2"; }
MORPHO=$(addr morpho-blue address)
USDE=$(addr ethena-usde address)
USDE_EVM=$(addr ethena-usde evm_address)
MORPHO_EVM=$(addr morpho-blue evm_address)
# Pragma's oracle, linked at the low 160 bits of its Starknet address (hyperdrive.toml).
PRAGMA_ALIAS=0xaf622c848b2499b66b41d611bac95e13cfca131a
ETH_USD=0x4554482f555344   # 'ETH/USD'
LLTV=860000000000000000
SEED_USDE=100000000000000000000000   # 100,000 USDe supplied to the market
SEED_TETH=100000000000000000000      # 100 tETH minted to the deployer

MORPHO_SOL="$ROOT/registry/work/morpho-blue/src/Morpho.sol"
USDE_SOL="$ROOT/registry/work/ethena-usde/contracts/USDe.sol"
ORACLES="$ROOT/registry/oracles"
for f in "$MORPHO_SOL" "$USDE_SOL"; do
  [ -f "$f" ] || { echo "missing $f: run hdreg sync morpho-blue ethena-usde first"; exit 3; }
done

say() { printf '\n== %s\n' "$*"; }
# The Sepolia deployment recorded in out/<Name>/deployments.json: address or evm_address.
recorded() {
  python3 -c "import json,sys
try: print(json.load(open(sys.argv[1]))['$NET'][sys.argv[2]])
except Exception: pass" "$ORACLES/out/$1/deployments.json" "$2"
}
# The registry state's record of a catalog slug.
state() {
  python3 -c "import json,sys
d=json.load(open(sys.argv[1]))['contracts'].get(sys.argv[2])
print(d[sys.argv[3]] if d else '')" "$ROOT/registry/state/$NET.json" "$1" "$2"
}
morpho_call() { "$HD" --solc 0.8.19 call "$MORPHO_SOL" -c Morpho --at $MORPHO --network $NET "$1" 2>&1 | tail -1; }
morpho_invoke() { "$HD" --solc 0.8.19 invoke "$MORPHO_SOL" -c Morpho --at $MORPHO --network $NET --account "$ACCOUNT" $DRY "$1"; }
usde_invoke() { "$HD" --solc 0.8.19 invoke "$USDE_SOL" -c USDe --at $USDE --network $NET --account "$ACCOUNT" $DRY "$1"; }

say "1. AdaptiveCurveIrm (catalog: hdreg records and verifies it)"
if [ -n "$(state morpho-adaptive-curve-irm evm_address)" ]; then
  echo "deployed: $(state morpho-adaptive-curve-irm address)"
else
  "$HDREG" deploy morpho-adaptive-curve-irm --network $NET --account "$ACCOUNT" $DRY
fi
IRM_EVM=$(state morpho-adaptive-curve-irm evm_address)

say "2. PragmaOracle (ETH/USD; declares Pragma's adapter and links its alias)"
if [ -n "$(recorded PragmaOracle address)" ]; then
  echo "deployed: $(recorded PragmaOracle address)"
else
  (cd "$ORACLES" && "$HD" deploy src/PragmaOracle.sol --network $NET --account "$ACCOUNT" $DRY \
    --args "$PRAGMA_ALIAS, $ETH_USD, 0, 18, 18, 3600, 3")
fi
ORACLE=$(recorded PragmaOracle address)
ORACLE_EVM=$(recorded PragmaOracle evm_address)

say "3. tETH, the test collateral token (owner: the deployer)"
if [ -n "$(recorded TestToken address)" ]; then
  echo "deployed: $(recorded TestToken address)"
else
  (cd "$ORACLES" && "$HD" deploy src/TestToken.sol --network $NET --account "$ACCOUNT" $DRY \
    --args '"hyperdrive Test ETH", "tETH", 18, $deployer')
fi
TETH=$(recorded TestToken address)
TETH_EVM=$(recorded TestToken evm_address)

say "4. USDe: the deployer becomes the minter"
usde_view() { "$HD" --solc 0.8.19 call "$USDE_SOL" -c USDe --at $USDE --network $NET "$1" 2>&1 | tail -1 | sed 's/.*(\(.*\)).*/\1/' | tr 'A-F' 'a-f'; }
if [ "$(usde_view 'minter()')" = "$(usde_view 'owner()')" ]; then
  echo "the minter is the owner already"
else
  usde_invoke 'setMinter($deployer)'
fi

say "5. Morpho: enable the LLTV"
if morpho_call "isLltvEnabled($LLTV)" | grep -q true; then echo "enabled"; else morpho_invoke "enableLltv($LLTV)"; fi

if [ -z "$IRM_EVM" ] || [ -z "$ORACLE_EVM" ] || [ -z "$TETH_EVM" ]; then
  say "6. (needs the deployments above; not estimated in a dry run)"
  cat <<EOF
hyperdrive --solc 0.8.19 invoke $MORPHO_SOL -c Morpho --at $MORPHO --network $NET --account $ACCOUNT "enableIrm(<irm evm address>)"
hyperdrive --solc 0.8.19 invoke $MORPHO_SOL -c Morpho --at $MORPHO --network $NET --account $ACCOUNT "createMarket(($USDE_EVM, <tETH evm address>, <oracle evm address>, <irm evm address>, $LLTV))"
EOF
  exit 0
fi
PARAMS="($USDE_EVM, $TETH_EVM, $ORACLE_EVM, $IRM_EVM, $LLTV)"

say "6. Morpho: enable the IRM"
if morpho_call "isIrmEnabled($IRM_EVM)" | grep -q true; then echo "enabled"; else morpho_invoke "enableIrm($IRM_EVM)"; fi

say "7. Oracle price (1 tETH in USDe, scaled by 1e36)"
(cd "$ORACLES" && "$HD" call src/PragmaOracle.sol --at "$ORACLE" --network $NET "price()" 2>&1 | tail -1)

say "8. Morpho: create the market $PARAMS"
morpho_invoke "createMarket($PARAMS)" || echo "(reverted in simulation: the market exists already, or a parameter is not enabled)"

if [ -z "$SEED" ]; then
  say "done (pass --seed to mint and supply USDe and mint tETH)"
  echo "market params: $PARAMS"
  exit 0
fi
say "9. Seed: mint USDe and supply it, mint tETH to the deployer"
usde_invoke "mint(\$deployer, $SEED_USDE)"
usde_invoke "approve($MORPHO_EVM, $SEED_USDE)"
morpho_invoke "supply($PARAMS, $SEED_USDE, 0, \$deployer, 0x)"
(cd "$ORACLES" && "$HD" invoke src/TestToken.sol --at "$TETH" --network $NET --account "$ACCOUNT" $DRY "mint(\$deployer, $SEED_TETH)")

say "done"
echo "market params: $PARAMS"
echo "borrow against tETH: approve Morpho ($MORPHO_EVM) on tETH, supplyCollateral(params, amount, \$deployer, 0x), borrow(params, assets, 0, \$deployer, \$deployer)"
