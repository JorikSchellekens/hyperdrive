#!/bin/zsh
# Four swaps on the Sepolia Pendle market, from your account: SY for PT, SY
# for YT, PT for SY, YT for SY. Run after registry/launch/pendle-sepolia.sh.
#
#   registry/launch/pendle-swaps-sepolia.sh --account test
#
# First deposits 2,000 tUSD (minted from the account if it owns tUSD) into SY.
# The YT swaps are the largest transactions of the set: devnet refused them at
# 2.0 to 2.1 billion sierra gas (registry/pendle/README.md, Status).
set -e
ACCOUNT=""
while [ $# -gt 0 ]; do
  case "$1" in
    --account) ACCOUNT=$2; shift ;;
    *) sed -n '2,11p' "$0"; exit 2 ;;
  esac
  shift
done
[ "$ACCOUNT" = test ] || { echo "pass --account test: the script's recipient is the deployer's address"; exit 2; }
ROOT=${0:A:h:h:h}; H=${HYPERDRIVE:-$ROOT/target/debug/hyperdrive}; SOL=$ROOT/registry/pendle/Pendle.sol
ME=0x0dBAaf49179b675DC6FB1A23AA13AE32f526e736
TUSD=0x062bb37a654af9136efdce6007a5a57fb4b50660c4723ee9a6a667830735efb
SY=0x0295d720fc6f6c821580ea92b9eaaf5df6cbf12e365cad96bdfd45112aa43722
PT=0x02df150412f83df5bafe2ba3dfa37b6addc11a84b547ab4fbe34abdafeca904a
YT=0x072f00e988a659b31a4b82822a1d4b78d1c4bf235cb427e2df69e91ddf81355a
MKT=0x064047411cc4ee2af4f49e6714b2bc55cd293f5d636a9e184fada2ec0f6a480b
ROUTER=0x0334275531c6fe25d689cd07e85c12859a20803dae476ba1244ed124b721ed55
E18=000000000000000000
NOLIMIT="(0x0000000000000000000000000000000000000000, 0, [], [], 0x)"
send() { echo "== $2 $4"; "$H" invoke "$1" -c "$2" --at "$3" --network sepolia --account "$ACCOUNT" "$4"; }
T=$ROOT/registry/oracles/src/TestToken.sol
send $T TestToken $TUSD "mint($ME, 2000$E18)"
send $T TestToken $TUSD "approve($SY, 2000$E18)"
send $SOL PendleERC4626SYV2 $SY "deposit($ME, $TUSD, 2000$E18, 0)"
send $SOL PendleERC4626SYV2 $SY "approve($ROUTER, 2000$E18)"
send $SOL PendlePrincipalToken $PT "approve($ROUTER, 500$E18)"
send $SOL PendleYieldToken $YT "approve($ROUTER, 50$E18)"
send $SOL ActionSimple $ROUTER "swapExactSyForPtSimple($ME, $MKT, 1000$E18, 0)"
send $SOL ActionSwapPTV3 $ROUTER "swapExactPtForSy($ME, $MKT, 500$E18, 0, $NOLIMIT)"
send $SOL ActionSimple $ROUTER "swapExactSyForYtSimple($ME, $MKT, 100$E18, 0)"
send $SOL ActionSwapYTV3 $ROUTER "swapExactYtForSy($ME, $MKT, 50$E18, 0, $NOLIMIT)"
echo "== done"
