#!/bin/sh
# Governance of the registry's deployed protocols by STRK holders, on
# Starknet Sepolia:
#
#   votes        VSTRKVotes: vSTRK (locked STRK) through its adapter,
#                clock = block timestamp ("mode=timestamp")
#   governor     HyperGovernor (OpenZeppelin Governor 5.1.0): voting delay
#                1 day, voting period 5 days, proposal
#                threshold 1 vSTRK, quorum 4% of vSTRK supply
#   timelock     GovTimelock (OpenZeppelin TimelockController): delay
#                2 days; proposer and canceller: the Governor;
#                executor: anyone; no admin
#   streams      TokenStreams: cancellable token streams paid by the timelock
#   ownership    Morpho Blue (setOwner) and the Uniswap v4 PoolManager
#                (transferOwnership) move to the timelock
#
# DRY RUN BY DEFAULT: estimates fees and sends nothing. Steps that need an
# address from an earlier deployment are estimated with a placeholder
# address (a dead alias), or printed when they cannot be simulated before
# the deployment exists. --send performs the setup; it renounces the
# timelock admin role and hands over Morpho Blue and the PoolManager, which
# only a passed proposal can undo.
#
# Run from anywhere, after `cargo build -p hyperdrive`:
#
#   registry/governance/sepolia.sh <sncast account>            # dry run
#   registry/governance/sepolia.sh <sncast account> --send     # deploys and sets up
#
# The account must be the HdRegistry admin (VSTRKVotes links vSTRK's alias)
# and the owner of Morpho Blue and the PoolManager. Each step is skipped
# when it is done (a deployment recorded in registry/state/<network>.json, a
# granted role, an owner already set), so the script can be run again after
# a failure. The four contracts are `[[local]]` entries of
# registry/catalog.toml (vstrk-votes, gov-timelock, hyper-governor,
# token-streams), deployed with `hdreg deploy` and recorded under those
# slugs; their parameters are the catalog's `args`. (The Sepolia
# deployment was made with 60 s, 300 s and 60 s; handover-sepolia.sh sets
# it to these by proposal and moves the remaining owners and fee
# recipients to the timelock.)
set -e
ACCOUNT=${1:?usage: $0 <sncast account> [--send]}
shift
DRY=--dry-run
for a in "$@"; do
  case "$a" in
    --send) DRY="" ;;
    --dry-run) DRY=--dry-run ;;
    *) echo "unknown option $a"; exit 2 ;;
  esac
done
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
HD=${HD:-"$ROOT/target/debug/hyperdrive"}
HDREG=${HDREG:-"$ROOT/target/debug/hdreg"}
export HYPERDRIVE_BIN="$HD"
GOV="$ROOT/registry/governance"
# NET=<network> (an RPC URL for a devnet fork) overrides Starknet Sepolia.
NET=${NET:-sepolia}

# As in the catalog's gov-timelock and hyper-governor `args`.
VOTING_DELAY=86400
VOTING_PERIOD=432000
TIMELOCK_DELAY=172800

# Deployed on Starknet Sepolia (registry/state/sepolia.json, registry/native/sepolia.toml).
# Deployed addresses, from the registry's record for this network.
STATE="$ROOT/registry/state/$(printf '%s' "$NET" | sed 's/[^A-Za-z0-9_-]/_/g').json"
addr() { python3 -c "import json,sys;c=json.load(open(sys.argv[1]))['contracts'].get(sys.argv[2]) or sys.exit('not deployed: '+sys.argv[2]);print(c[sys.argv[3]])" "$STATE" "$1" "$2"; }
MORPHO=$(addr morpho-blue address)
MORPHO_EVM=$(addr morpho-blue evm_address)
POOL_MANAGER=$(addr uniswap-v4-pool-manager address)
STRK=0x04718f5a0fc34cc1af16a1cdee98ffb20c31f5cd61d6ab07201858f4287c938d
STRK_EVM=0xEe98Ffb20C31f5cD61d6AB07201858F4287C938d
PLACEHOLDER=0x000000000000000000000000000000000000dEaD
ZERO=0x0000000000000000000000000000000000000000
PROPOSER_ROLE=0xb09aa5aeb3702cfd50b6b62bc4532604938f21248a27a1d5ca736082b6819cc1
CANCELLER_ROLE=0xfd643c72710c63c0180259aba6b2d05451e3591a24e58b62239378085726f783
ADMIN_ROLE=0x0000000000000000000000000000000000000000000000000000000000000000

LOG=$(mktemp)
trap 'rm -f "$LOG"' EXIT
say() { printf '\n== %s\n' "$*"; }
run() { "$@" 2>&1 | tee -a "$LOG"; }
# A field of a slug's deployment recorded in the state, or nothing.
recorded() {
  python3 -c "import json,sys
try: print(json.load(open(sys.argv[1]))['contracts'][sys.argv[2]][sys.argv[3]] or '')
except Exception: pass" "$STATE" "$1" "$2"
}
view() { (cd "$GOV" && "$HD" call "$1" -c "$2" --at "$3" --network $NET "$4" 2>&1 | tail -1); }
invoke() { (cd "$GOV" && run "$HD" invoke "$1" -c "$2" --at "$3" --network $NET --account "$ACCOUNT" $DRY "$4"); }
deploy() { run "$HDREG" deploy "$1" --network "$NET" --account "$ACCOUNT" $DRY; }
# A recorded EVM address, or the placeholder in a dry run.
evm_or_placeholder() {
  v=$(recorded "$1" evm_address)
  if [ -n "$v" ]; then echo "$v"; else echo "$PLACEHOLDER"; fi
}

say "1. VSTRKVotes (links vSTRK's alias and declares its adapter: registry admin)"
deploy vstrk-votes

say "2. GovTimelock (delay $TIMELOCK_DELAY s, executor: anyone, admin: the deployer until step 5)"
deploy gov-timelock
TIMELOCK=$(recorded gov-timelock address)
TIMELOCK_EVM=$(evm_or_placeholder gov-timelock)

say "3. HyperGovernor (votes: vstrk-votes, timelock: gov-timelock)"
deploy hyper-governor
GOVERNOR_EVM=$(evm_or_placeholder hyper-governor)

say "4. TokenStreams"
deploy token-streams
STREAMS_EVM=$(evm_or_placeholder token-streams)

say "5. Timelock roles: the Governor proposes and cancels; the deployer renounces admin"
if [ -z "$TIMELOCK" ] || [ "$GOVERNOR_EVM" = "$PLACEHOLDER" ]; then
  echo "(needs the deployments above; not estimated in a dry run)"
  cat <<EOF
hyperdrive invoke src/GovTimelock.sol --at <timelock> --network $NET --account $ACCOUNT "grantRole($PROPOSER_ROLE, <governor evm address>)"
hyperdrive invoke src/GovTimelock.sol --at <timelock> --network $NET --account $ACCOUNT "grantRole($CANCELLER_ROLE, <governor evm address>)"
hyperdrive invoke src/GovTimelock.sol --at <timelock> --network $NET --account $ACCOUNT "renounceRole($ADMIN_ROLE, \$deployer)"
EOF
else
  for role in $PROPOSER_ROLE $CANCELLER_ROLE; do
    if view src/GovTimelock.sol GovTimelock "$TIMELOCK" "hasRole($role, $GOVERNOR_EVM)" | grep -q true; then
      echo "granted: $role"
    else
      invoke src/GovTimelock.sol GovTimelock "$TIMELOCK" "grantRole($role, $GOVERNOR_EVM)"
    fi
  done
  invoke src/GovTimelock.sol GovTimelock "$TIMELOCK" "renounceRole($ADMIN_ROLE, \$deployer)"
fi

say "6. Morpho Blue and the PoolManager: owner -> timelock ($TIMELOCK_EVM)"
if view src/IOwners.sol MorphoOwner $MORPHO "owner()" | grep -qi "$TIMELOCK_EVM"; then
  echo "Morpho Blue: owned by the timelock"
else
  invoke src/IOwners.sol MorphoOwner $MORPHO "setOwner($TIMELOCK_EVM)"
fi
if view src/IOwners.sol OwnedOwner $POOL_MANAGER "owner()" | grep -qi "$TIMELOCK_EVM"; then
  echo "PoolManager: owned by the timelock"
else
  invoke src/IOwners.sol OwnedOwner $POOL_MANAGER "transferOwnership($TIMELOCK_EVM)"
fi

say "next: holders lock STRK and delegate; a proposal (Morpho enableLltv 91.5%)"
cat <<EOF
hyperdrive starknet-invoke $STRK lock_and_delegate <your starknet address> <amount in wei> 0 --network $NET --account <you>
hyperdrive invoke src/HyperGovernor.sol --network $NET --account <you> 'propose([$MORPHO_EVM], [0], [0x4d98a93b0000000000000000000000000000000000000000000000000cb2bba6f17b8000], "Enable LLTV 91.5% on Morpho Blue")'
# after $VOTING_DELAY s: castVote(<id>, 1); after $VOTING_PERIOD s more: queue(...); after $TIMELOCK_DELAY s: execute(...)
# a STRK stream from the timelock: targets [$STRK_EVM, $STREAMS_EVM], calldatas
#   approve($STREAMS_EVM, rate * duration), create(<recipient>, $STRK_EVM, <rate per second>, <duration>)
EOF

if [ -n "$DRY" ]; then
  say "dry run: estimated total"
  python3 -c "import re,sys
t=sum(float(m) for m in re.findall(r'estimated (?:fee )?([0-9.]+) STRK', open(sys.argv[1]).read()))
print(f'{t:.4f} STRK estimated for the steps above that were simulated (nothing sent)')" "$LOG"
fi
