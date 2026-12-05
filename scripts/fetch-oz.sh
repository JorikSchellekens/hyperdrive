#!/bin/sh
# Fetch OpenZeppelin Contracts v5.1.0 for the tests/oz project, then run it:
#   scripts/fetch-oz.sh && hyperdrive test tests/oz
set -eu
dir="$(cd "$(dirname "$0")/.." && pwd)/tests/oz/lib/openzeppelin-contracts"
if [ -d "$dir" ]; then
    echo "already present: $dir"
    exit 0
fi
git -c advice.detachedHead=false clone --quiet --depth 1 --branch v5.1.0 https://github.com/OpenZeppelin/openzeppelin-contracts "$dir"
echo "fetched OpenZeppelin v5.1.0 into $dir"
