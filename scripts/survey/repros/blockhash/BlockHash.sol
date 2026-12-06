// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

// From the M12a survey (Seaport 1.6). `check` reports blockhash as HD0153,
// divergent, so it can be acknowledged; `build` then failed in the lowering
// (`blockhash` is not supported by the lowering yet). Fixed: rt::env::blockhash
// (get_block_hash_syscall), tested against revm in tests/rt/blockhash. Note
// that blockhash(block.number - 1) is always 0 on Starknet (HD0153).
// Repro: cd scripts/survey/repros/blockhash && hyperdrive build BlockHash.sol
contract BlockHash {
    function previous() external view returns (bytes32) {
        return blockhash(block.number - 1);
    }
}
