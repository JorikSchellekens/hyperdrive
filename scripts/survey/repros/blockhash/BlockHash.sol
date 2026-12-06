// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

// From the M12a survey (Seaport 1.6). `check` reports blockhash as HD0153,
// divergent, so it can be acknowledged; `build` then fails in the lowering:
//   error: lowering BlockHash: `blockhash` is not supported by the lowering yet
// Repro: cd scripts/survey/repros/blockhash && hyperdrive build BlockHash.sol
contract BlockHash {
    function previous() external view returns (bytes32) {
        return blockhash(block.number - 1);
    }
}
