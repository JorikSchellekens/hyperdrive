// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

// blockhash (HD0153) against revm: the EVM's 256-block window, and blocks
// Starknet serves (at least 10 behind the current one). Seaport 1.6 reads
// blockhash; this is its regression test (scripts/survey/repros/blockhash).
contract BlockHash {
    event Seen(uint256 n, bytes32 h);

    function hashOf(uint256 n) external view returns (bytes32) {
        return blockhash(n);
    }

    function recent() external view returns (bytes32, uint256) {
        return (blockhash(block.number - 10), block.number);
    }

    function record(uint256 n) external {
        emit Seen(n, blockhash(n));
    }
}
