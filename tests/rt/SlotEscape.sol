// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// A slot hash that is also returned: renaming it would change the return
/// value, so the contract keeps keccak256 slots (note HD0124 at the line).
contract SlotEscape {
    mapping(address => uint256) public counts;

    function bump(address who) external returns (bytes32 slot) {
        assembly ("memory-safe") {
            mstore(0, who)
            mstore(0x20, counts.slot)
            slot := keccak256(0, 0x40)
            sstore(slot, add(sload(slot), 1))
        }
    }
}
