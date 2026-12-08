// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// Two contracts with a mapping at slot 0, one with Poseidon storage slots
/// (HD0123) and one that keeps keccak256 slots because it returns a slot
/// hash (HD0124). The same account's entry has the same EVM slot in both;
/// `diff` must rename it only in the Poseidon contract.
contract PoseidonSlots {
    mapping(address => uint256) public bal;

    function set(uint256 v) external {
        bal[msg.sender] = v;
    }
}

contract KeccakSlots {
    mapping(address => uint256) public bal;

    function set(uint256 v) external {
        bal[msg.sender] = v;
    }

    /// The entry's slot and value, read by slot.
    function raw(address a) external view returns (bytes32 s, uint256 v) {
        assembly {
            mstore(0, a)
            mstore(0x20, 0)
            s := keccak256(0, 0x40)
            v := sload(s)
        }
    }
}
