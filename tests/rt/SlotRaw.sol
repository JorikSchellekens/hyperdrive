// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// Raw slot access from calldata (extsload, as Uniswap v4 and others
/// expose): any slot can be named by its EVM number, so the contract keeps
/// keccak256 slots, with note HD0125 at the `sload`.
contract SlotRaw {
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;

    function set(address who, uint256 v) external {
        balanceOf[who] = v;
        allowance[who][msg.sender] = v + 1;
    }

    function extsload(bytes32 slot) external view returns (bytes32 value) {
        assembly ("memory-safe") {
            value := sload(slot)
        }
    }

    function slotOf(address who) public pure returns (bytes32) {
        return keccak256(abi.encode(who, uint256(0)));
    }

    /// balanceOf[who], read by its EVM slot number.
    function balanceVia(address who) external view returns (bytes32) {
        return this.extsload(slotOf(who));
    }
}
