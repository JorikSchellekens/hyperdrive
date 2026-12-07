// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

// Code introspection of accounts and block.prevrandao against revm, in the
// cases where Starknet and the EVM agree: an address that is not a
// hyperdrive contract has no code (HD0140, HD0142), an account that sent
// a transaction hashes to keccak256("") (HD0141), and prevrandao is the
// block hash 10 blocks back on both of the runner's chains (HD0155).
// The contract's own code is the documented divergence and is not read.
contract Codes {
    bytes3 constant EIP7702_PREFIX = 0xef0100;

    event Seen(address who, uint256 len, bytes code);

    // Across's SpokePool: is `a` an EIP-7702 delegated account?
    function is7702(address a) external view returns (bool) {
        return bytes3(a.code) == EIP7702_PREFIX;
    }

    function codeOf(address a) external view returns (uint256, bytes memory) {
        bytes memory c = a.code;
        return (c.length, c);
    }

    function copy(address a, uint256 off, uint256 n) external view returns (bytes memory out) {
        out = new bytes(n);
        assembly {
            mstore(add(out, 32), not(0))
            extcodecopy(a, add(out, 32), off, n)
        }
    }

    function record(address a) external {
        emit Seen(a, a.code.length, a.code);
    }

    function senderHash() external view returns (bytes32) {
        return msg.sender.codehash;
    }

    function senderHasNoCode() external view returns (bool) {
        return msg.sender.codehash == keccak256("");
    }

    function randao() external view returns (uint256, uint256) {
        return (block.prevrandao, block.number);
    }
}
