// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// Micro-benchmarks: one EVM operation per function, loops with n = 0 and
/// n = k so the per-iteration cost is (steps(k) - steps(0)) / k.
contract Ops {
    uint256 public x;
    mapping(address => uint256) public bal;
    event Ping(address indexed from, uint256 value);

    function noop() external {}

    function load() external view returns (uint256) {
        return x;
    }

    function store(uint256 v) external {
        x = v;
    }

    function mapRead(address a) external view returns (uint256) {
        return bal[a];
    }

    function mapWrite(address a, uint256 v) external {
        bal[a] = v;
    }

    function sender() external view returns (address) {
        return msg.sender;
    }

    function ping(uint256 v) external {
        emit Ping(msg.sender, v);
    }

    /// n keccak256 of 64 bytes (a mapping slot's preimage).
    function hashes(uint256 n) external pure returns (bytes32 h) {
        for (uint256 i = 0; i < n; i++) {
            h = keccak256(abi.encode(h, i));
        }
    }

    /// n checked u256 multiply-adds.
    function arith(uint256 n) external pure returns (uint256 acc) {
        acc = 1;
        for (uint256 i = 0; i < n; i++) {
            unchecked {
                acc = acc * 6364136223846793005 + i;
            }
        }
    }

    /// n memory word writes and reads.
    function mem(uint256 n) external pure returns (uint256 s) {
        uint256[] memory a = new uint256[](n);
        for (uint256 i = 0; i < n; i++) {
            a[i] = i;
        }
        for (uint256 i = 0; i < n; i++) {
            s += a[i];
        }
    }

    /// n storage reads of one slot (warm on the EVM).
    function loads(uint256 n) external view returns (uint256 s) {
        for (uint256 i = 0; i < n; i++) {
            s += x;
        }
    }
}
