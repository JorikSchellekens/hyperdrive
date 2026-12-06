// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// Typed entry points against `__evm_call`: every call in the scenario also
/// runs through the typed entry point (the runner compares results, revert
/// data and events). Static signatures take the in-class fast path
/// (rt::abi::fast_calldata/fast_decode); bytesN (N < 32), bytes, string
/// and dynamic arrays take the HdAbi codec.
contract TypedAbi {
    struct Pair {
        int64 a;
        uint32 b;
    }

    event Seen(address indexed who, int128 v);

    address public last;

    // op 3: intN, N <= 128, both signs and both ends of the range.
    function small(int8 a, int64 b, int128 c) external pure returns (int8, int64, int128) {
        return (-a, b / 2, c);
    }

    // op 2: int256 two's complement, uint256 and bytes32.
    function wide(int256 a, uint256 b, bytes32 c) external pure returns (int256, uint256, bytes32) {
        return (a - 1, b ^ 1, c);
    }

    // op 7: fixed arrays, nested, then a value after them.
    function fixedArrays(uint16[3] calldata x, int8[2][2] calldata y, bool z) external pure returns (int32[2] memory, bool) {
        return ([int32(int16(x[0])) - int32(int16(x[2])), int32(y[1][0]) + y[0][1]], !z);
    }

    // Structs flatten to their fields.
    function swap(Pair calldata p) external pure returns (Pair memory) {
        return Pair(-p.a, p.b + 1);
    }

    // op 5: address arguments are aliased; results are the 160-bit value.
    function remember(address who, int128 v) external returns (address) {
        require(v != 0, "zero");
        last = who;
        emit Seen(who, v);
        return msg.sender;
    }

    // HdAbi: bytesN with N < 32 and dynamic types.
    function short(bytes4 a, bytes20 b) external pure returns (bytes4, bytes20) {
        return (a ^ 0xffffffff, b);
    }

    function dyn(string calldata s, int8[] calldata xs) external pure returns (uint256, int256) {
        int256 t = 0;
        for (uint256 i = 0; i < xs.length; i++) t += xs[i];
        return (bytes(s).length, t);
    }

    error Bad(int16 code);

    function fail(int16 code) external pure returns (uint8) {
        if (code < 0) revert Bad(code);
        return uint8(uint16(code));
    }
}
