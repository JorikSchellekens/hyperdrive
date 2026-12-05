// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// Precompiles: ecrecover (0x01), sha256 (0x02), ripemd160 (0x03), identity (0x04),
/// modexp (0x05), bn254 ecAdd (0x06), ecMul (0x07),
/// blake2f (0x09).
contract Crypto {
    function recover(bytes32 h, uint8 v, bytes32 r, bytes32 s) external pure returns (address) {
        return ecrecover(h, v, r, s);
    }

    function digest(bytes calldata data) external pure returns (bytes32) {
        return sha256(data);
    }

    function ripemd(bytes calldata data) external pure returns (bytes20) {
        return ripemd160(data);
    }

    /// b^e mod m through precompile 0x05, as OpenZeppelin's Math.modExp does.
    function modExp(uint256 b, uint256 e, uint256 m) external view returns (bool ok, uint256 r) {
        (bool success, bytes memory out) = address(5).staticcall(abi.encode(32, 32, 32, b, e, m));
        ok = success;
        r = out.length == 32 ? abi.decode(out, (uint256)) : type(uint256).max;
    }

    /// Raw modexp input (lengths header, then base, exponent, modulus).
    function modExpRaw(bytes memory input) external view returns (bytes memory) {
        (bool success, bytes memory out) = address(5).staticcall(input);
        require(success, "modexp failed");
        return out;
    }

    /// bn254 point addition (0x06); ok is false for invalid points.
    function ecAdd(uint256 x1, uint256 y1, uint256 x2, uint256 y2)
        external view returns (bool ok, uint256 x, uint256 y)
    {
        (bool success, bytes memory out) = address(6).staticcall(abi.encode(x1, y1, x2, y2));
        if (success) (x, y) = abi.decode(out, (uint256, uint256));
        ok = success;
    }

    /// bn254 scalar multiplication (0x07).
    function ecMul(uint256 x, uint256 y, uint256 s) external view returns (bool ok, uint256 rx, uint256 ry) {
        (bool success, bytes memory out) = address(7).staticcall(abi.encode(x, y, s));
        if (success) (rx, ry) = abi.decode(out, (uint256, uint256));
        ok = success;
    }

    /// BLAKE2b compression (0x09); ok is false for malformed input.
    function blake2f(bytes memory input) external view returns (bool ok, bytes memory out) {
        (ok, out) = address(9).staticcall(input);
    }

    /// Copy through the identity precompile.
    function echo(bytes memory data) external view returns (bytes memory out) {
        out = new bytes(data.length);
        assembly {
            let ok := staticcall(gas(), 4, add(data, 32), mload(data), add(out, 32), mload(data))
            if iszero(ok) { revert(0, 0) }
        }
    }
}
