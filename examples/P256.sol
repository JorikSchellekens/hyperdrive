// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// P256VERIFY (EIP-7951, precompile 0x100): secp256r1 signatures, as made by
/// passkeys and secure enclaves.
contract P256 {
    function verify(bytes32 h, bytes32 r, bytes32 s, bytes32 x, bytes32 y) external view returns (bool) {
        (bool ok, bytes memory out) = address(0x100).staticcall(abi.encode(h, r, s, x, y));
        return ok && out.length == 32 && abi.decode(out, (uint256)) == 1;
    }

    /// The raw call: success flag and output.
    function raw(bytes memory input) external view returns (bool ok, bytes memory out) {
        (ok, out) = address(0x100).staticcall(input);
    }
}
