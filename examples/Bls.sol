// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// bls12-381 precompiles (EIP-2537): what BLS signature verification and
/// beacon-chain light clients are built on.
contract Bls {
    /// Raw call to precompile `addr`: success flag and output.
    function call(uint8 addr, bytes memory input) external view returns (bool ok, bytes memory out) {
        (ok, out) = address(uint160(addr)).staticcall(input);
    }
}
