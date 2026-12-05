// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// The bn254 pairing check (precompile 0x08, EIP-197): what Groth16 and
/// other zk-SNARK verifiers are built on.
contract Pairing {
    /// Raw call: success flag and output, compared byte for byte.
    function check(bytes memory input) external view returns (bool ok, bytes memory out) {
        (ok, out) = address(8).staticcall(input);
    }

    /// e(a1, b1) * e(a2, b2) == 1, the shape of a verifier's final check.
    function pair2(uint256[2] memory a1, uint256[4] memory b1, uint256[2] memory a2, uint256[4] memory b2)
        external
        view
        returns (bool)
    {
        uint256[12] memory input = [a1[0], a1[1], b1[0], b1[1], b1[2], b1[3], a2[0], a2[1], b2[0], b2[1], b2[2], b2[3]];
        uint256[1] memory out;
        bool success;
        assembly {
            success := staticcall(gas(), 8, input, 384, out, 32)
        }
        require(success, "pairing failed");
        return out[0] == 1;
    }
}
