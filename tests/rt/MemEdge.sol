// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// Edge cases of the runtime's memory paths (keccak256, calldatacopy, mcopy,
/// return and revert at every alignment of offset and length) and of its
/// shifts (every shift amount). Each
/// function folds its results into one word, so a scenario compares
/// thousands of cases between Cairo and the EVM at once.
contract MemEdge {
    /// Fill 256 bytes at `base` with distinct bytes.
    function fill(uint256 base) internal pure {
        assembly {
            for { let i := 0 } lt(i, 8) { i := add(i, 1) } {
                mstore(0, add(i, 0x1234))
                mstore(add(base, mul(i, 32)), keccak256(0, 32))
            }
        }
    }

    /// keccak256(base + o, n) for o < maxOff, n < maxLen.
    function hashes(uint256 maxOff, uint256 maxLen) external pure returns (uint256 acc) {
        uint256 base;
        assembly { base := mload(0x40) }
        fill(base);
        assembly {
            for { let o := 0 } lt(o, maxOff) { o := add(o, 1) } {
                for { let n := 0 } lt(n, maxLen) { n := add(n, 1) } {
                    acc := add(mul(acc, 31), keccak256(add(base, o), n))
                }
            }
        }
    }

    /// calldatacopy into a pre-filled region at every dst alignment, from
    /// source offsets around the start and the end of calldata.
    function copies(bytes calldata data) external pure returns (uint256 acc) {
        uint256 base;
        assembly { base := mload(0x40) }
        uint256 e = msg.data.length + data.length * 0;
        uint256[13] memory srcs = [uint256(0), 1, 5, 15, 16, 17, 30, e - 17, e - 16, e - 15, e - 1, e, e + 3];
        uint256[12] memory lens = [uint256(0), 1, 7, 15, 16, 17, 31, 32, 33, 47, 48, 50];
        for (uint256 d = 0; d < 18; d++) {
            for (uint256 s = 0; s < 13; s++) {
                for (uint256 l = 0; l < 12; l++) {
                    uint256 src = srcs[s];
                    uint256 len = lens[l];
                    assembly {
                        let p := add(base, 0x400)
                        mstore(p, not(0))
                        mstore(add(p, 32), not(0))
                        mstore(add(p, 64), not(0))
                        mstore(add(p, 96), not(0))
                        calldatacopy(add(p, d), src, len)
                        acc := add(mul(acc, 31), add(mload(p), add(mul(mload(add(p, 32)), 3), add(mul(mload(add(p, 64)), 7), mload(add(p, 96))))))
                    }
                }
            }
        }
    }

    /// mcopy within a filled region, overlapping in both directions.
    function moves() external pure returns (uint256 acc) {
        uint256 base;
        assembly { base := mload(0x40) }
        uint256[8] memory lens = [uint256(0), 1, 15, 16, 17, 32, 33, 64];
        for (uint256 d = 0; d < 18; d++) {
            for (uint256 s = 0; s < 18; s += 3) {
                for (uint256 l = 0; l < 8; l++) {
                    fill(base);
                    uint256 len = lens[l];
                    assembly {
                        mcopy(add(base, add(32, d)), add(base, add(32, s)), len)
                        acc := add(mul(acc, 31), add(mload(add(base, 32)), add(mul(mload(add(base, 64)), 3), mul(mload(add(base, 96)), 7))))
                    }
                }
            }
        }
    }

    /// shl, shr, sar and byte for every shift amount 0..260 (and 2^128, 2^255).
    function shifts(uint256 x) external pure returns (uint256 acc) {
        assembly {
            for { let s := 0 } lt(s, 261) { s := add(s, 1) } {
                acc := add(mul(acc, 31), xor(shl(s, x), mul(shr(s, x), 3)))
                acc := add(mul(acc, 31), xor(sar(s, x), mul(byte(s, x), 5)))
            }
            acc := add(acc, add(shl(shl(128, 1), x), shr(shl(255, 1), x)))
        }
    }

    /// return(base + o, n) of the filled region.
    function ret(uint256 o, uint256 n) external pure returns (bytes memory) {
        uint256 base;
        assembly { base := mload(0x40) }
        fill(base);
        assembly { return(add(base, o), n) }
    }

    /// revert(base + o, n) of the filled region.
    function rev(uint256 o, uint256 n) external pure {
        uint256 base;
        assembly { base := mload(0x40) }
        fill(base);
        assembly { revert(add(base, o), n) }
    }
}
