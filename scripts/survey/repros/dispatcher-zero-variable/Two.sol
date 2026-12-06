// SPDX-License-Identifier: MIT
pragma solidity ^0.8.13;

// From the M12a survey: 11 contracts do not split (Permit2, Morpho Blue,
// USDe, sUSDe, GHO, ENA, ONDO, LayerZero EndpointV2, Universal Router 1.2,
// Pudgy Penguins, Azuki). The class split (hd-lower split.rs, is_dispatch)
// looks for `switch shr(224, calldataload(0))`; the Yul optimizer often
// binds the 0 to a variable and emits `let _2 := 0 ... switch shr(224,
// calldataload(_2))`, so `build` reports "no selector dispatcher to split
// by" and leaves one oversized class. Older solc does this even for this
// two-function contract; solc 0.8.38 does it for LayerZero EndpointV2.
//
//   hyperdrive --solc 0.8.17 yul Two.sol | grep 'shr(224'   # calldataload(_2)
//   hyperdrive --solc 0.8.38 yul Two.sol | grep 'shr(224'   # calldataload(0)
contract Two {
    uint256 public a;
    uint256 public b;

    function setA(uint256 x) external {
        a = x;
    }

    function setB(uint256 x) external {
        b = x;
    }
}
