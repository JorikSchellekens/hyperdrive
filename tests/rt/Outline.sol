// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// Outlined functions (hd-lower outline.rs, rt::outline): the integration
/// test `outlined_functions_match_evm` runs the internal functions below in
/// an outline class, by library call, and compares every call with revm.
/// Each `o*` function crosses one part of the frame convention.
contract Outline {
    event Seen(uint256 indexed k, bytes data);
    error Bad(uint256 k, string why);

    mapping(uint256 => uint256) public slots;
    uint256 public total;

    // Memory in and out: reads the caller's array, allocates and fills a
    // new one the caller then reads, and moves the free memory pointer.
    function oMemory(uint256[] memory xs, uint256 k) internal pure returns (uint256[] memory out, bytes32 h) {
        out = new uint256[](xs.length + 1);
        for (uint256 i = 0; i < xs.length; i++) {
            out[i] = xs[i] * k + i;
        }
        out[xs.length] = k;
        h = keccak256(abi.encode(out));
    }

    // Storage, events, calldata and call value inside the outlined function.
    function oWorld(uint256 k, bytes memory data) internal returns (uint256) {
        slots[k] += msg.value + msg.data.length;
        total += k;
        emit Seen(k, data);
        return slots[k] + uint256(keccak256(data)) % 1000;
    }

    // Returndata: a call made inside, read by the caller afterwards.
    function oCall(uint256 k) internal view returns (uint256 got) {
        got = this.echo(k);
    }

    // Halts inside: return and stop end the whole call; reverts carry data.
    function oHalt(uint256 mode) internal pure returns (uint256) {
        if (mode == 1) {
            assembly {
                mstore(0, 0x1234)
                return(0, 32)
            }
        }
        if (mode == 2) {
            assembly {
                stop()
            }
        }
        if (mode == 3) {
            revert Bad(mode, "custom");
        }
        require(mode != 4, "required");
        if (mode == 5) {
            assembly {
                invalid()
            }
        }
        return mode * 7;
    }

    function echo(uint256 k) external pure returns (uint256) {
        return k + 1;
    }

    function memory_(uint256 n, uint256 k) external pure returns (uint256 sum, bytes32 h, uint256 len) {
        uint256[] memory xs = new uint256[](n);
        for (uint256 i = 0; i < n; i++) {
            xs[i] = i * i;
        }
        (uint256[] memory out, bytes32 hh) = oMemory(xs, k);
        // Memory the caller owned is unchanged; what the callee allocated is there.
        for (uint256 i = 0; i < out.length; i++) {
            sum += out[i];
        }
        uint256[] memory after_ = new uint256[](2);
        after_[0] = xs.length;
        after_[1] = sum;
        return (sum + after_[0] + xs[n - 1], hh, out.length);
    }

    function world(uint256 k, bytes calldata data) external payable returns (uint256 r, uint256 s) {
        r = oWorld(k, data);
        s = slots[k] + total;
    }

    function call(uint256 k) external view returns (uint256 got, uint256 size) {
        got = oCall(k);
        assembly {
            size := returndatasize()
        }
    }

    function halt(uint256 mode) external pure returns (uint256) {
        return oHalt(mode) + 1;
    }

    // Second callers, so that solc's optimizer keeps the functions above
    // as functions instead of inlining them into their only caller.
    function again(uint256 k, uint256 mode) external payable returns (uint256) {
        uint256 a = oCall(k);
        uint256 b = oHalt(mode);
        uint256 c = oWorld(k, abi.encodePacked(a, b));
        (uint256[] memory out,) = oMemory(new uint256[](k % 4), k);
        return a + b + c + out.length;
    }
}
