// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// Seaport 1.6's transient-storage probe (src/lib/ReentrancyGuard.sol and
/// seaport-types ConsiderationConstants), with the same constants and
/// assembly: the constructor creates the 10-byte init code
/// 0x6002601e613d5c3d52f3 with create(0, 22, 10), whose runtime code is
/// RETURNDATASIZE TLOAD (STOP), staticcalls it and uses TSTORE for its
/// reentrancy guard if that call succeeded. hyperdrive deploys the shared
/// class HdTloadProbe for that init code (rt::create::known_init).
contract TloadProbe {
    uint256 constant _TLOAD_TEST_PAYLOAD = 0x6002_601e_613d5c_3d_52_f3;
    uint256 constant _TLOAD_TEST_PAYLOAD_LENGTH = 0x0a;
    uint256 constant _TLOAD_TEST_PAYLOAD_OFFSET = 0x16;
    uint256 constant _REENTRANCY_GUARD_SLOT = 0x929eee14;
    uint256 constant _NOT_ENTERED_SSTORE = 1;

    error TloadTestContractDeploymentFailed();

    bool private immutable _tstoreInitialSupport;
    address private immutable _tloadTestContract;

    uint256 public entered;

    constructor() {
        address tloadTestContract = _prepareTloadTest();
        if (tloadTestContract == address(0)) {
            revert TloadTestContractDeploymentFailed();
        }
        bool tstoreInitialSupport = _testTload(tloadTestContract);
        _tstoreInitialSupport = tstoreInitialSupport;
        _tloadTestContract = tloadTestContract;
        if (!tstoreInitialSupport) {
            assembly {
                sstore(_REENTRANCY_GUARD_SLOT, _NOT_ENTERED_SSTORE)
            }
        }
    }

    function initialSupport() external view returns (bool) {
        return _tstoreInitialSupport;
    }

    function testContract() external view returns (address) {
        return _tloadTestContract;
    }

    /// `_testTload` again (Seaport's `__activateTstore` does this).
    function probe() external view returns (bool) {
        return _testTload(_tloadTestContract);
    }

    /// A plain call with calldata: also succeeds with no return data.
    function callProbe(bytes calldata data) external returns (bool ok, uint256 n) {
        bytes memory ret;
        (ok, ret) = _tloadTestContract.call(data);
        n = ret.length;
    }

    /// delegatecall: the probe's code in this contract's context.
    function delegateProbe() external returns (bool ok, uint256 n) {
        bytes memory ret;
        (ok, ret) = _tloadTestContract.delegatecall("");
        n = ret.length;
    }

    /// A second probe from the runtime: the next CREATE address.
    function another() external returns (address a) {
        a = _prepareTloadTest();
    }

    /// Seaport's guard with TSTORE (tstore support from deployment): set,
    /// call back into this contract (the inner call fails on the guard),
    /// clear.
    function guarded(bool reenter) external returns (bool inner) {
        assembly {
            if tload(_REENTRANCY_GUARD_SLOT) {
                mstore(0, 0x7fa8a987)
                revert(0x1c, 0x04)
            }
            tstore(_REENTRANCY_GUARD_SLOT, 1)
        }
        if (reenter) {
            (inner, ) = address(this).call(abi.encodeCall(this.guarded, (false)));
        }
        entered += 1;
        assembly {
            tstore(_REENTRANCY_GUARD_SLOT, 0)
        }
    }

    function _prepareTloadTest() private returns (address contractAddress) {
        assembly {
            mstore(0, _TLOAD_TEST_PAYLOAD)
            contractAddress := create(0, _TLOAD_TEST_PAYLOAD_OFFSET, _TLOAD_TEST_PAYLOAD_LENGTH)
        }
    }

    function _testTload(address tloadTestContract) private view returns (bool ok) {
        (ok, ) = tloadTestContract.staticcall{ gas: gasleft() / 10 }("");
    }
}
