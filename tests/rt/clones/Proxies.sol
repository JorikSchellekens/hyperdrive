// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

// The proxy libraries are the released sources, unchanged (vendor/):
// 0xSplits v2 Clone.sol (splits-contracts-monorepo 23e9ef6), wighawag
// ClonesWithImmutableArgs and Clone.sol at 96f7855 (the commit Ajna pins),
// the ERC-6551 reference registry (da16a63), Euler's MetaProxyDeployer
// (euler-vault-kit 93a1de4) and Solady v0.1.27 LibClone's ERC-1967 proxy.
import {Clone as SplitsClone} from "./vendor/splits-v2-23e9ef6/libraries/Clone.sol";
import {ClonesWithImmutableArgs} from "./vendor/cwia-96f7855/ClonesWithImmutableArgs.sol";
import {Clone as CwiaClone} from "./vendor/cwia-96f7855/Clone.sol";
import {ERC6551Registry} from "./vendor/erc6551-da16a63/ERC6551Registry.sol";
import {MetaProxyDeployer} from "./vendor/euler-evk-93a1de4/GenericFactory/MetaProxyDeployer.sol";
import {LibClone} from "./vendor/solady-0.1.27/utils/LibClone.sol";

/// The implementation behind every proxy: storage, events, custom errors,
/// value, the proxy's appended calldata (CWIA args, meta proxy metadata),
/// its code (the ERC-6551 footer) and an ERC-1967 implementation slot.
contract Impl is CwiaClone {
    bytes32 internal constant SLOT = 0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc;

    uint256 public count;
    address public owner;

    event Bumped(address indexed by, uint256 count);
    error NotOwner(address who);

    function init(address o) external payable {
        owner = o;
    }

    function bump() external returns (uint256) {
        if (owner != address(0) && msg.sender != owner) revert NotOwner(msg.sender);
        count += 1;
        emit Bumped(msg.sender, count);
        return count;
    }

    function who() external payable returns (address sender, uint256 value, address self, uint256 bal) {
        return (msg.sender, msg.value, address(this), address(this).balance);
    }

    function size() external view returns (uint256) {
        return msg.data.length;
    }

    /// wighawag Clone: the args after the calldata.
    function cwia() external pure returns (address a, uint256 u, uint64 x) {
        return (_getArgAddress(0), _getArgUint256(20), _getArgUint64(52));
    }

    /// Euler-style meta proxy: the last 40 bytes of the calldata.
    function meta() external pure returns (bytes memory) {
        return msg.data[msg.data.length - 40:];
    }

    /// ERC-6551 account: the footer of its own code (ERC6551AccountLib.token).
    function token() external view returns (uint256 chainId, address tokenContract, uint256 tokenId) {
        bytes memory footer = new bytes(0x60);
        assembly {
            extcodecopy(address(), add(footer, 0x20), 0x4d, 0x60)
        }
        return abi.decode(footer, (uint256, address, uint256));
    }

    function implementation() external view returns (address i) {
        bytes32 s = SLOT;
        assembly {
            i := sload(s)
        }
    }

    function upgradeTo(address i) external {
        bytes32 s = SLOT;
        assembly {
            sstore(s, i)
        }
    }

    receive() external payable {}
}

/// An upgrade for the ERC-1967 proxy.
contract Impl2 {
    uint256 public count;

    function version() external pure returns (uint256) {
        return 2;
    }

    function bump() external returns (uint256) {
        count += 10;
        return count;
    }
}

contract Factory is MetaProxyDeployer {
    address public immutable impl;
    address public last;

    event Made(address proxy);

    constructor(address impl_) {
        impl = impl_;
    }

    function made(address p) internal returns (address) {
        last = p;
        emit Made(p);
        return p;
    }

    // ---- creation --------------------------------------------------------

    function splits(bytes32 salt) external returns (address) {
        return made(SplitsClone.cloneDeterministic(impl, salt));
    }

    function splitsPredict(bytes32 salt) external view returns (address) {
        return SplitsClone.predictDeterministicAddress(impl, salt, address(this));
    }

    function cwia(address a, uint256 u, uint64 x) external returns (address) {
        return made(ClonesWithImmutableArgs.clone(impl, abi.encodePacked(a, u, x)));
    }

    function meta(bytes calldata md) external returns (address) {
        return made(deployMetaProxy(impl, md));
    }

    function erc1967() external payable returns (address) {
        return made(LibClone.deployERC1967(msg.value, impl));
    }

    function erc1967Det(bytes32 salt) external returns (address) {
        (, address p) = LibClone.createDeterministicERC1967(impl, salt);
        return made(p);
    }

    /// Solady sends the value to an existing proxy with a zero-length
    /// call whose offsets are `codesize()`.
    function erc1967DetPay(bytes32 salt) external payable returns (bool already, address p) {
        (already, p) = LibClone.createDeterministicERC1967(msg.value, impl, salt);
        made(p);
    }

    function erc1967Predict(bytes32 salt) external view returns (address) {
        return LibClone.predictDeterministicAddressERC1967(impl, salt, address(this));
    }

    // ---- calls to the last proxy ----------------------------------------

    function pay() external payable returns (bool ok, uint256 bal) {
        (ok,) = last.call{value: msg.value}("");
        bal = last.balance;
    }

    function staticEmpty() external view returns (bool ok, bytes memory ret) {
        (ok, ret) = last.staticcall("");
    }

    function delegateLast(bytes calldata data) external returns (bool ok, bytes memory ret) {
        (ok, ret) = last.delegatecall(data);
    }

    function code() external view returns (uint256 n, bytes32 h, bytes memory c) {
        address p = last;
        return (p.code.length, p.codehash, p.code);
    }

    receive() external payable {}
}
