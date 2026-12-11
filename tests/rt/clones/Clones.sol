// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

// The libraries are the released sources, unchanged (vendor/): OpenZeppelin
// Contracts 5.3.0 and 4.4.0 proxy/Clones.sol, Solady v0.1.27 LibClone.sol.
import {Clones} from "./vendor/oz-5.3.0/proxy/Clones.sol";
import {Clones as Clones4} from "./vendor/oz-4.4.0/proxy/Clones.sol";
import {LibClone} from "./vendor/solady-0.1.27/utils/LibClone.sol";

/// The implementation behind every clone: storage, an immutable, events,
/// custom errors, value and the clone's own code (immutable args).
contract Wallet {
    uint256 public immutable tag;
    address public owner;
    uint256 public count;

    event Inited(address indexed owner, address self, uint256 value);
    error NotOwner(address who);

    constructor(uint256 t) {
        tag = t;
    }

    function init(address o) external payable {
        require(owner == address(0), "already inited");
        owner = o;
        emit Inited(o, address(this), msg.value);
    }

    function bump() external returns (uint256) {
        if (msg.sender != owner) revert NotOwner(msg.sender);
        return ++count;
    }

    /// msg.sender, address(this), msg.value as the implementation's code sees them.
    function who() external payable returns (address, address, uint256) {
        return (msg.sender, address(this), msg.value);
    }

    function look() external view returns (address, uint256, uint256) {
        return (owner, count, tag);
    }

    /// A state change: fails in a static frame.
    function poke() external {
        count += 100;
    }

    /// OpenZeppelin 5.3: the immutable args after the 45 proxy bytes
    /// (extcodesize and extcodecopy of address(this)).
    function ozArgs() external view returns (bytes memory) {
        return Clones.fetchCloneArgs(address(this));
    }

    /// Solady: the same args (extcodesize - 0x2d, extcodecopy).
    function soladyArgs() external view returns (bytes memory) {
        return LibClone.argsOnClone(address(this));
    }

    function balance() external view returns (uint256) {
        return address(this).balance;
    }

    receive() external payable {}
}

/// Creates clones of `impl` with each library's functions and calls them.
contract Factory {
    address public immutable impl;
    address public last;

    event Cloned(address clone);

    constructor(address impl_) payable {
        impl = impl_;
    }

    function _done(address c) internal returns (address) {
        last = c;
        emit Cloned(c);
        return c;
    }

    // ---- creation, one per library function ----

    function oz5() external returns (address) {
        return _done(Clones.clone(impl));
    }

    function oz5Value(uint256 v) external payable returns (address) {
        return _done(Clones.clone(impl, v));
    }

    function oz5Det(bytes32 salt) external returns (address) {
        return _done(Clones.cloneDeterministic(impl, salt));
    }

    function oz5Predict(bytes32 salt) external view returns (address) {
        return Clones.predictDeterministicAddress(impl, salt);
    }

    function oz5Args(bytes calldata args) external returns (address) {
        return _done(Clones.cloneWithImmutableArgs(impl, args));
    }

    function oz5ArgsDet(bytes calldata args, bytes32 salt) external returns (address) {
        return _done(Clones.cloneDeterministicWithImmutableArgs(impl, args, salt));
    }

    function oz5ArgsPredict(bytes calldata args, bytes32 salt) external view returns (address) {
        return Clones.predictDeterministicAddressWithImmutableArgs(impl, args, salt);
    }

    function oz4() external returns (address) {
        return _done(Clones4.clone(impl));
    }

    function oz4Det(bytes32 salt) external returns (address) {
        return _done(Clones4.cloneDeterministic(impl, salt));
    }

    function solady() external returns (address) {
        return _done(LibClone.clone(impl));
    }

    function soladyDet(bytes32 salt) external returns (address) {
        return _done(LibClone.cloneDeterministic(impl, salt));
    }

    function soladyPredict(bytes32 salt) external view returns (address) {
        return LibClone.predictDeterministicAddress(impl, salt, address(this));
    }

    function push0() external returns (address) {
        return _done(LibClone.clone_PUSH0(impl));
    }

    function soladyArgs(bytes calldata args) external returns (address) {
        return _done(LibClone.clone(impl, args));
    }

    /// A clone of another address: one with no code.
    function cloneOf(address target) external returns (address) {
        return _done(Clones.clone(target));
    }

    /// A clone of the last clone: two hops to the implementation.
    function cloneLast() external returns (address) {
        return _done(Clones.clone(last));
    }

    // ---- calls through the last clone ----

    /// Wallet(last).bump() from this factory: not the owner, so the
    /// clone's revert data (NotOwner(factory)) comes back.
    function bumpLast() external returns (bool ok, bytes memory data) {
        (ok, data) = last.call(abi.encodeCall(Wallet.bump, ()));
    }

    function whoLast(uint256 v) external payable returns (bool ok, bytes memory data) {
        (ok, data) = last.call{value: v}(abi.encodeCall(Wallet.who, ()));
    }

    /// staticcall: a view works, a state change fails.
    function staticLast() external view returns (bool ok1, bytes memory d1, bool ok2, bytes memory d2) {
        (ok1, d1) = last.staticcall(abi.encodeCall(Wallet.look, ()));
        (ok2, d2) = last.staticcall(abi.encodeCall(Wallet.poke, ()));
    }

    /// delegatecall into the clone: the implementation's code runs on this
    /// factory's storage, with this frame's sender and value.
    function delegateLast() external payable returns (bool ok, bytes memory data) {
        (ok, data) = last.delegatecall(abi.encodeCall(Wallet.who, ()));
    }

    /// Plain value transfer with empty calldata: the implementation's receive.
    function payLast(uint256 v) external returns (bool ok, bytes memory data) {
        (ok, data) = last.call{value: v}("");
    }

    /// EXTCODESIZE, EXTCODEHASH and EXTCODECOPY of the clone, and its args
    /// as OpenZeppelin and Solady read them from outside.
    function codeLast() external view returns (uint256 size, bytes32 hash, bytes memory code) {
        address c = last;
        size = c.code.length;
        hash = c.codehash;
        code = c.code;
    }

    function argsLast() external view returns (bytes memory oz, bytes memory sol, bytes memory part) {
        address c = last;
        oz = Clones.fetchCloneArgs(c);
        sol = LibClone.argsOnClone(c);
        part = LibClone.argsOnClone(c, 1, 3);
    }

    receive() external payable {}
}
