// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// A child with a constructor argument that can make it revert.
contract Vaultlet {
    address public owner;
    uint256 public seeded;

    constructor(address owner_) payable {
        require(owner_ != address(0), "no owner");
        owner = owner_;
        seeded = msg.value;
    }

    function balance() external view returns (uint256) {
        return address(this).balance;
    }
}

/// Not payable: creating it with value fails.
contract Plain {
    constructor() {}
}

/// Salted deployment (CREATE2): addresses are predicted from the init code
/// hash, as Uniswap-style factories do, and must match the EVM's.
contract Deployer {
    event Deployed(address child, bytes32 salt);

    function deploy(bytes32 salt, address owner) external returns (address child) {
        child = address(new Vaultlet{salt: salt}(owner));
        emit Deployed(child, salt);
    }

    /// The same address, computed without deploying.
    function predict(bytes32 salt, address owner) external view returns (address) {
        bytes32 h = keccak256(abi.encodePacked(type(Vaultlet).creationCode, abi.encode(owner)));
        return address(uint160(uint256(keccak256(abi.encodePacked(bytes1(0xff), address(this), salt, h)))));
    }

    function initCodeHash(address owner) external pure returns (bytes32) {
        return keccak256(abi.encodePacked(type(Vaultlet).creationCode, abi.encode(owner)));
    }

    /// A failed salted deployment returns 0 instead of reverting.
    function tryDeploy(bytes32 salt, address owner) external returns (address child) {
        bytes memory init = abi.encodePacked(type(Vaultlet).creationCode, abi.encode(owner));
        assembly {
            child := create2(0, add(init, 32), mload(init), salt)
        }
    }

    receive() external payable {}

    /// Value sent along to the constructor.
    function seed(bytes32 salt, address owner) external payable returns (address) {
        return address(new Vaultlet{salt: salt, value: msg.value}(owner));
    }

    /// Value to a non-payable constructor (fails, refunded), or more than
    /// this contract has (fails before the nonce advances): 0 either way.
    function tryValue(uint256 v, bool payableChild) external returns (address child) {
        bytes memory init = payableChild
            ? abi.encodePacked(type(Vaultlet).creationCode, abi.encode(msg.sender))
            : type(Plain).creationCode;
        assembly {
            child := create(v, add(init, 32), mload(init))
        }
    }

    /// A plain `new` after failures: CREATE's nonce must count them too.
    function plain(address owner) external returns (address) {
        return address(new Vaultlet(owner));
    }
}
