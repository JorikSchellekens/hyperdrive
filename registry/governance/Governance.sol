// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {HyperGovernor} from "src/HyperGovernor.sol";
import {GovTimelock} from "src/GovTimelock.sol";
import {TokenStreams} from "src/TokenStreams.sol";
import {ERC20} from "@openzeppelin/contracts/token/ERC20/ERC20.sol";
import {ERC20Votes} from "@openzeppelin/contracts/token/ERC20/extensions/ERC20Votes.sol";
import {EIP712} from "@openzeppelin/contracts/utils/cryptography/EIP712.sol";
import {Nonces} from "@openzeppelin/contracts/utils/Nonces.sol";

/// Stands in for vSTRK in Governance.scenario: an OpenZeppelin ERC20Votes
/// with vSTRK's clock (block timestamps, "mode=timestamp"), so the Governor
/// reads votes the way it reads VSTRKVotes on Starknet. Anyone may mint.
contract MockVotes is ERC20, EIP712, ERC20Votes {
    constructor() ERC20("Mock vSTRK", "mvSTRK") EIP712("Mock vSTRK", "1") {}

    function mint(address to, uint256 amount) external {
        _mint(to, amount);
    }

    function clock() public view override returns (uint48) {
        return uint48(block.timestamp);
    }

    // solhint-disable-next-line func-name-mixedcase
    function CLOCK_MODE() public pure override returns (string memory) {
        return "mode=timestamp";
    }

    function _update(address from, address to, uint256 value) internal override(ERC20, ERC20Votes) {
        super._update(from, to, value);
    }

    function nonces(address owner) public view override(Nonces) returns (uint256) {
        return super.nonces(owner);
    }
}

/// A token to stream (anyone may mint).
contract MockToken is ERC20 {
    constructor() ERC20("Stream Token", "STK") {}

    function mint(address to, uint256 amount) external {
        _mint(to, amount);
    }
}

/// Morpho Blue's owner interface (setOwner, enableLltv), for the scenario:
/// the timelock becomes the owner and a proposal enables an LLTV.
contract MockMorpho {
    address public owner;
    mapping(uint256 => bool) public isLltvEnabled;

    event SetOwner(address indexed newOwner);
    event EnableLltv(uint256 lltv);

    constructor() {
        owner = msg.sender;
    }

    function setOwner(address newOwner) external {
        require(msg.sender == owner, "not owner");
        require(newOwner != owner, "already set");
        owner = newOwner;
        emit SetOwner(newOwner);
    }

    function enableLltv(uint256 lltv) external {
        require(msg.sender == owner, "not owner");
        require(!isLltvEnabled[lltv], "already set");
        require(lltv < 1e18, "max LLTV exceeded");
        isLltvEnabled[lltv] = true;
        emit EnableLltv(lltv);
    }
}
