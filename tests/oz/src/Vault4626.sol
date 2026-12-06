// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;
import {ERC20} from "@openzeppelin/contracts/token/ERC20/ERC20.sol";
import {ERC4626} from "@openzeppelin/contracts/token/ERC20/extensions/ERC4626.sol";
import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";
contract Asset is ERC20 { constructor() ERC20("A", "A") { _mint(msg.sender, 1e24); } }
contract Shares is ERC4626 { constructor(IERC20 a) ERC20("S", "S") ERC4626(a) {} }
