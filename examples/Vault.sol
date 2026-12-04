// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

interface IERC20 {
    function transferFrom(address from, address to, uint256 amount) external returns (bool);
    function transfer(address to, uint256 amount) external returns (bool);
}

/// A deliberately "environment-heavy" contract: it touches most of the
/// places where Ethereum and Starknet differ, to show `hyperdrive check`.
contract Vault {
    IERC20 public constant WETH = IERC20(0xC02aaA39b223FE8D0A0e5C4F27eAD9083C756Cc2);

    mapping(address => uint256) public balanceOf;
    mapping(address => uint256) public unlockAt;
    uint256 public constant LOCK = 1 days;

    event Deposited(address indexed who, uint256 amount);

    modifier nonReentrant() {
        assembly {
            if tload(0) { revert(0, 0) }
            tstore(0, 1)
        }
        _;
        assembly {
            tstore(0, 0)
        }
    }

    function deposit(uint256 amount) external nonReentrant {
        require(msg.sender.code.length == 0, "no contracts");
        WETH.transferFrom(msg.sender, address(this), amount);
        balanceOf[msg.sender] += amount;
        unlockAt[msg.sender] = block.timestamp + LOCK;
        emit Deposited(msg.sender, amount);
    }

    function withdraw(uint256 amount) external nonReentrant {
        require(block.timestamp >= unlockAt[msg.sender], "locked");
        balanceOf[msg.sender] -= amount;
        try WETH.transfer(msg.sender, amount) returns (bool ok) {
            require(ok, "transfer failed");
        } catch {
            balanceOf[msg.sender] += amount;
        }
    }
}
