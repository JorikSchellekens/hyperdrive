// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";
import {Ownable} from "@openzeppelin/contracts/access/Ownable.sol";

/// TEST FAUCET, NO VALUE. Holds a balance of one ERC20 and gives each caller
/// a fixed amount of it, at most once per period (on Starknet Sepolia: test
/// USDe for the Morpho Blue and Uniswap v4 apps).
///
/// Spec:
/// - constructor(token, amount, period): the deployer is the owner. The
///   faucet holds no tokens until someone transfers them to it.
/// - claim(): pays `amount` of `token` to msg.sender. Reverts
///   Cooldown(secondsLeft) when msg.sender claimed less than `period`
///   seconds ago, Empty(balance, amount) when the faucet holds less than
///   `amount`. Records the claim time before the transfer
///   (checks-effects-interactions), emits Claimed(msg.sender, amount).
/// - cooldown(who): seconds until `who` may claim again; 0 when it may claim
///   now (never claimed, or `period` has passed since its last claim).
/// - lastClaim(who): block timestamp of who's last claim, 0 for never.
///   Block timestamps are above 0 on Starknet and Ethereum, so 0 is free.
/// - setAmount(a), setPeriod(p): owner only; emit Configured(amount, period).
///   A new period applies to every account at once, including those in a
///   cooldown (their last claim time is kept, the wait is recomputed).
/// - withdraw(to, value): owner only; transfers `value` of `token` to `to`.
/// - A token transfer that returns false reverts TransferFailed(); one that
///   reverts passes its revert data through.
/// - transferOwnership, renounceOwnership: OpenZeppelin Ownable.
///
/// msg.sender is the address the contract sees: on Starknet the account's
/// low 160 bits (SPEC "Addresses: alias mode"), so the cooldown is per
/// account.
contract Faucet is Ownable {
    IERC20 public immutable token;
    uint256 public amount;
    uint256 public period;
    mapping(address => uint256) public lastClaim;

    event Claimed(address indexed to, uint256 amount);
    event Configured(uint256 amount, uint256 period);

    error Cooldown(uint256 secondsLeft);
    error Empty(uint256 balance, uint256 amount);
    error TransferFailed();

    constructor(IERC20 token_, uint256 amount_, uint256 period_) Ownable(msg.sender) {
        token = token_;
        amount = amount_;
        period = period_;
        emit Configured(amount_, period_);
    }

    /// Seconds until `who` may claim; 0 when it may claim now.
    function cooldown(address who) public view returns (uint256) {
        uint256 last = lastClaim[who];
        if (last == 0) return 0;
        uint256 elapsed = block.timestamp - last;
        return elapsed >= period ? 0 : period - elapsed;
    }

    function claim() external {
        uint256 left = cooldown(msg.sender);
        if (left != 0) revert Cooldown(left);
        uint256 a = amount;
        uint256 bal = token.balanceOf(address(this));
        if (bal < a) revert Empty(bal, a);
        lastClaim[msg.sender] = block.timestamp;
        _send(msg.sender, a);
        emit Claimed(msg.sender, a);
    }

    function setAmount(uint256 amount_) external onlyOwner {
        amount = amount_;
        emit Configured(amount_, period);
    }

    function setPeriod(uint256 period_) external onlyOwner {
        period = period_;
        emit Configured(amount, period_);
    }

    function withdraw(address to, uint256 value) external onlyOwner {
        _send(to, value);
    }

    function _send(address to, uint256 value) private {
        if (!token.transfer(to, value)) revert TransferFailed();
    }
}
