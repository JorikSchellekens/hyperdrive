// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";
import {SafeERC20} from "@openzeppelin/contracts/token/ERC20/utils/SafeERC20.sol";

/// Cancellable token streams: a payer locks `ratePerSecond * duration`
/// tokens and the recipient can withdraw them as they accrue, linearly
/// over `duration` seconds from creation. With a Governor, the payer is
/// its timelock: a proposal approves this contract on the token and calls
/// `create`.
///
/// Spec, for a stream s created at time t0:
///   - streamed(s, t) = s.rate * (min(t, s.stop) - t0), where s.stop starts
///     at t0 + duration. The deposit is s.rate * duration.
///   - withdrawable(s, t) = streamed(s, t) - s.withdrawn.
///   - create(recipient, token, rate, duration): payer = msg.sender; pulls
///     rate * duration from the payer with transferFrom; recipient != 0,
///     rate > 0, duration > 0. Returns the stream id (0, 1, 2, ...).
///   - withdraw(id): only the recipient; transfers withdrawable(s, now) to
///     the recipient. The recipient sends the transaction, so on Starknet
///     a native token (STRK through its adapter) pays the recipient's
///     account.
///   - cancel(id): only the payer, once, before s.stop; sets s.stop = now
///     and refunds s.rate * (old stop - now) to the payer. What has accrued
///     stays withdrawable by the recipient (cancel never pays the
///     recipient: on Starknet an account other than the transaction's
///     cannot be paid through a native-token adapter).
///   - Invariant: the contract holds, per token, at least the sum over its
///     streams of s.rate * (s.stop - t0) - s.withdrawn.
contract TokenStreams {
    using SafeERC20 for IERC20;

    struct Stream {
        address payer;
        address recipient;
        IERC20 token;
        uint128 ratePerSecond;
        uint64 start;
        uint64 stop;
        uint256 withdrawn;
    }

    Stream[] internal _streams;

    event StreamCreated(
        uint256 indexed id, address indexed payer, address indexed recipient, address token, uint256 ratePerSecond, uint64 start, uint64 stop
    );
    event Withdrawn(uint256 indexed id, address indexed recipient, uint256 amount);
    event Cancelled(uint256 indexed id, uint256 refunded, uint256 accrued);

    error BadStream();
    error NoStream(uint256 id);
    error NotRecipient(uint256 id);
    error NotPayer(uint256 id);
    error Ended(uint256 id);

    function create(address recipient, IERC20 token, uint128 ratePerSecond, uint64 duration) external returns (uint256 id) {
        if (recipient == address(0) || ratePerSecond == 0 || duration == 0) revert BadStream();
        uint64 start = uint64(block.timestamp);
        uint64 stop = start + duration;
        id = _streams.length;
        _streams.push(Stream(msg.sender, recipient, token, ratePerSecond, start, stop, 0));
        token.safeTransferFrom(msg.sender, address(this), uint256(ratePerSecond) * duration);
        emit StreamCreated(id, msg.sender, recipient, address(token), ratePerSecond, start, stop);
    }

    function streams(uint256 id) external view returns (Stream memory) {
        return _get(id);
    }

    function count() external view returns (uint256) {
        return _streams.length;
    }

    function streamed(uint256 id) public view returns (uint256) {
        Stream storage s = _get(id);
        uint64 t = uint64(block.timestamp) < s.stop ? uint64(block.timestamp) : s.stop;
        return uint256(s.ratePerSecond) * (t - s.start);
    }

    function withdrawable(uint256 id) public view returns (uint256) {
        return streamed(id) - _get(id).withdrawn;
    }

    function withdraw(uint256 id) external returns (uint256 amount) {
        Stream storage s = _get(id);
        if (msg.sender != s.recipient) revert NotRecipient(id);
        amount = withdrawable(id);
        s.withdrawn += amount;
        s.token.safeTransfer(s.recipient, amount);
        emit Withdrawn(id, s.recipient, amount);
    }

    function cancel(uint256 id) external returns (uint256 refunded) {
        Stream storage s = _get(id);
        if (msg.sender != s.payer) revert NotPayer(id);
        uint64 t = uint64(block.timestamp);
        if (t >= s.stop) revert Ended(id);
        refunded = uint256(s.ratePerSecond) * (s.stop - t);
        s.stop = t;
        s.token.safeTransfer(s.payer, refunded);
        emit Cancelled(id, refunded, streamed(id) - s.withdrawn);
    }

    function _get(uint256 id) internal view returns (Stream storage) {
        if (id >= _streams.length) revert NoStream(id);
        return _streams[id];
    }
}
