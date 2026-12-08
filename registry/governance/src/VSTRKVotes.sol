// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {IERC5805} from "@openzeppelin/contracts/interfaces/IERC5805.sol";
import {SafeCast} from "@openzeppelin/contracts/utils/math/SafeCast.sol";

/// vSTRK, Starknet's locked-STRK voting token (a native Cairo contract,
/// OpenZeppelin Cairo ERC20Votes), as the Solidity side sees it through
/// hyperdrive's generated adapter (hyperdrive.toml, link VSTRK). The adapter
/// calls the snake_case entry points: `getPastVotes` -> `get_past_votes`,
/// `numCheckpoints` -> `num_checkpoints`. Timepoints are Unix seconds (u64):
/// vSTRK's checkpoints are keyed by block timestamp (measured on Sepolia:
/// the key of a checkpoint equals the timestamp of the block that wrote
/// it), and a lookup at or after the current timestamp reverts with
/// "Votes: future Lookup".
///
/// STRK holders get votes by locking: `lock_and_delegate(delegatee, amount)`
/// on the STRK token, or `lock(amount)` then `delegate(delegatee)` on vSTRK.
/// Locked STRK comes back with `unlock(amount)` on vSTRK.
interface IVSTRK {
    function getVotes(address account) external view returns (uint256);
    function getPastVotes(address account, uint64 timepoint) external view returns (uint256);
    function getPastTotalSupply(uint64 timepoint) external view returns (uint256);
    function delegates(address account) external view returns (address);
    function numCheckpoints(address account) external view returns (uint32);
    function balanceOf(address account) external view returns (uint256);
    function totalSupply() external view returns (uint256);
}

/// vSTRK as an ERC-5805 votes source for an OpenZeppelin Governor
/// (GovernorVotes). It reads vSTRK and adds the ERC-6372 clock vSTRK does
/// not have:
///
///   clock()       = block.timestamp, as vSTRK keys its checkpoints
///   CLOCK_MODE()  = "mode=timestamp"
///   getVotes(a)                = vSTRK get_votes(a)
///   getPastVotes(a, t)         = vSTRK get_past_votes(a, t), for t < clock()
///   getPastTotalSupply(t)      = vSTRK get_past_total_supply(t), for t < clock()
///   delegates(a)               = vSTRK delegates(a)
///
/// A future timepoint (t >= clock()) reverts with ERC5805FutureLookup, as
/// OpenZeppelin's Votes does. Delegation is not possible through this
/// contract (vSTRK would see this contract as the delegator): `delegate` and
/// `delegateBySig` revert with DelegateOnVSTRK. An account address maps to
/// its Starknet account through the adapter: a voter is the transaction's
/// account, so the Governor reads that account's vSTRK votes.
contract VSTRKVotes is IERC5805 {
    /// vSTRK on Starknet Sepolia, at the low 160 bits of
    /// 0x035c332b8de00874e702b4831c84b22281fb3246f714475496d74e644f35d492.
    IVSTRK public constant VSTRK = IVSTRK(0x1C84b22281Fb3246f714475496d74E644f35D492);

    error ERC5805FutureLookup(uint256 timepoint, uint48 clock);
    error DelegateOnVSTRK();

    function clock() public view returns (uint48) {
        return SafeCast.toUint48(block.timestamp);
    }

    // solhint-disable-next-line func-name-mixedcase
    function CLOCK_MODE() public pure returns (string memory) {
        return "mode=timestamp";
    }

    function getVotes(address account) external view returns (uint256) {
        return VSTRK.getVotes(account);
    }

    function getPastVotes(address account, uint256 timepoint) external view returns (uint256) {
        return VSTRK.getPastVotes(account, _past(timepoint));
    }

    function getPastTotalSupply(uint256 timepoint) external view returns (uint256) {
        return VSTRK.getPastTotalSupply(_past(timepoint));
    }

    function delegates(address account) external view returns (address) {
        return VSTRK.delegates(account);
    }

    /// Checkpoints of `account` on vSTRK (diagnostics).
    function numCheckpoints(address account) external view returns (uint32) {
        return VSTRK.numCheckpoints(account);
    }

    function delegate(address) external pure {
        revert DelegateOnVSTRK();
    }

    function delegateBySig(address, uint256, uint256, uint8, bytes32, bytes32) external pure {
        revert DelegateOnVSTRK();
    }

    function _past(uint256 timepoint) internal view returns (uint64) {
        uint48 now_ = clock();
        if (timepoint >= now_) revert ERC5805FutureLookup(timepoint, now_);
        return uint64(timepoint);
    }
}
