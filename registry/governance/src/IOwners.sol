// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// The owner functions of the deployed protocols the timelock takes over,
/// with the deployed contracts' ABI, for `hyperdrive call` / `invoke` from
/// sepolia.sh (`-c MorphoOwner --at <Morpho Blue>`). Only the ABI is used:
/// these stubs are never deployed (`call` and `invoke` need a contract, an
/// interface has no code to build).

/// Morpho Blue (IMorphoBase).
contract MorphoOwner {
    function owner() external view returns (address) {}
    function setOwner(address newOwner) external {}
    function enableLltv(uint256 lltv) external {}
    function isLltvEnabled(uint256 lltv) external view returns (bool) {}
}

/// Uniswap v4 PoolManager (solmate Owned, through ProtocolFees).
contract OwnedOwner {
    function owner() external view returns (address) {}
    function transferOwnership(address newOwner) external {}
}
