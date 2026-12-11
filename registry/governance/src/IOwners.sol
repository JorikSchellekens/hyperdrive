// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// The owner, fee and role functions of the deployed protocols that the
/// timelock owns or receives fees from, with the deployed contracts' ABI,
/// for `hyperdrive call` / `invoke` from sepolia.sh and handover-sepolia.sh
/// (`-c MorphoOwner --at <Morpho Blue>`). Only the ABI is used: these stubs
/// are never deployed (`call` and `invoke` need a contract, an interface
/// has no code to build).

struct MarketParams {
    address loanToken;
    address collateralToken;
    address oracle;
    address irm;
    uint256 lltv;
}

struct MarketState {
    uint128 totalSupplyAssets;
    uint128 totalSupplyShares;
    uint128 totalBorrowAssets;
    uint128 totalBorrowShares;
    uint128 lastUpdate;
    uint128 fee;
}

/// Morpho Blue (IMorphoBase).
contract MorphoOwner {
    function owner() external view returns (address) {}
    function setOwner(address newOwner) external {}
    function enableLltv(uint256 lltv) external {}
    function isLltvEnabled(uint256 lltv) external view returns (bool) {}
    function feeRecipient() external view returns (address) {}
    function setFeeRecipient(address newFeeRecipient) external {}
    function setFee(MarketParams calldata marketParams, uint256 newFee) external {}
    function market(bytes32 id) external view returns (MarketState memory) {}
    function position(bytes32 id, address user) external view returns (uint256, uint128, uint128) {}
    function accrueInterest(MarketParams calldata marketParams) external {}
    function withdraw(MarketParams calldata, uint256, uint256, address, address) external returns (uint256, uint256) {}
}

struct PoolKey {
    address currency0;
    address currency1;
    uint24 fee;
    int24 tickSpacing;
    address hooks;
}

/// Uniswap v4 PoolManager (solmate Owned, through ProtocolFees).
contract OwnedOwner {
    function owner() external view returns (address) {}
    function transferOwnership(address newOwner) external {}
    function protocolFeeController() external view returns (address) {}
    function setProtocolFeeController(address controller) external {}
    function setProtocolFee(PoolKey calldata key, uint24 newProtocolFee) external {}
    function protocolFeesAccrued(address currency) external view returns (uint256) {}
    function collectProtocolFees(address recipient, address currency, uint256 amount) external returns (uint256) {}
}

/// OpenZeppelin Ownable (single step): the ENS BaseRegistrar, NameWrapper,
/// ReverseRegistrar and ETHRegistrarController, LayerZero EndpointV2,
/// the Stargate pool, tUSD and its faucet.
contract OwnableOwner {
    function owner() external view returns (address) {}
    function transferOwnership(address newOwner) external {}
}

/// ETHRegistrarController: withdraw() sends its whole balance (the rent
/// paid in STRK) to owner(); anyone may call it.
contract EnsControllerOwner {
    function owner() external view returns (address) {}
    function transferOwnership(address newOwner) external {}
    function withdraw() external {}
}

/// ENSRegistry (and ENSRegistryWithFallback): the root node's owner.
contract EnsRegistryOwner {
    function owner(bytes32 node) external view returns (address) {}
    function setOwner(bytes32 node, address newOwner) external {}
}

/// Two-step ownership: MetaMorpho (OpenZeppelin Ownable2Step), Chainlink
/// ConfirmedOwner (CCIP Router, OCR2 aggregator; no pendingOwner getter).
contract TwoStepOwner {
    function owner() external view returns (address) {}
    function pendingOwner() external view returns (address) {}
    function transferOwnership(address newOwner) external {}
    function acceptOwnership() external {}
}

/// MetaMorpho v1.1 roles and fees.
contract MetaMorphoOwner {
    function owner() external view returns (address) {}
    function pendingOwner() external view returns (address) {}
    function curator() external view returns (address) {}
    function guardian() external view returns (address) {}
    function isAllocator(address) external view returns (bool) {}
    function fee() external view returns (uint96) {}
    function feeRecipient() external view returns (address) {}
    function skimRecipient() external view returns (address) {}
    function timelock() external view returns (uint256) {}
    function setFee(uint256 newFee) external {}
    function setFeeRecipient(address newFeeRecipient) external {}
    function setSkimRecipient(address newSkimRecipient) external {}
    function setIsAllocator(address newAllocator, bool newIsAllocator) external {}
    function transferOwnership(address newOwner) external {}
    function acceptOwnership() external {}
    function balanceOf(address) external view returns (uint256) {}
}

/// Morpho VaultV2 and its factory.
contract VaultV2Owner {
    function owner() external view returns (address) {}
    function curator() external view returns (address) {}
    function performanceFee() external view returns (uint96) {}
    function managementFee() external view returns (uint96) {}
    function performanceFeeRecipient() external view returns (address) {}
    function managementFeeRecipient() external view returns (address) {}
    function setOwner(address newOwner) external {}
    function setCurator(address newCurator) external {}
    function submit(bytes calldata data) external {}
    function setPerformanceFeeRecipient(address) external {}
    function setManagementFeeRecipient(address) external {}
}

contract VaultV2FactoryStub {
    function vaultV2(address owner, address asset, bytes32 salt) external view returns (address) {}
    function isVaultV2(address) external view returns (bool) {}
    function createVaultV2(address owner, address asset, bytes32 salt) external returns (address) {}
}

struct AddressConfig {
    address feeLib;
    address planner;
    address treasurer;
    address tokenMessaging;
    address creditMessaging;
    address lzToken;
}

/// Stargate pool (StargateBase, OAppCore) and LayerZero EndpointV2.
contract StargateOwner {
    function owner() external view returns (address) {}
    function transferOwnership(address newOwner) external {}
    function setDelegate(address delegate) external {}
    function getAddressConfig() external view returns (AddressConfig memory) {}
    function treasuryFee() external view returns (uint64) {}
}

contract LzEndpointOwner {
    function owner() external view returns (address) {}
    function transferOwnership(address newOwner) external {}
    function delegates(address oapp) external view returns (address) {}
    function lzToken() external view returns (address) {}
}

/// HyperGovernor (OpenZeppelin Governor 5.1: GovernorSettings,
/// GovernorVotesQuorumFraction, GovernorTimelockControl).
contract GovernorStub {
    function votingDelay() external view returns (uint256) {}
    function votingPeriod() external view returns (uint256) {}
    function proposalThreshold() external view returns (uint256) {}
    function quorumNumerator() external view returns (uint256) {}
    function quorum(uint256) external view returns (uint256) {}
    function clock() external view returns (uint48) {}
    function timelock() external view returns (address) {}
    function setVotingDelay(uint48 newVotingDelay) external {}
    function setVotingPeriod(uint32 newVotingPeriod) external {}
    function setProposalThreshold(uint256 newProposalThreshold) external {}
    function hashProposal(address[] calldata, uint256[] calldata, bytes[] calldata, bytes32) external pure returns (uint256) {}
    function state(uint256) external view returns (uint8) {}
    function propose(address[] calldata, uint256[] calldata, bytes[] calldata, string calldata) external returns (uint256) {}
    function castVoteWithReason(uint256, uint8, string calldata) external returns (uint256) {}
    function hasVoted(uint256, address) external view returns (bool) {}
    function queue(address[] calldata, uint256[] calldata, bytes[] calldata, bytes32) external returns (uint256) {}
    function execute(address[] calldata, uint256[] calldata, bytes[] calldata, bytes32) external payable returns (uint256) {}
    function proposalSnapshot(uint256) external view returns (uint256) {}
    function proposalDeadline(uint256) external view returns (uint256) {}
    function proposalEta(uint256) external view returns (uint256) {}
    function proposalVotes(uint256) external view returns (uint256, uint256, uint256) {}
}

contract TimelockStub {
    function getMinDelay() external view returns (uint256) {}
    function updateDelay(uint256 newDelay) external {}
    function hasRole(bytes32 role, address account) external view returns (bool) {}
}

/// An ERC20 balance (tUSD, STRK through its native link).
contract Erc20Stub {
    function balanceOf(address) external view returns (uint256) {}
}
