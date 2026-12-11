// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// The entry points registry/launch/seed-sepolia.sh calls on the deployed
/// ENS, Seaport, Governor, Morpho Blue, Vault V2, EAS and tUSD contracts, with their ABI,
/// for `hyperdrive call` / `invoke` (`-c <stub> --at <deployment>`). Only
/// the ABI is used: these stubs are never deployed (as governance/src/IOwners.sol).

struct Price {
    uint256 base;
    uint256 premium;
}

/// ETHRegistrarController (ENS v3: names are registered wrapped).
contract EnsController {
    function available(string calldata) external view returns (bool) {}
    function rentPrice(string calldata, uint256) external view returns (Price memory) {}
    function makeCommitment(string calldata, address, uint256, bytes32, address, bytes[] calldata, bool, uint16) external pure returns (bytes32) {}
    function commit(bytes32) external {}
    function commitments(bytes32) external view returns (uint256) {}
    function register(string calldata, address, uint256, bytes32, address, bytes[] calldata, bool, uint16) external payable {}
    function minCommitmentAge() external view returns (uint256) {}
    function maxCommitmentAge() external view returns (uint256) {}
}

/// BaseRegistrarImplementation: the .eth ERC721 (token id = labelhash).
contract EnsBaseRegistrar {
    function nameExpires(uint256) external view returns (uint256) {}
    function ownerOf(uint256) external view returns (address) {}
    function isApprovedForAll(address, address) external view returns (bool) {}
    function setApprovalForAll(address, bool) external {}
}

/// NameWrapper: wrapped names as ERC1155 (token id = namehash).
contract EnsNameWrapper {
    function ownerOf(uint256) external view returns (address) {}
    function isApprovedForAll(address, address) external view returns (bool) {}
    function setApprovalForAll(address, bool) external {}
    function unwrapETH2LD(bytes32, address, address) external {}
}

/// ENSRegistry and PublicResolver reads.
contract EnsRegistry {
    function owner(bytes32) external view returns (address) {}
    function resolver(bytes32) external view returns (address) {}
}

contract EnsResolver {
    function addr(bytes32) external view returns (address) {}
    function text(bytes32, string calldata) external view returns (string memory) {}
    function name(bytes32) external view returns (string memory) {}
}

struct OfferItem {
    uint8 itemType;
    address token;
    uint256 identifierOrCriteria;
    uint256 startAmount;
    uint256 endAmount;
}

struct ConsiderationItem {
    uint8 itemType;
    address token;
    uint256 identifierOrCriteria;
    uint256 startAmount;
    uint256 endAmount;
    address recipient;
}

struct OrderParameters {
    address offerer;
    address zone;
    OfferItem[] offer;
    ConsiderationItem[] consideration;
    uint8 orderType;
    uint256 startTime;
    uint256 endTime;
    bytes32 zoneHash;
    uint256 salt;
    bytes32 conduitKey;
    uint256 totalOriginalConsiderationItems;
}

struct Order {
    OrderParameters parameters;
    bytes signature;
}

struct OrderComponents {
    address offerer;
    address zone;
    OfferItem[] offer;
    ConsiderationItem[] consideration;
    uint8 orderType;
    uint256 startTime;
    uint256 endTime;
    bytes32 zoneHash;
    uint256 salt;
    bytes32 conduitKey;
    uint256 counter;
}

struct AdditionalRecipient {
    uint256 amount;
    address recipient;
}

struct BasicOrderParameters {
    address considerationToken;
    uint256 considerationIdentifier;
    uint256 considerationAmount;
    address offerer;
    address zone;
    address offerToken;
    uint256 offerIdentifier;
    uint256 offerAmount;
    uint8 basicOrderType;
    uint256 startTime;
    uint256 endTime;
    bytes32 zoneHash;
    uint256 salt;
    bytes32 offererConduitKey;
    bytes32 fulfillerConduitKey;
    uint256 totalOriginalAdditionalRecipients;
    AdditionalRecipient[] additionalRecipients;
    bytes signature;
}

/// Seaport 1.6.
contract SeaportStub {
    function validate(Order[] calldata) external returns (bool) {}
    function getOrderHash(OrderComponents calldata) external view returns (bytes32) {}
    function getOrderStatus(bytes32) external view returns (bool, bool, uint256, uint256) {}
    function getCounter(address) external view returns (uint256) {}
    function fulfillBasicOrder(BasicOrderParameters calldata) external payable returns (bool) {}
}

/// tUSD (TestToken: OpenZeppelin ERC20, mint by the owner).
contract TestUsd {
    function balanceOf(address) external view returns (uint256) {}
    function allowance(address, address) external view returns (uint256) {}
    function approve(address, uint256) external returns (bool) {}
    function mint(address, uint256) external {}
    function transfer(address, uint256) external returns (bool) {}
}

/// HyperGovernor (OpenZeppelin Governor 5.1).
contract GovernorStub {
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
    function quorum(uint256) external view returns (uint256) {}
    function clock() external view returns (uint48) {}
}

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

/// Morpho Blue, AdaptiveCurveIrm and the market's oracle.
contract MorphoStub {
    function isLltvEnabled(uint256) external view returns (bool) {}
    function idToMarketParams(bytes32) external view returns (MarketParams memory) {}
    function market(bytes32) external view returns (MarketState memory) {}
    function position(bytes32, address) external view returns (uint256, uint128, uint128) {}
    function supplyCollateral(MarketParams calldata, uint256, address, bytes calldata) external {}
    function borrow(MarketParams calldata, uint256, uint256, address, address) external returns (uint256, uint256) {}
    function withdraw(MarketParams calldata, uint256, uint256, address, address) external returns (uint256, uint256) {}
}

contract IrmStub {
    function borrowRateView(MarketParams calldata, MarketState calldata) external view returns (uint256) {}
}

contract OracleStub {
    function price() external view returns (uint256) {}
}

/// MetaMorpho (ERC-4626 vault over Morpho Blue).
contract MetaMorphoStub {
    function config(bytes32) external view returns (uint184, bool, uint64) {}
    function pendingCap(bytes32) external view returns (uint192, uint64) {}
    function acceptCap(MarketParams calldata) external {}
    function supplyQueueLength() external view returns (uint256) {}
    function setSupplyQueue(bytes32[] calldata) external {}
    function deposit(uint256, address) external returns (uint256) {}
    function balanceOf(address) external view returns (uint256) {}
    function totalAssets() external view returns (uint256) {}
}

/// Morpho Vault V2 (morpho-org/vault-v2): the factory, the vault, the
/// MorphoMarketV1AdapterV2 factory. Curator setters go through submit(data)
/// then the call with the same data; multicall batches calls to the vault.
contract VaultV2FactoryStub {
    function vaultV2(address, address, bytes32) external view returns (address) {}
    function createVaultV2(address, address, bytes32) external returns (address) {}
}

contract VaultV2Stub {
    function name() external view returns (string memory) {}
    function symbol() external view returns (string memory) {}
    function owner() external view returns (address) {}
    function curator() external view returns (address) {}
    function isAllocator(address) external view returns (bool) {}
    function isAdapter(address) external view returns (bool) {}
    function timelock(bytes4) external view returns (uint256) {}
    function absoluteCap(bytes32) external view returns (uint256) {}
    function relativeCap(bytes32) external view returns (uint256) {}
    function allocation(bytes32) external view returns (uint256) {}
    function maxRate() external view returns (uint64) {}
    function liquidityAdapter() external view returns (address) {}
    function totalAssets() external view returns (uint256) {}
    function balanceOf(address) external view returns (uint256) {}
    function multicall(bytes[] calldata) external {}
    function deposit(uint256, address) external returns (uint256) {}
}

contract AdapterFactoryStub {
    function adaptiveCurveIrm() external view returns (address) {}
    function morphoMarketV1AdapterV2(address) external view returns (address) {}
    function createMorphoMarketV1AdapterV2(address) external returns (address) {}
}

contract AdapterStub {
    function realAssets() external view returns (uint256) {}
}

/// EAS and SchemaRegistry v0.26.
struct SchemaRecord {
    bytes32 uid;
    address resolver;
    bool revocable;
    string schema;
}

contract SchemaRegistryStub {
    function register(string calldata, address, bool) external returns (bytes32) {}
    function getSchema(bytes32) external view returns (SchemaRecord memory) {}
}

struct AttestationRequestData {
    address recipient;
    uint64 expirationTime;
    bool revocable;
    bytes32 refUID;
    bytes data;
    uint256 value;
}

struct AttestationRequest {
    bytes32 schema;
    AttestationRequestData data;
}

struct MultiAttestationRequest {
    bytes32 schema;
    AttestationRequestData[] data;
}

struct RevocationRequestData {
    bytes32 uid;
    uint256 value;
}

struct RevocationRequest {
    bytes32 schema;
    RevocationRequestData data;
}

contract EasStub {
    function attest(AttestationRequest calldata) external payable returns (bytes32) {}
    function multiAttest(MultiAttestationRequest[] calldata) external payable returns (bytes32[] memory) {}
    function revoke(RevocationRequest calldata) external payable {}
    function timestamp(bytes32) external returns (uint64) {}
    function getTimestamp(bytes32) external view returns (uint64) {}
}

/// Uniswap v4: Permit2, StateView, UniversalRouter, PositionManager.
contract Permit2Stub {
    function approve(address, address, uint160, uint48) external {}
    function allowance(address, address, address) external view returns (uint160, uint48, uint48) {}
}

contract StateViewStub {
    function getSlot0(bytes32) external view returns (uint160, int24, uint24, uint24) {}
    function getLiquidity(bytes32) external view returns (uint128) {}
}

contract RouterStub {
    function execute(bytes calldata, bytes[] calldata, uint256) external payable {}
}

contract PositionManagerStub {
    function modifyLiquidities(bytes calldata, uint256) external payable {}
    function balanceOf(address) external view returns (uint256) {}
}

/// TokenStreams (registry/governance).
contract StreamsStub {
    function count() external view returns (uint256) {}
}
