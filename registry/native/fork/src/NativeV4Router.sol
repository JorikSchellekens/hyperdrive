// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// The parts of Uniswap v4's PoolManager a router needs (v4-core
/// IPoolManager, PoolKey, PoolOperation), with the same ABI.
struct PoolKey {
    address currency0;
    address currency1;
    uint24 fee;
    int24 tickSpacing;
    address hooks;
}

struct ModifyLiquidityParams {
    int24 tickLower;
    int24 tickUpper;
    int256 liquidityDelta;
    bytes32 salt;
}

struct SwapParams {
    bool zeroForOne;
    int256 amountSpecified;
    uint160 sqrtPriceLimitX96;
}

interface IPoolManager {
    function unlock(bytes calldata data) external returns (bytes memory);
    function initialize(PoolKey memory key, uint160 sqrtPriceX96) external returns (int24 tick);
    function modifyLiquidity(PoolKey memory key, ModifyLiquidityParams memory params, bytes calldata hookData)
        external
        returns (int256 callerDelta, int256 feesAccrued);
    function swap(PoolKey memory key, SwapParams memory params, bytes calldata hookData) external returns (int256 swapDelta);
    function sync(address currency) external;
    function take(address currency, address to, uint256 amount) external;
    function settle() external payable returns (uint256 paid);
}

interface IERC20Min {
    function transferFrom(address from, address to, uint256 amount) external returns (bool);
}

/// A minimal Uniswap v4 router for ERC20 pools (no native ETH currency, no
/// hooks data): adds liquidity and swaps inside PoolManager.unlock, pays
/// what it owes by transferFrom from the caller to the PoolManager
/// (sync, transfer, settle) and takes what it is owed to the caller. The
/// caller approves this router on both tokens. On Starknet the tokens may
/// be native (STRK, ETH through their adapters): the payer and receiver are
/// the transaction's account.
contract NativeV4Router {
    IPoolManager public immutable manager;

    struct Op {
        uint8 kind; // 0: modifyLiquidity, 1: swap
        address payer;
        PoolKey key;
        ModifyLiquidityParams liq;
        SwapParams swp;
    }

    event Settled(int128 amount0, int128 amount1);

    constructor(IPoolManager m) {
        manager = m;
    }

    function addLiquidity(PoolKey calldata key, int24 tickLower, int24 tickUpper, int256 liquidityDelta)
        external
        returns (int128 amount0, int128 amount1)
    {
        Op memory op;
        op.kind = 0;
        op.payer = msg.sender;
        op.key = key;
        op.liq = ModifyLiquidityParams(tickLower, tickUpper, liquidityDelta, bytes32(0));
        return abi.decode(manager.unlock(abi.encode(op)), (int128, int128));
    }

    function swap(PoolKey calldata key, bool zeroForOne, int256 amountSpecified, uint160 sqrtPriceLimitX96)
        external
        returns (int128 amount0, int128 amount1)
    {
        Op memory op;
        op.kind = 1;
        op.payer = msg.sender;
        op.key = key;
        op.swp = SwapParams(zeroForOne, amountSpecified, sqrtPriceLimitX96);
        return abi.decode(manager.unlock(abi.encode(op)), (int128, int128));
    }

    function unlockCallback(bytes calldata data) external returns (bytes memory) {
        require(msg.sender == address(manager), "not the PoolManager");
        Op memory op = abi.decode(data, (Op));
        int256 delta;
        if (op.kind == 0) {
            (delta,) = manager.modifyLiquidity(op.key, op.liq, "");
        } else {
            delta = manager.swap(op.key, op.swp, "");
        }
        int128 a0 = int128(delta >> 128);
        int128 a1 = int128(delta);
        _close(op.key.currency0, op.payer, a0);
        _close(op.key.currency1, op.payer, a1);
        emit Settled(a0, a1);
        return abi.encode(a0, a1);
    }

    function _close(address currency, address payer, int128 amount) internal {
        if (amount < 0) {
            manager.sync(currency);
            require(IERC20Min(currency).transferFrom(payer, address(manager), uint256(uint128(-amount))), "pay failed");
            manager.settle();
        } else if (amount > 0) {
            manager.take(currency, payer, uint256(uint128(amount)));
        }
    }
}
