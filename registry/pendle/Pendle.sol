// SPDX-License-Identifier: GPL-3.0-or-later
pragma solidity ^0.8.24;

// Pendle v2 (yield tokenization: SY, PT, YT and the PT/SY AMM) as hyperdrive
// deploys it: Pendle's contracts unchanged (lib/, see README.md), and these
// helpers, written for hyperdrive. No PENDLE token: the gauge controller's
// `pendle` is address(0) and it has no owner, so no market earns PENDLE.

import {ERC20} from "@openzeppelin/contracts/token/ERC20/ERC20.sol";
import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";
import {ERC4626} from "@openzeppelin/contracts/token/ERC20/extensions/ERC4626.sol";
import {TransparentUpgradeableProxy} from "@openzeppelin/contracts/proxy/transparent/TransparentUpgradeableProxy.sol";
import {ProxyAdmin} from "@openzeppelin/contracts/proxy/transparent/ProxyAdmin.sol";

import {PendleRouterV4} from "pendle-core-v2/router/PendleRouterV4.sol";
import {ActionStorageV4} from "pendle-core-v2/router/ActionStorageV4.sol";
import {ActionSimple} from "pendle-core-v2/router/ActionSimple.sol";
import {ActionMiscV3} from "pendle-core-v2/router/ActionMiscV3.sol";
import {ActionAddRemoveLiqV3} from "pendle-core-v2/router/ActionAddRemoveLiqV3.sol";
import {ActionSwapPTV3} from "pendle-core-v2/router/ActionSwapPTV3.sol";
import {ActionSwapYTV3} from "pendle-core-v2/router/ActionSwapYTV3.sol";
import {ActionCallbackV3} from "pendle-core-v2/router/ActionCallbackV3.sol";
import {PendleYieldContractFactoryUpg} from "pendle-core-v2/core/YieldContracts/PendleYieldContractFactoryUpg.sol";
import {PendleYieldToken} from "pendle-core-v2/core/YieldContracts/PendleYieldToken.sol";
import {PendleMarketFactoryV7Upg} from "pendle-core-v2/core/Market/PendleMarketFactoryV7Upg.sol";
import {PendleMarketV7} from "pendle-core-v2/core/Market/PendleMarketV7.sol";
import {PendleGaugeControllerUpg} from "pendle-core-v2/LiquidityMining/GaugeController/PendleGaugeControllerUpg.sol";
import {PendlePYLpOracle} from "pendle-core-v2/oracles/PtYtLpOracle/PendlePYLpOracle.sol";
import {BaseSplitCodeFactoryContract} from "pendle-core-v2/offchain-helpers/BaseSplitCodeFactoryContract.sol";
import {PendleERC4626SYV2} from "pendle-sy/core/StandardizedYield/implementations/PendleERC4626SYV2.sol";

/// A test dollar with open minting (stands in for hyperdrive Test USD).
contract TestUSD is ERC20 {
    constructor() ERC20("hyperdrive Test USD", "tUSD") {}

    function mint(address to, uint256 amount) external {
        _mint(to, amount);
    }
}

/// An ERC4626 vault over tUSD (stands in for the MetaMorpho tUSD vault):
/// tUSD sent to it without minting shares is its yield.
contract TestVault is ERC4626 {
    constructor(IERC20 asset_) ERC20("hyperdrive tUSD Vault", "hdtUSD") ERC4626(asset_) {}
}

/// Stores a creation code in code-data contracts (BaseSplitCodeFactory, as
/// Pendle's deploy script does with BaseSplitCodeFactoryContract) and
/// hands the halves to a factory's constructor. One per stored contract:
/// together the two creation codes exceed the EVM's 24,576-byte code limit.
abstract contract StoredCode {
    BaseSplitCodeFactoryContract public immutable store;
    address public a;
    uint256 public sizeA;
    address public b;
    uint256 public sizeB;

    constructor() {
        store = new BaseSplitCodeFactoryContract();
    }

    function _store(string memory name, bytes memory code) internal {
        (a, sizeA, b, sizeB) = store.deploy(name, code);
    }

    function halves() external view returns (address, uint256, address, uint256) {
        return (a, sizeA, b, sizeB);
    }
}

contract YieldTokenCode is StoredCode {
    function save() external {
        _store("PendleYieldToken", type(PendleYieldToken).creationCode);
    }
}

contract MarketCode is StoredCode {
    function save() external {
        _store("PendleMarketV7", type(PendleMarketV7).creationCode);
    }
}

/// The proxies the upgradeable factories run behind (OpenZeppelin 4.9
/// TransparentUpgradeableProxy: `admin` upgrades, every other caller
/// reaches the implementation), initialized in the same transaction.
/// `initialize` calls onlyOwner setters, so the deploying account is the
/// owner while it runs; then ownership goes to `owner` (a delegatecall of
/// transferOwnership into the implementation, by that same account).
abstract contract InitializedProxy is TransparentUpgradeableProxy {
    constructor(address impl, address admin, bytes memory init, address owner) TransparentUpgradeableProxy(impl, admin, init) {
        (bool ok, bytes memory ret) = impl.delegatecall(abi.encodeWithSignature("transferOwnership(address,bool,bool)", owner, true, false));
        if (!ok) {
            assembly {
                revert(add(ret, 32), mload(ret))
            }
        }
    }
}

/// PendleYieldContractFactoryUpg behind a proxy: initialize(expiryDivisor,
/// interestFeeRate, rewardFeeRate, treasury, owner).
contract YieldFactoryProxy is InitializedProxy {
    constructor(address impl, address admin, uint96 expiryDivisor, uint128 interestFee, uint128 rewardFee, address treasury, address owner)
        InitializedProxy(
            impl,
            admin,
            abi.encodeCall(PendleYieldContractFactoryUpg.initialize, (expiryDivisor, interestFee, rewardFee, treasury, msg.sender)),
            owner
        )
    {}
}

/// PendleMarketFactoryV7Upg behind a proxy: initialize(owner, treasury,
/// reserveFeePercent).
contract MarketFactoryProxy is InitializedProxy {
    constructor(address impl, address admin, address owner, address treasury, uint8 reserveFeePercent)
        InitializedProxy(impl, admin, abi.encodeCall(PendleMarketFactoryV7Upg.initialize, (msg.sender, treasury, reserveFeePercent)), owner)
    {}
}
