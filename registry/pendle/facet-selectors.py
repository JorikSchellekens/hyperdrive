# The router's selector table: each facet's external functions (solc --hashes
# of lib/pendle-core-v2/contracts/router/<Facet>.sol), as the argument of
# setSelectorToFacets((address,bytes4[])[]). Arguments: the facets' addresses in
# the order of FACETS.
import sys

FACETS = {
    "ActionStorageV4": [  # 6
        ("4e71e0c8", "claimOwnership()"),
        ("8da5cb5b", "owner()"),
        ("e30c3978", "pendingOwner()"),
        ("ae7473ac", "selectorToFacet(bytes4)"),
        ("a47dbf82", "setSelectorToFacets((address,bytes4[])[])"),
        ("078dfbe7", "transferOwnership(address,bool,bool)"),
    ],
    "ActionSimple": [  # 8
        ("f2f6eae5", "addLiquiditySinglePtSimple(address,address,uint256,uint256)"),
        ("252f9db3", "addLiquiditySingleSySimple(address,address,uint256,uint256)"),
        ("4cc30915", "addLiquiditySingleTokenSimple(address,address,uint256,(address,uint256,address,address,(uint8,address,bytes,bool)))"),
        ("0af8a5cf", "removeLiquiditySinglePtSimple(address,address,uint256,uint256)"),
        ("40a169f9", "swapExactSyForPtSimple(address,address,uint256,uint256)"),
        ("6afe6998", "swapExactSyForYtSimple(address,address,uint256,uint256)"),
        ("feb9d1d2", "swapExactTokenForPtSimple(address,address,uint256,(address,uint256,address,address,(uint8,address,bytes,bool)))"),
        ("22bfddd0", "swapExactTokenForYtSimple(address,address,uint256,(address,uint256,address,address,(uint8,address,bytes,bool)))"),
    ],
    "ActionMiscV3": [  # 20
        ("2d8f9d8d", "boostMarkets(address[])"),
        ("327b32b8", "burnAccount()"),
        ("9fa02c86", "callAndReflect(address,bytes,bytes,bytes)"),
        ("c2d6d65d", "exitPostExpToSy(address,address,uint256,uint256,uint256)"),
        ("f06a07a0", "exitPostExpToToken(address,address,uint256,uint256,(address,uint256,address,address,(uint8,address,bytes,bool)))"),
        ("8354a5e5", "exitPreExpToSy(address,address,uint256,uint256,uint256,uint256,(address,uint256,((uint256,uint256,uint256,uint8,address,address,address,address,uint256,uint256,uint256,bytes),bytes,uint256)[],((uint256,uint256,uint256,uint8,address,address,address,address,uint256,uint256,uint256,bytes),bytes,uint256)[],bytes))"),
        ("7036e052", "exitPreExpToToken(address,address,uint256,uint256,uint256,(address,uint256,address,address,(uint8,address,bytes,bool)),(address,uint256,((uint256,uint256,uint256,uint8,address,address,address,address,uint256,uint256,uint256,bytes),bytes,uint256)[],((uint256,uint256,uint256,uint8,address,address,address,address,uint256,uint256,uint256,bytes),bytes,uint256)[],bytes))"),
        ("1a8631b2", "mintPyFromSy(address,address,uint256,uint256)"),
        ("d0f42385", "mintPyFromToken(address,address,uint256,(address,uint256,address,address,(uint8,address,bytes,bool)))"),
        ("2e071dc6", "mintSyFromToken(address,address,uint256,(address,uint256,address,address,(uint8,address,bytes,bool)))"),
        ("60fc8466", "multicall((bool,bytes)[])"),
        ("f7e375e8", "redeemDueInterestAndRewards(address,address[],address[],address[])"),
        ("0741a803", "redeemDueInterestAndRewardsV2(address[],(address,bool,bool,address,uint256)[],address[],address,(address,address,uint256,(uint8,address,bytes,bool))[])"),
        ("339748cb", "redeemPyToSy(address,address,uint256,uint256)"),
        ("47f1de22", "redeemPyToToken(address,address,uint256,(address,uint256,address,address,(uint8,address,bytes,bool)))"),
        ("339a5572", "redeemSyToToken(address,address,uint256,(address,uint256,address,address,(uint8,address,bytes,bool)))"),
        ("4eafc716", "requestBurnQuota(address,uint256,bytes)"),
        ("bd61951d", "simulate(address,bytes)"),
        ("a89eba4a", "swapTokenToTokenViaSy(address,address,(address,uint256,address,address,(uint8,address,bytes,bool)),address,uint256)"),
        ("a373cf1a", "swapTokensToTokens(address,(address,address,uint256,(uint8,address,bytes,bool))[],uint256[])"),
    ],
    "ActionAddRemoveLiqV3": [  # 12
        ("97ee279e", "addLiquidityDualSyAndPt(address,address,uint256,uint256,uint256)"),
        ("2756ce06", "addLiquidityDualTokenAndPt(address,address,(address,uint256,address,address,(uint8,address,bytes,bool)),uint256,uint256)"),
        ("4e390267", "addLiquiditySinglePt(address,address,uint256,uint256,(uint256,uint256,uint256,uint256,uint256),(address,uint256,((uint256,uint256,uint256,uint8,address,address,address,address,uint256,uint256,uint256,bytes),bytes,uint256)[],((uint256,uint256,uint256,uint8,address,address,address,address,uint256,uint256,uint256,bytes),bytes,uint256)[],bytes))"),
        ("58bda475", "addLiquiditySingleSy(address,address,uint256,uint256,(uint256,uint256,uint256,uint256,uint256),(address,uint256,((uint256,uint256,uint256,uint8,address,address,address,address,uint256,uint256,uint256,bytes),bytes,uint256)[],((uint256,uint256,uint256,uint8,address,address,address,address,uint256,uint256,uint256,bytes),bytes,uint256)[],bytes))"),
        ("844384aa", "addLiquiditySingleSyKeepYt(address,address,uint256,uint256,uint256)"),
        ("12599ac6", "addLiquiditySingleToken(address,address,uint256,(uint256,uint256,uint256,uint256,uint256),(address,uint256,address,address,(uint8,address,bytes,bool)),(address,uint256,((uint256,uint256,uint256,uint8,address,address,address,address,uint256,uint256,uint256,bytes),bytes,uint256)[],((uint256,uint256,uint256,uint8,address,address,address,address,uint256,uint256,uint256,bytes),bytes,uint256)[],bytes))"),
        ("3dbe1c55", "addLiquiditySingleTokenKeepYt(address,address,uint256,uint256,(address,uint256,address,address,(uint8,address,bytes,bool)))"),
        ("b7d75b8b", "removeLiquidityDualSyAndPt(address,address,uint256,uint256,uint256)"),
        ("b00f09d7", "removeLiquidityDualTokenAndPt(address,address,uint256,(address,uint256,address,address,(uint8,address,bytes,bool)),uint256)"),
        ("6b77ac9e", "removeLiquiditySinglePt(address,address,uint256,uint256,(uint256,uint256,uint256,uint256,uint256),(address,uint256,((uint256,uint256,uint256,uint8,address,address,address,address,uint256,uint256,uint256,bytes),bytes,uint256)[],((uint256,uint256,uint256,uint8,address,address,address,address,uint256,uint256,uint256,bytes),bytes,uint256)[],bytes))"),
        ("d13b4fdc", "removeLiquiditySingleSy(address,address,uint256,uint256,(address,uint256,((uint256,uint256,uint256,uint8,address,address,address,address,uint256,uint256,uint256,bytes),bytes,uint256)[],((uint256,uint256,uint256,uint8,address,address,address,address,uint256,uint256,uint256,bytes),bytes,uint256)[],bytes))"),
        ("60da0860", "removeLiquiditySingleToken(address,address,uint256,(address,uint256,address,address,(uint8,address,bytes,bool)),(address,uint256,((uint256,uint256,uint256,uint8,address,address,address,address,uint256,uint256,uint256,bytes),bytes,uint256)[],((uint256,uint256,uint256,uint8,address,address,address,address,uint256,uint256,uint256,bytes),bytes,uint256)[],bytes))"),
    ],
    "ActionSwapPTV3": [  # 4
        ("3346d3a3", "swapExactPtForSy(address,address,uint256,uint256,(address,uint256,((uint256,uint256,uint256,uint8,address,address,address,address,uint256,uint256,uint256,bytes),bytes,uint256)[],((uint256,uint256,uint256,uint8,address,address,address,address,uint256,uint256,uint256,bytes),bytes,uint256)[],bytes))"),
        ("594a88cc", "swapExactPtForToken(address,address,uint256,(address,uint256,address,address,(uint8,address,bytes,bool)),(address,uint256,((uint256,uint256,uint256,uint8,address,address,address,address,uint256,uint256,uint256,bytes),bytes,uint256)[],((uint256,uint256,uint256,uint8,address,address,address,address,uint256,uint256,uint256,bytes),bytes,uint256)[],bytes))"),
        ("2a50917c", "swapExactSyForPt(address,address,uint256,uint256,(uint256,uint256,uint256,uint256,uint256),(address,uint256,((uint256,uint256,uint256,uint8,address,address,address,address,uint256,uint256,uint256,bytes),bytes,uint256)[],((uint256,uint256,uint256,uint8,address,address,address,address,uint256,uint256,uint256,bytes),bytes,uint256)[],bytes))"),
        ("c81f847a", "swapExactTokenForPt(address,address,uint256,(uint256,uint256,uint256,uint256,uint256),(address,uint256,address,address,(uint8,address,bytes,bool)),(address,uint256,((uint256,uint256,uint256,uint8,address,address,address,address,uint256,uint256,uint256,bytes),bytes,uint256)[],((uint256,uint256,uint256,uint8,address,address,address,address,uint256,uint256,uint256,bytes),bytes,uint256)[],bytes))"),
    ],
    "ActionSwapYTV3": [  # 4
        ("7b8b4b95", "swapExactSyForYt(address,address,uint256,uint256,(uint256,uint256,uint256,uint256,uint256),(address,uint256,((uint256,uint256,uint256,uint8,address,address,address,address,uint256,uint256,uint256,bytes),bytes,uint256)[],((uint256,uint256,uint256,uint8,address,address,address,address,uint256,uint256,uint256,bytes),bytes,uint256)[],bytes))"),
        ("ed48907e", "swapExactTokenForYt(address,address,uint256,(uint256,uint256,uint256,uint256,uint256),(address,uint256,address,address,(uint8,address,bytes,bool)),(address,uint256,((uint256,uint256,uint256,uint8,address,address,address,address,uint256,uint256,uint256,bytes),bytes,uint256)[],((uint256,uint256,uint256,uint8,address,address,address,address,uint256,uint256,uint256,bytes),bytes,uint256)[],bytes))"),
        ("80c4d566", "swapExactYtForSy(address,address,uint256,uint256,(address,uint256,((uint256,uint256,uint256,uint8,address,address,address,address,uint256,uint256,uint256,bytes),bytes,uint256)[],((uint256,uint256,uint256,uint8,address,address,address,address,uint256,uint256,uint256,bytes),bytes,uint256)[],bytes))"),
        ("05eb5327", "swapExactYtForToken(address,address,uint256,(address,uint256,address,address,(uint8,address,bytes,bool)),(address,uint256,((uint256,uint256,uint256,uint8,address,address,address,address,uint256,uint256,uint256,bytes),bytes,uint256)[],((uint256,uint256,uint256,uint8,address,address,address,address,uint256,uint256,uint256,bytes),bytes,uint256)[],bytes))"),
    ],
    "ActionCallbackV3": [  # 2
        ("eb3a7d47", "limitRouterCallback(uint256,uint256,uint256,bytes)"),
        ("fa483e72", "swapCallback(int256,int256,bytes)"),
    ],
}

if __name__ == "__main__":
    addrs = sys.argv[1:]
    if len(addrs) != len(FACETS):
        sys.exit("usage: facet-selectors.py " + " ".join(FACETS))
    parts = ["(%s, [%s])" % (a, ", ".join("0x" + s for s, _ in sels)) for a, sels in zip(addrs, FACETS.values())]
    print("[" + ", ".join(parts) + "]")
