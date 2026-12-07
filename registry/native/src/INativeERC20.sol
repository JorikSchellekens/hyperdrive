// SPDX-License-Identifier: MIT
pragma solidity >=0.8.0;

/// The ERC20 view of a native Starknet token (STRK, ETH, USDC). The
/// generated adapter calls the token's snake_case entry points
/// (`transferFrom` -> `transfer_from`, `balanceOf` -> `balance_of`). Address
/// arguments map to Starknet addresses: a registered contract, the
/// transaction's account, or a deployed contract at the address's number;
/// otherwise `transfer`, `transferFrom` and `approve` revert with
/// "hd: unknown account" (a token sent to that number would be lost).
/// `name()` and `symbol()` are not in the interface: the tokens return
/// Cairo ByteArrays, which the adapter does not decode.
interface INativeERC20 {
    function totalSupply() external view returns (uint256);
    function balanceOf(address account) external view returns (uint256);
    function allowance(address owner, address spender) external view returns (uint256);
    function decimals() external view returns (uint8);
    function transfer(address to, uint256 amount) external returns (bool);
    function transferFrom(address from, address to, uint256 amount) external returns (bool);
    function approve(address spender, uint256 amount) external returns (bool);
}
