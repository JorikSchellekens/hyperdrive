//! The EVM dialect of Yul: builtin functions with their arities.

/// `(name, number of arguments, number of return values)`.
pub const BUILTINS: &[(&str, usize, usize)] = &[
    // arithmetic and logic
    ("stop", 0, 0),
    ("add", 2, 1),
    ("sub", 2, 1),
    ("mul", 2, 1),
    ("div", 2, 1),
    ("sdiv", 2, 1),
    ("mod", 2, 1),
    ("smod", 2, 1),
    ("exp", 2, 1),
    ("not", 1, 1),
    ("lt", 2, 1),
    ("gt", 2, 1),
    ("slt", 2, 1),
    ("sgt", 2, 1),
    ("eq", 2, 1),
    ("iszero", 1, 1),
    ("and", 2, 1),
    ("or", 2, 1),
    ("xor", 2, 1),
    ("byte", 2, 1),
    ("shl", 2, 1),
    ("shr", 2, 1),
    ("sar", 2, 1),
    ("addmod", 3, 1),
    ("mulmod", 3, 1),
    ("signextend", 2, 1),
    ("clz", 1, 1),
    ("keccak256", 2, 1),
    // memory
    ("pop", 1, 0),
    ("mload", 1, 1),
    ("mstore", 2, 0),
    ("mstore8", 2, 0),
    ("msize", 0, 1),
    ("mcopy", 3, 0),
    ("memoryguard", 1, 1),
    // storage
    ("sload", 1, 1),
    ("sstore", 2, 0),
    ("tload", 1, 1),
    ("tstore", 2, 0),
    // call context
    ("address", 0, 1),
    ("balance", 1, 1),
    ("selfbalance", 0, 1),
    ("origin", 0, 1),
    ("caller", 0, 1),
    ("callvalue", 0, 1),
    ("calldataload", 1, 1),
    ("calldatasize", 0, 1),
    ("calldatacopy", 3, 0),
    ("codesize", 0, 1),
    ("codecopy", 3, 0),
    ("extcodesize", 1, 1),
    ("extcodecopy", 4, 0),
    ("extcodehash", 1, 1),
    ("returndatasize", 0, 1),
    ("returndatacopy", 3, 0),
    ("gas", 0, 1),
    // block context
    ("blockhash", 1, 1),
    ("blobhash", 1, 1),
    ("coinbase", 0, 1),
    ("timestamp", 0, 1),
    ("number", 0, 1),
    ("difficulty", 0, 1),
    ("prevrandao", 0, 1),
    ("gaslimit", 0, 1),
    ("chainid", 0, 1),
    ("basefee", 0, 1),
    ("blobbasefee", 0, 1),
    ("gasprice", 0, 1),
    // logs
    ("log0", 2, 0),
    ("log1", 3, 0),
    ("log2", 4, 0),
    ("log3", 5, 0),
    ("log4", 6, 0),
    // calls and creation
    ("create", 3, 1),
    ("create2", 4, 1),
    ("call", 7, 1),
    ("callcode", 7, 1),
    ("delegatecall", 6, 1),
    ("staticcall", 6, 1),
    ("return", 2, 0),
    ("revert", 2, 0),
    ("selfdestruct", 1, 0),
    ("invalid", 0, 0),
    // object access
    ("datasize", 1, 1),
    ("dataoffset", 1, 1),
    ("datacopy", 3, 0),
    ("setimmutable", 3, 0),
    ("loadimmutable", 1, 1),
    ("linkersymbol", 1, 1),
    ("verbatim", 0, 0),
];

/// Look up a builtin's `(args, returns)`.
pub fn arity(name: &str) -> Option<(usize, usize)> {
    BUILTINS.iter().find(|(n, _, _)| *n == name).map(|&(_, a, r)| (a, r))
}

pub fn is_builtin(name: &str) -> bool {
    arity(name).is_some() || name.starts_with("verbatim_")
}
