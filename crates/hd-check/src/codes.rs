//! Every environment difference hyperdrive knows about, with a stable code.
//!
//! `hyperdrive explain <CODE>` prints the long explanation.

use serde::Serialize;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Tier {
    /// Not an environment difference: a note about how the contract is
    /// compiled (for example a cost optimisation that does not apply).
    Info,
    /// Proven equivalent, no assumptions.
    Exact,
    /// Equivalent under a recorded profile assumption.
    Mapped,
    /// Semantics differ; must be acknowledged.
    Divergent,
    /// Cannot be preserved; the source must change.
    Blocked,
}

impl Tier {
    pub fn as_str(self) -> &'static str {
        match self {
            Tier::Info => "info",
            Tier::Exact => "exact",
            Tier::Mapped => "mapped",
            Tier::Divergent => "divergent",
            Tier::Blocked => "blocked",
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub struct Code {
    pub code: &'static str,
    pub tier: Tier,
    /// One line, shown next to the location.
    pub title: &'static str,
    /// What to do about it, shown as `help:`.
    pub help: &'static str,
    /// Long form for `hyperdrive explain`.
    pub explain: &'static str,
}

macro_rules! codes {
    ($($id:ident = $code:literal, $tier:ident, $title:literal, $help:literal, $explain:literal;)*) => {
        $(pub const $id: Code = Code { code: $code, tier: Tier::$tier, title: $title, help: $help, explain: $explain };)*
        pub const ALL: &[Code] = &[$($id),*];
    };
}

codes! {
    CALLER = "HD0101", Mapped,
        "msg.sender is the caller's 160-bit alias",
        "no action needed; [addresses] in hyperdrive.toml chooses how accounts and contracts map to 160 bits",
        "Addresses stay 160-bit inside a compiled contract. A contract is seen at its alias in \
         the hyperdrive registry: by default the address the EVM's CREATE or CREATE2 would give \
         it, or the low 160 bits of its Starknet address with `[addresses] contract_aliases = \
         \"starknet\"`. An account is the low 160 bits of its Starknet address, so msg.sender of \
         the transaction's own account costs no registry call.\n\n\
         With `[addresses] ethereum_accounts = true`, an account that claimed its Ethereum \
         address in the registry (an EIP-191 signature with its Ethereum key) is seen at that \
         address, so ecrecover results, permits and allowlists made on Ethereum match \
         msg.sender. Every msg.sender then costs a registry call, and contracts built with \
         different settings on one network disagree on a claimed account's address.";
    SELF_ADDRESS = "HD0102", Mapped,
        "address(this) is this contract's 160-bit alias",
        "no action needed",
        "address(this) returns the alias registered for this contract at deployment. It is \
         stable for the contract's lifetime, so EIP-712 domain separators remain valid.";
    ORIGIN = "HD0103", Mapped,
        "tx.origin is the alias of the transaction's account contract",
        "avoid tx.origin for authorization; it is mapped but rarely what you want",
        "On Starknet every transaction is sent by an account contract. tx.origin maps to that \
         account's alias: the low 160 bits of its address, or with `[addresses] \
         ethereum_accounts = true` the Ethereum address it claimed.";
    CLAIMS_OFF = "HD0104", Info,
        "Ethereum-address claims are off: an account's msg.sender is not its Ethereum signer address",
        "to see accounts at their claimed Ethereum address, set `[addresses] ethereum_accounts = true` in hyperdrive.toml",
        "This contract recovers Ethereum signers (ecrecover) and also reads msg.sender or \
         tx.origin. By default an account is the low 160 bits of its Starknet address, and \
         Ethereum addresses claimed in the registry are ignored. Signatures still recover \
         Ethereum addresses, so a permit or meta-transaction signed by an Ethereum key works, \
         but that key's account does not appear as its Ethereum address in msg.sender: tokens \
         sent to the Ethereum address can be moved by signature (permit) but not by a direct \
         call from the account. `[addresses] ethereum_accounts = true` honours claims \
         everywhere (msg.sender, tx.origin and typed address arguments), at the cost of one \
         registry call per msg.sender read.";
    VALUE = "HD0110", Mapped,
        "msg.value is an amount of the network's value token",
        "no action needed; the registry admin sets the value token (ETH or STRK) once per network",
        "Starknet has no native value. msg.value is the amount of the value token (an ERC20 named \
         by the alias registry) that the caller approved and the contract pulled on entry \
         (`__evm_call_value`). A call with value approves the callee, which pulls the amount; \
         a callee that fails takes nothing. Sending value to an account is a plain transfer, \
         to known accounts only (HD0112).";
    BALANCE = "HD0111", Mapped,
        "balance reads the value token balance",
        "no action needed",
        "address.balance and selfbalance() read the value token balance of the address.";
    VALUE_RECIPIENT = "HD0112", Mapped,
        "value is paid only to a contract or a known Starknet account",
        "no action needed if value goes to msg.sender or to contracts; any other receiving account calls HdRegistry.register_account() once",
        "A call with value (and selfdestruct) to an address without a hyperdrive contract pays \
         the Starknet account behind that address. A Starknet account is seen at the low 160 \
         bits of its address, and the full address cannot be recovered from them, so the \
         account is known only if it is the transaction's account (msg.sender of a direct call, \
         tx.origin), an account that registered its low 160 bits in the alias registry \
         (`register_account()`, one call per account), an account that claimed its Ethereum \
         address (with `ethereum_accounts = true`), or a contract deployed at exactly that number. To \
         any other address the payment fails instead of losing the value: `call{value: v}` \
         returns false, `transfer` and `send`-and-require revert, selfdestruct reverts with \
         'hd: unknown beneficiary'. On the EVM the value would arrive. Typical case: a \
         marketplace paying a seller, or a vault withdrawing to a receiver, who is not the \
         sender of the transaction.";
    STORAGE = "HD0120", Exact,
        "storage slot mapped through the hyperdrive storage hash",
        "",
        "A 256-bit slot s is stored at Starknet storage address poseidon(s.high, s.low) mod \
         (2^251 - 256): a word below 2^251 as one felt at offset 0 (one storage read or write), a \
         larger word as the tag 2^251 + high at offset 0 and low at offset 1. Assumption A-STORAGE-HASH: \
         no two reachable slots collide. This is the same kind of assumption Solidity mappings \
         already make about keccak. With slot hashing (HD0123) the reachable slots include \
         2^255 + Poseidon(preimage) slots, separated as A-SLOT-HASH states.";
    TRANSIENT = "HD0121", Mapped,
        "transient storage is scoped by transaction hash",
        "no action needed",
        "tload/tstore use regular storage keyed by (transaction hash, slot), so values are \
         visible for exactly one transaction, including across re-entrant calls. Reentrancy \
         guards built on transient storage keep working. Assumption: transaction hashes are \
         unique.";
    IMMUTABLE = "HD0122", Exact,
        "immutable stored in a reserved storage slot",
        "",
        "Starknet classes are shared between instances, so immutables cannot live in code. They \
         are written once by the constructor to a reserved storage address and read back.";
    SLOT_HASH = "HD0123", Mapped,
        "mapping and array slots are hashed with Poseidon instead of keccak256",
        "no action needed; to keep keccak slots set [storage] slots = \"keccak\" in hyperdrive.toml",
        "solc places mapping values and dynamic array data at keccak256(key . slot). Where such a \
         hash is only used as a storage slot, hyperdrive computes it with Poseidon over the same \
         bytes instead: this saves a Starknet Keccak syscall (about 175k L2 gas) per mapping \
         access. Storage holds the same values as on the EVM, at renamed slots.\n\n\
         The pass turns off for the whole contract when a slot hash escapes (it is returned, \
         emitted, compared, stored as a value or passed to a call: HD0124) or a slot comes from \
         outside the storage layout (HD0125). To force keccak256 slots, set `[storage] slots = \
         \"keccak\"` in hyperdrive.toml. Off-chain tools that compute a mapping entry's slot \
         (eth_getStorageAt) must use hyperdrive's slot function.";
    SLOT_HASH_ESCAPE = "HD0124", Info,
        "slot hashing off: a storage slot hash is used outside storage",
        "keep mapping slots inside storage (do not return, emit, compare or store them) to save a Keccak syscall per mapping access",
        "hyperdrive replaces keccak256 mapping and array slots by a cheaper Poseidon slot only when \
         no slot hash can be observed: the contract would otherwise see a different value than on \
         the EVM. This contract uses a slot hash for something other than a storage slot (shown at \
         the location), so every slot keeps keccak256 (HD0120). This is correct, only more \
         expensive: each mapping access costs a Starknet Keccak syscall (about 175k L2 gas).";
    SLOT_HASH_EXTERNAL = "HD0125", Info,
        "slot hashing off: a storage slot comes from outside the storage layout",
        "avoid raw slot access from calldata (extsload, StorageSlot with a caller-given slot) to get Poseidon mapping slots",
        "A storage slot computed from calldata, memory, storage values or a call can name any slot, \
         including keccak256-derived mapping slots by their EVM numbers. hyperdrive then keeps \
         solc's keccak256 slots for the whole contract, so such access sees the EVM's layout. \
         This is correct, only more expensive: each mapping access costs a Starknet Keccak syscall \
         (about 175k L2 gas).";
    LOG = "HD0130", Mapped,
        "EVM log emitted as a Starknet event",
        "indexers read topics from event keys and data from event data",
        "logN(p, s, t1..tN) becomes a Starknet event with keys [t1..tN] (each u256 as two felts) \
         and the memory bytes as data. Topic 0 is the Solidity event signature hash, as on Ethereum.";
    EXTCODESIZE = "HD0140", Mapped,
        "code size check means 'is a hyperdrive contract' on Starknet",
        "no action needed for solc's check before external calls; review code-length checks on users (HD0143)",
        "extcodesize(a) returns 1 if a is the alias of a contract registered with the hyperdrive \
         registry, else 0. Accounts are not registered, so they read as code-less, as EOAs do on \
         Ethereum. solc inserts this check before high-level external calls (`I(a).f()`), where \
         it keeps its meaning, also when a is msg.sender.";
    EOA_CHECK = "HD0143", Divergent,
        "code-length check on a user address: Starknet smart accounts read as code-less",
        "acknowledge if callers are users; use an allowlist or an ERC165 check to tell contracts from users",
        "extcodesize reports code only for hyperdrive contracts, so a Starknet account reads as \
         an EOA (code length 0), as a user does on Ethereum. Every other Starknet contract (native \
         contracts, smart-contract wallets) also reads as code-less, while on Ethereum a contract \
         or smart wallet has code. A check like `msg.sender.code.length == 0` used to block \
         contracts, or to decide whether to call a receiver hook, treats such callers as EOAs. \
         solc's own check before a call to msg.sender is HD0140, not this.";
    EXTCODEHASH = "HD0141", Divergent,
        "extcodehash returns a Starknet class hash for a contract, keccak256(\"\") otherwise",
        "acknowledge if you only tell contracts from accounts, or compare against zero or keccak256(\"\")",
        "extcodehash(a) returns the class hash deployed at a when a is a hyperdrive contract (or a \
         linked library), which never equals an EVM code hash. Any other address has no code (as \
         extcodesize says, HD0140) and returns keccak256(\"\"), the EVM's hash of an existing \
         account without code; the EVM returns 0 instead for an address that never had a nonce, \
         balance or code, which Starknet cannot tell apart.";
    EXTCODECOPY = "HD0142", Divergent,
        "extcodecopy reads zero bytes: hyperdrive contracts have no EVM bytecode",
        "acknowledge if only accounts' code is read (EIP-7702 prefix checks, `code.length`), or if a contract's code is only compared with a prefix no contract has",
        "extcodecopy(a, t, f, n) (and `a.code`) writes n zero bytes at t. For an address that is \
         not a hyperdrive contract this is the EVM's result: it has no code (extcodesize gives 0, \
         HD0140), and bytes past the end of code read as zero, so `a.code` is empty. A hyperdrive \
         contract has a Starknet class, not EVM bytecode: extcodesize gives 1 and its code reads \
         as one zero byte, where the EVM copies its bytecode. Serving solc's deployed bytecode \
         instead would put the EVM code into every class (measured in SPEC.md) and still differ \
         for immutables. An EIP-1167 clone (HD0175) does have EVM code: extcodesize, \
         extcodehash and extcodecopy of a clone read its proxy bytes and immutable args as on \
         the EVM.";
    GAS = "HD0150", Divergent,
        "gasleft() returns a fixed value (2^64 - 1), not remaining gas",
        "acknowledge, or remove logic that depends on exact gas amounts",
        "gas() returns the constant 2^64 - 1: Starknet does not expose remaining gas in EVM units. \
         Code that compares gasleft() against a threshold always takes the large-gas branch. Passing \
         gas() as the gas argument of a call is fine and not reported.";
    BLOCK_TIME = "HD0151", Divergent,
        "block.timestamp / block.number follow Starknet block cadence",
        "acknowledge if your logic uses wall-clock windows, not block counts",
        "Values come from get_block_info. Timestamps are wall-clock seconds and comparable; block \
         numbers advance at Starknet's cadence, so block-count based durations change meaning.";
    CHAINID = "HD0152", Mapped,
        "block.chainid is the Starknet chain id",
        "no action needed; EIP-712 domains will use the Starknet chain id",
        "chainid() returns the Starknet chain id felt (for example 'SN_MAIN') as a number.";
    BLOCKHASH = "HD0153", Divergent,
        "blockhash uses Starknet block hashes, unavailable for the last 10 blocks",
        "acknowledge, or avoid blockhash",
        "blockhash(n) is the Starknet block hash (a felt) from get_block_hash_syscall. As on \
         the EVM, it is 0 unless current - 256 <= n < current. Starknet serves only blocks at \
         least 10 behind the current one, so blockhash(current - 1) .. blockhash(current - 9) \
         are 0 on Starknet where the EVM has a hash; blockhash(block.number - 1) is always 0. \
         Block numbers also follow Starknet's cadence (HD0151).";
    BLOCK_MISC = "HD0154", Divergent,
        "fee and coinbase values have no Starknet equivalent",
        "acknowledge; these return fixed values",
        "coinbase returns the sequencer address alias; gaslimit, basefee, gasprice, blobbasefee \
         and blobhash return 0.";
    RANDOMNESS = "HD0155", Divergent,
        "block.prevrandao / difficulty is the Starknet block hash 10 blocks back",
        "acknowledge if the value is only reported or mixed with other entropy; use an oracle (for example a VRF) for randomness",
        "Starknet has no protocol randomness. prevrandao() and difficulty() return the hash of \
         block number - 10, the newest block whose hash Starknet serves (0 in the first 10 \
         blocks), as a number. Like the EVM's PREVRANDAO it is known before the block, public, \
         different in every block and open to influence by the block producer (the \
         sequencer); it is not randomness on either chain. Its value never equals the EVM's.";
    CALL = "HD0160", Mapped,
        "external call routed through the alias registry",
        "target addresses resolve through aliases or link symbols in hyperdrive.toml",
        "call/staticcall resolve the 160-bit target to a Starknet address, then invoke its \
         `__evm_call` entry point with the same calldata. Calls to native Cairo contracts go \
         through a generated adapter listed in the profile.";
    CALL_FAILURE = "HD0161", Mapped,
        "a failing external call returns false with its revert data (Starknet v0.13.4 or later)",
        "no action needed; deploy to a network running Starknet v0.13.4 or later",
        "Since Starknet v0.13.4 (mainnet since March 2025) a panic in a called contract returns \
         control to the caller, and the callee's storage writes, deployments, events and L1 \
         messages are rolled back: the EVM's semantics for a failed call, so try/catch and \
         `(bool ok, ) = a.call(...)` observe `false` and the revert data. The cases where Starknet \
         still aborts the transaction are avoided by construction: calls to addresses without a \
         contract never reach a syscall (they succeed with no data, as on the EVM), and contracts \
         created by `new`/create/create2 run their Solidity constructor in a separate call \
         (`__hd_init`), so a constructor revert yields address 0 instead of aborting. Older \
         networks abort the whole transaction on any callee failure.";
    DELEGATECALL = "HD0162", Mapped,
        "delegatecall runs the target's class on this contract's storage (library call)",
        "no action needed",
        "delegatecall maps to library_call_syscall with the target's class hash: the target's \
         code runs on this contract's storage with the same caller, value and address, as on the \
         EVM. The entry point `__evm_delegatecall` only runs when armed by a delegatecall in the \
         same storage, so it cannot be called directly to forge msg.value. Immutables are the \
         target's, as on the EVM.";
    CALLCODE = "HD0167", Blocked,
        "callcode is deprecated and not supported",
        "use delegatecall",
        "callcode is a deprecated precursor of delegatecall with different msg.sender and \
         msg.value rules.";
    CREATE = "HD0163", Mapped,
        "`new Contract` deploys the child's class declared in the alias registry",
        "declare each child class once per network: registry.declare(selector(name), class_hash)",
        "create maps to deploy_syscall with the hyperdrive-compiled class of the child, which the \
         registry admin declares once per network under the contract's name. The child is \
         registered at the address the EVM's CREATE would give it, so addresses match (with \
         `[addresses] contract_aliases = \"starknet\"` it is the low 160 bits of the child's \
         Starknet address instead, HD0169). Value sent along is escrowed in the registry and \
         reaches the child before its constructor runs.";
    PRECOMPILE = "HD0168", Blocked,
        "this precompile is not supported",
        "every precompile of the Osaka EVM (0x01..0x11, 0x100) is supported; this one is from a later fork",
        "All Osaka EVM precompiles (0x01..0x11, 0x100) are supported with EVM-identical results \
         (modexp: moduli up to 32 bytes). This address is from a later fork or is not a standard precompile.";
    CREATE2 = "HD0166", Mapped,
        "`new Contract{salt: s}` deploys at the EVM's CREATE2 address",
        "declare each child class once per network, as for create",
        "The contract embeds the EVM creation code of its children, so the init code, its hash \
         and `type(C).creationCode` are the EVM's. The registry gives the child the alias \
         keccak256(0xff, creator, salt, keccak256(init code))[12..], so predicted addresses \
         (including hard-coded init code hashes for the same solc version and settings) hold. \
         The Starknet address itself differs. Value works as for create. With `[addresses] \
         contract_aliases = \"starknet\"` the child is the low 160 bits of its Starknet address \
         instead, a function of the creator, the salt and the init code hash (HD0169).";
    CREATE_UNRESOLVED = "HD0165", Blocked,
        "copies contract code from an offset that is not a known child contract",
        "hyperdrive follows a child's code offset only through a variable that is never reassigned; report the contract",
        "hyperdrive embeds the EVM creation code of each contract this one creates and \
         recognises `new Contract` where that code is copied: `datacopy(t, \
         dataoffset(\"Contract\"), s)`, also when solc's optimizer bound the offset to a \
         variable that is never reassigned (hd-lower `dataprop.rs`). Any other `datacopy` \
         would copy no code, so the following `create` would fail with 'hd: create of \
         unknown object'. Reported where the copy is.";
    RAW_CREATE = "HD0173", Blocked,
        "creates a contract from raw EVM init code, which hyperdrive cannot run",
        "create contracts with `new Contract(...)` so hyperdrive compiles the child; report the contract if the init code is a fixed probe like Seaport's",
        "hyperdrive creates only contracts it compiled: the creator carries the child's \
         creation code as a nested object (`new Contract`). In a contract without such \
         children, `create`/`create2` can only receive hand-written EVM init code, which \
         hyperdrive cannot execute: at run time the creation reverts with 'hd: create of \
         unknown object'. Exception: init code in hyperdrive's table of known payloads \
         (HD0174) is created as a shared class that behaves as its runtime code.";
    KNOWN_INIT_CODE = "HD0174", Mapped,
        "creates Seaport's TLOAD probe from raw init code: deployed as the shared class HdTloadProbe",
        "no action needed; `hyperdrive deploy` declares HdTloadProbe once per network ('hd.probe.tload')",
        "The init code 0x6002601e613d5c3d52f3 (Seaport 1.6 ReentrancyGuard \
         `_prepareTloadTest`) returns the runtime code 0x3d5c: RETURNDATASIZE TLOAD STOP. \
         Every call to it succeeds with no return data where TLOAD exists, so Seaport \
         finds transient storage supported. hyperdrive's `create` recognises exactly these \
         10 bytes (rt::create::known_init) and deploys the shared class HdTloadProbe, \
         whose entry points do the same (tload, no data); the probe gets the EVM's CREATE \
         address and is registered like any created contract. Transient storage itself is \
         HD0121. Any other raw init code is HD0173.";
    CLONE_CREATE = "HD0175", Mapped,
        "creates a minimal proxy (EIP-1167 clone, EIP-3448 meta proxy, ERC-1967 clone): deployed as the shared class HdClone",
        "no action needed; `hyperdrive deploy` declares HdClone once per network ('hd.clone')",
        "OpenZeppelin Clones (`clone`, `cloneDeterministic`, `cloneWithImmutableArgs`), Solady \
         LibClone (`clone`, `clone_PUSH0`, clones with immutable args, `deployERC1967`, \
         `createDeterministicERC1967`), 0xSplits v2 Clone, wighawag ClonesWithImmutableArgs, \
         EIP-3448 meta proxies (Euler's MetaProxyDeployer) and the ERC-6551 registry create a \
         contract from raw init code whose runtime code delegatecalls an implementation (fixed, \
         or read from the ERC-1967 slot) with the calldata, possibly followed by bytes of its own \
         code, and returns or reverts with its return data. hyperdrive's `create` recognises \
         exactly these init codes (rt::create::clone_of, proved in Clones.lean) and deploys the \
         shared class HdClone at the EVM's CREATE or CREATE2 address: each call runs the \
         implementation's class by library call on the proxy's storage, with the caller, value \
         and static flag of the call. extcodesize, extcodehash and extcodecopy of the proxy read \
         its EVM runtime code, so `fetchCloneArgs`, `argsOnClone` and ERC-6551's `token()` work. \
         Other proxy init codes (Solady's ERC-1967 beacon and `ERC1967I` proxies, v0.0.150's \
         `clone(implementation, data)`) still revert as unknown (HD0173). Reported at a create \
         in a contract that carries the proxy bytes; whether the init code at run time is a \
         proxy is decided when it runs.";
    CODE_DATA_CREATE = "HD0176", Mapped,
        "creates a code-data contract (CodeDeployer): deployed as the shared class HdClone holding its bytes",
        "no action needed; `hyperdrive deploy` declares HdClone once per network ('hd.clone')",
        "Balancer v2's CodeDeployer (BaseSplitCodeFactory, also Pendle v2) creates a contract \
         from the 32-byte init code 0x602038038060206000396000f3fe..fe followed by data: the \
         init code returns the data, which becomes the contract's code. Factories use such \
         contracts to store creation code over the code size limit and read it back with \
         extcodecopy. hyperdrive's `create` recognises exactly this prefix \
         (rt::create::clone_of, proved in StoredCode.lean) and deploys the shared class HdClone at \
         the EVM's CREATE or CREATE2 address holding the bytes, so extcodesize, extcodehash \
         and extcodecopy read them as on the EVM. If the bytes are a minimal proxy runtime the \
         contract forwards as one (HD0175). Otherwise its code is not run: a call to it stops \
         with no data when the bytes start with STOP (0x00) or are empty, as on the EVM, and \
         fails with no data otherwise (on the EVM it would run them as code).";
    STORED_CREATE = "HD0177", Mapped,
        "creates a contract from init code read back from contract code: deployed when it starts with a creation code named in `[create] stored`",
        "name the contracts whose creation code the factory stores in hyperdrive.toml `[create] stored`; any other init code reverts",
        "A factory that keeps a creation code in code-data contracts (HD0176, Balancer v2's and \
         Pendle v2's BaseSplitCodeFactory) reads it back with extcodecopy, appends the \
         ABI-encoded constructor arguments and creates from the result. hyperdrive knows the EVM \
         creation code of each contract named in `[create] stored` (and of each contract the \
         factory embeds with `type(C).creationCode`): `create` deploys the class of the first \
         such contract whose code is a prefix of the init code (same length, keccak256 equal; \
         rt::create::stored_of, proved in StoredCode.lean), at the EVM's CREATE or CREATE2 \
         address, with the remaining bytes as constructor arguments, as `new` does. Any other \
         init code reverts with 'hd: create of unknown object'. Without `[create] stored` this \
         is HD0173. Reported at a raw create in a contract that reads code (extcodecopy).";
    CREATE_PREDICTION = "HD0169", Divergent,
        "computes an EVM CREATE or CREATE2 address, but contracts are the low 160 bits of their Starknet address here",
        "set `[addresses] contract_aliases = \"create\"` (the default), or acknowledge HD0169 if the computed address is never compared with a real one",
        "With `[addresses] contract_aliases = \"starknet\"` a contract's 160-bit address is the \
         low 160 bits of its Starknet address, and create/create2 return that. An address \
         computed the EVM way, keccak256(0xff ++ deployer ++ salt ++ init code hash) for CREATE2 \
         or keccak256(rlp([deployer, nonce])) for CREATE, names no contract. Reported where the \
         source builds such a preimage (a 0xff or 0xd6/0x94 prefix byte, as in \
         `abi.encodePacked(bytes1(0xff), ...)` or `mstore8(p, 0xff)`). Not detectable: addresses \
         predicted off-chain or passed in as arguments or constants, and preimages built \
         without those literal bytes. Assumption A-LOW160 (recorded in ASSUMPTIONS.md): distinct \
         Starknet addresses a contract sees have distinct low 160 bits.";
    SELFDESTRUCT = "HD0164", Mapped,
        "selfdestruct sends the balance and stops (EIP-6780)",
        "no action needed, unless the contract self-destructs in the transaction that created it",
        "Since Cancun, selfdestruct only moves the contract's balance to the beneficiary and \
         stops; the contract and its storage stay. hyperdrive does exactly that. Only a contract \
         created in the same transaction is deleted on the EVM, which Starknet cannot do, so \
         that case fails the transaction ('hd: selfdestruct new contract') instead of diverging. \
         The beneficiary must be a contract or a known account (HD0112), else selfdestruct \
         reverts ('hd: unknown beneficiary').";
    LINK_LITERAL = "HD0170", Mapped,
        "hardcoded address resolved through a link",
        "the [links] entry in hyperdrive.toml says what the address is on Starknet",
        "Contracts at fixed Ethereum addresses (WETH, Permit2, oracles) live elsewhere on \
         Starknet. The literal stays a 160-bit alias, and the alias registry resolves it to the \
         contract the link names: one compiled with hyperdrive and deployed at that alias \
         (`translate`), or an existing Starknet contract (`native`).";
    UNLINKED = "HD0172", Blocked,
        "hardcoded address with no link",
        "add it to hyperdrive.toml: [links] NAME = { evm = \"0x...\", translate = \"Contract\" }",
        "A call to a fixed Ethereum address would reach nothing on Starknet. Say what the \
         address is: `translate = \"Contract\"` deploys a hyperdrive-compiled contract at that \
         alias (`deploy Contract(...) as x at NAME` in a scenario), `native = \"0x...\"` points \
         it at an existing Starknet contract that speaks `__evm_call`.";
    LIBRARY = "HD0171", Mapped,
        "linked external library: its own class, run by library call",
        "no action needed; declare the library classes `build` lists (`hyperdrive deploy` does)",
        "An external library (`linkersymbol(\"path:Lib\")`, called by delegatecall) is built as \
         its own class, and its address is the low 160 bits of that class hash. The calling \
         class embeds the class hash: a delegatecall to that address runs the library's class \
         by library call, on the caller's storage, at the caller's address, with its caller \
         and value (as DELEGATECALL does), so no instance is deployed (proved: Lean \
         `LinkProof.lib_delegatecall`). The build fails if two libraries' addresses collide. \
         Assumption A-LIBRARY: no contract alias equals a library's address. A library the build does not link \
         (outside the compiled sources) is looked up in the alias registry by name.";
    CODE_INTROSPECTION = "HD0180", Blocked,
        "runtime code introspection (codecopy/codesize/data*) is not supported",
        "move constant data into storage or calldata",
        "Outside the constructor, reading the contract's own bytecode has no Starknet meaning.";
    VERBATIM = "HD0181", Blocked,
        "verbatim bytecode cannot be translated",
        "replace inline bytecode with Yul",
        "verbatim_* injects raw EVM bytecode, which hyperdrive cannot see into.";
}

pub fn lookup(code: &str) -> Option<Code> {
    let code = code.to_ascii_uppercase();
    ALL.iter().find(|c| c.code == code).copied()
}
