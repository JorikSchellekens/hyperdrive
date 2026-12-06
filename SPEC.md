# hyperdrive - SPEC

A Solidity-to-Starknet compiler that goes through Yul, with machine-checked
correctness proofs in Lean. It is built so that each environment
difference between the EVM and Starknet is surfaced, decided explicitly and
recorded.

Status of each part lives in the "Milestones" section at the bottom. This
file is the source of truth for goals and decisions. Update it when a
decision changes.

## 1. Goals

1. Compile real Solidity contracts (via `solc --ir`) into Starknet contract
   classes that behave like the original. "Behave like" is defined in section 5.
2. Back the core translation with a correctness theorem in Lean 4. Name
   every trusted component.
3. Make the developer experience excellent at every step. Each milestone
   ships a command you can run and get a feel for.
4. Make environment differences explicit. A difference is never silently
   papered over. Each one is classified, explained, and either handled by a
   recorded decision or rejected.

Non-goals (for now): gas equivalence, matching EVM bytecode-level
introspection (`extcodecopy` of real bytecode), and Vyper.

## 2. Pipeline

```
Solidity --solc --ir--> Yul objects --parse--> Yul AST
   --check--> env report (diagnostics, tiers)
   --lower--> Cairo-Core (structured IR, 1:1 with emitted Cairo)
   --print--> Cairo source + hyperdrive runtime library
   --cairo-lang (in-process)--> Sierra contract class (+ CASM)
```

Why Yul: it is small, it has existing Lean semantics, and it fixes the
Solidity semantics as solc understands them. solc is trusted.

Why Cairo source first, Sierra later: emitted Cairo is readable, so a
developer can open it, and the Cairo compiler handles Sierra details such as
gas, ap tracking and builtins. The lowering targets Cairo-Core, a restricted
subset with a direct, formalisable meaning. A Sierra backend can later
replace the printer and the Cairo compiler, which shrinks the trusted base.

Toolchain is self-contained: `hyperdrive` embeds the Cairo compiler
(crates `cairo-lang-*`, pinned) and fetches a pinned, checksum-verified
`solc` into `~/.hyperdrive/solc/`. `hyperdrive doctor` reports all of it.

## 3. Lowering design (proof-friendly by construction)

- Every Yul value is a `u256`. Yul arithmetic wraps mod 2^256, which matches
  `u256` wrapping ops in the runtime exactly.
- Each Yul function becomes one Cairo function:
  `fn f(ref ctx: Ctx, a: u256, ...) -> Result<(r1, ...), Halt>`.
- Yul `return`, `revert`, `stop` and `invalid` halt the whole call from
  any depth. They become `Err(Halt::...)`, propagated with `?`. This is the
  exception-monad reading of Yul semantics, so the code and the semantics
  share the same structure.
- Control flow maps 1:1: `if` -> `if`, `switch` -> `if/else` chain on `==`,
  `for` -> `loop` with an explicit post block, `break`/`continue` -> same,
  `leave` -> `return Ok(current return vars)`.
- EVM builtins become calls into the runtime library (`runtime/`), one
  function per builtin, each with a written spec and tests.
- Memory: a `Felt252Dict<u128>` of 16-byte chunks, so unaligned access
  works. `msize` is tracked.
- Calldata and returndata: `Span<u128>` chunks plus a byte length.
- Storage: a u256 slot maps to the Starknet storage base address
  `h(slot) = poseidon(slot.high, slot.low) mod (2^251 - 256)`. A value below
  2^251 (balances, addresses, small ints) is the single felt v at offset 0, so
  sload and sstore cost one storage syscall; a larger value is the tag felt
  2^251 + v.high at offset 0 (felts reach P = 2^251 + 17 * 2^192 + 1, so tags
  never equal a one-felt value) and v.low at offset 1. Zero is the felt 0, so
  unwritten storage reads 0. Assumption A-STORAGE-HASH:
  `h` has no collisions on reachable slots. This is the same kind of
  assumption the EVM already makes for keccak-based mapping slots.
- keccak256 caches digests per call frame, keyed by Poseidon of the input's
  length and chunks (KeccakProof.cache_eq; A-STORAGE-HASH covers the key).
  Solidity hashes a mapping key again for each access (an ERC20 transfer
  runs 5 keccaks on 3 inputs), and each Keccak syscall costs ~175k L2 gas.

### Fitting Starknet's class size limit

Starknet refuses to declare a class over 81,920 CASM felts
(`gateway.max_contract_bytecode_size`). Measured at about 9 CASM felts per
byte of EVM runtime code, a contract over roughly 6 KB of EVM code does not
fit in one class. Three measures, each separate from the lowering:

- The precompiles live in shared classes declared once per network and are
  run by library call (see Calls), so a contract that makes calls carries
  none of their code.
- `Ctx` keeps memory inline and boxes the rest of the frame (3 felts instead
  of 17 copied in and out of every runtime call), and the runtime's
  frame-level builtins are `#[inline(never)]`.
- Class splitting (hd-lower `split.rs`, a Yul -> Yul pass): when the main
  class is still over the limit, `build` splits the contract by function
  selector. Each class gets the runtime object with the cases of solc's
  dispatcher (`switch shr(224, calldataload(0))`) that it does not serve
  replaced by `invalid()`; the main class's entry points compute the same
  dispatcher value and send a call for a part class there by library call
  (same storage, caller and address: assumption A-SPLIT). The constructor
  moves to its own class too. Part classes are declared with the ABI `[]`,
  so their class hashes are known at build time and embedded in the main
  class (hd-cairo `class_hash.rs`, checked against starknet-rs vectors).
  Common token functions and `[split] main = ["sig(...)"]` stay in the main
  class. The plan is `out/<Contract>/split.json`; `run`, `test` and `bench`
  reuse it. Cost: one LibraryCall per call to a part (measure with `bench`).

## 4. Environment model

Every environment-dependent operation is classified into one of four tiers.
Diagnostics carry a stable code `HDxxxx` with docs and a suggested fix.

| Tier | Meaning | Build behaviour |
|---|---|---|
| exact | proven equivalent, no assumptions | silent |
| mapped | equivalent under a recorded profile assumption | note, listed in the certificate |
| divergent | semantics differ | warning until acknowledged in `hyperdrive.toml` |
| blocked | cannot be preserved | error, the source must change |

Decisions live in `hyperdrive.toml`. They are the hypotheses of the
correctness theorem, and `hyperdrive prove` prints them in its certificate.

### Addresses: alias mode (default, implemented)
Inside the contract, addresses stay 160-bit, exactly as Yul expects. The
`HdRegistry` contract (runtime/registry.cairo, one per network) maps
between a 160-bit alias and a Starknet address, for `caller`, `address`,
`origin`, `extcodesize` and call targets.

- A contract's alias is its EVM CREATE address,
  `keccak256(rlp([alias(deployer), nonce]))[12..]`, where the nonce counts
  the deployer's hyperdrive deployments. The constructor takes the registry
  address as its first argument and registers itself.
- Unregistered Starknet addresses (accounts) use their low 160 bits.
- Accounts controlled by an Ethereum key `claim` their real Ethereum
  address: the registry checks an EIP-191 `personal_sign` signature over the
  account's Starknet address (`verify_eth_signature`). Claimed aliases
  resolve to the account and count as having no code.
- Assumption A-ALIAS: an unregistered account's low 160 bits are not a
  registered alias. Registered aliases are unique and resolve back to their
  address: proved (Registry.lean), from the registry's guards.

### Calls (implemented)
`call`/`staticcall` resolve the target alias and invoke `__evm_call` or
`__evm_staticcall` with the same calldata; return and revert data flow
back into `returndata`. A static frame turns `sstore`, `tstore` and `log`
into a failure of that frame. Calls to addresses without code succeed with
no data, and `extcodesize` is 1 exactly for registered contracts, as on the
EVM. A failing callee returns 0 with its revert data and its effects rolled
back, as on the EVM: Starknet does this natively since v0.13.4 (HD0161,
mapped). Contracts created by other contracts are deployed in two phases
(an inert Starknet constructor, then `__hd_init` running the Solidity
constructor as an ordinary call), so a constructor revert yields address 0
instead of aborting the transaction, which a failing deploy_syscall would.
Precompiles ecrecover (0x01, Starknet's secp256k1 syscalls), sha256 (0x02,
its sha256 syscall), ripemd160 (0x03, in Cairo), identity (0x04) and
modexp (0x05, u256 modular arithmetic; moduli over 32 bytes fail at run
time), and bn254 ecAdd (0x06) and ecMul (0x07) (affine arithmetic in Cairo;
invalid points make the call fail, as on the EVM), the bn254 pairing
check (0x08: optimal ate pairing with every heavy step one circuit on
Cairo's AddMod/MulMod builtins; G2 subgroup checks included; generated by
scripts/pairing from a Python reference checked against py_ecc),
blake2f (0x09, in Cairo), the KZG point evaluation (0x0a, EIP-4844:
compressed points, versioned hash, the ceremony's [tau]G2), all of
bls12-381 (EIP-2537: G1/G2 add and MSM, pairing check, map to G1/G2 by
simplified SWU, isogeny and cofactor clearing; rt/bls.cairo, generated by
scripts/bls on the shared circuit engine scripts/circuits.py) and
P256VERIFY (0x100, EIP-7951, the secp256r1 syscalls) give the EVM's
results and are exact (also through delegatecall). That is every
precompile of the Osaka EVM; HD0168 remains for precompiles of later forks.
Contracts carry no precompile code: rt::precompile::call runs it by
library call in shared classes (runtime/precompiles.cairo), each declared
once per network and registered by the registry admin with
`declare(name, class_hash)`; `hyperdrive build` writes them next to the
contract. One class with every precompile is 134,395 CASM felts, over
Starknet's 81,920-felt declare limit, so they are split by address:
HdPrecompiles as `'hd.precompiles'` (0x01..0x09, 0x100; 72,091 felts) and
HdPrecompilesBls as `'hd.precompiles.bls'` (0x0a..0x11; 68,430 felts),
routed by rt::precompile::class_of. `hyperdrive bench` lists these
infrastructure classes' sizes against the limit. `selfdestruct` (HD0164) has Cancun
semantics (EIP-6780): the balance moves to the beneficiary and the frame
stops; a contract created in the same transaction (its creation tx hash is
recorded) would be deleted on the EVM, which Starknet cannot do, so that
case fails the transaction. `callcode` (HD0167, deprecated since
EIP-7 and unreachable from Solidity outside assembly) is not supported. External library addresses (`linkersymbol`, HD0171)
resolve through the registry by library name. `block.chainid` is the
Starknet chain id; the local runner and revm both use `'SN_LOCAL'` so
EIP-712 domains agree in `diff`.

`delegatecall` (implemented) runs the target's class on this contract's
storage with `library_call_syscall`, entering `__evm_delegatecall`, so
caller, `address()`, `msg.value` and the static flag carry over as on the
EVM. That entry point refuses to run unless a one-shot flag is armed in the
executing storage, which only a delegatecall of that contract does (armed
right before the library call, cleared right after and at entry); a direct
external call cannot forge `msg.value` through it. Immutables in the
delegated frame are the target's, as on the EVM where they are part of its
code: the frame records the target's address and reads them through its
`__hd_immutable` entry point.

`create` and `create2` (implemented, rt/create.cairo): each contract
embeds the EVM creation code of the contracts it creates, so `datacopy` of
a child object yields the EVM's bytes and init code, its hash and
`type(C).creationCode` match the EVM. `create` deploys the class the
registry admin declared for that name (`declare`) with the bytes after the
code as constructor arguments, and returns the child's alias: for CREATE
`keccak(rlp([creator, nonce]))[12..]` with contract nonces from 1
(EIP-161), for CREATE2 `keccak(0xff ++ creator ++ salt ++
keccak(init code))[12..]`, computed by the registry so no contract can pick
its child's alias. A reverting constructor or a taken address makes
`create` return 0 with the revert data, and the creator's nonce still
advances, as on the EVM. Value (`new C{value: v}`) is escrowed in the
registry (`fund_create`) and moved to the child when it registers, before
its constructor runs, so `msg.value` and the child's balance are the EVM's;
a failed creation refunds it, and too small a balance fails before the nonce
advances. The registry emits `Registered` for every contract,
which the runner uses to adopt created children as instances.

### Links (implemented)
An address literal used as a call target (HD0170) must be named in
`hyperdrive.toml`, otherwise the build stops (HD0172):

```toml
[links]
FEED = { evm = "0x5f4eC3Df9cbd43714FE2740f5E3616155c5b8419", translate = "PriceFeed" }
```

The literal stays a 160-bit alias; the registry resolves it. `translate`:
the registry admin calls `pin(deployer, alias)` and the deployer's next
contract gets that alias (scenario: `deploy PriceFeed(...) at FEED`; the EVM
side moves the contract there, like Foundry's `deployCodeTo`). `native`:
`link(alias, starknet_address)` for an existing contract that speaks
`__evm_call`, or, with `adapter = "IFace"`, an existing Cairo contract
called through a generated adapter (tested, not proven). The adapter is a
class the calling contract runs with `library_call_syscall`, so the native
contract sees the calling contract as caller; it decodes the EVM calldata
of an interface function, calls the snake_case Cairo entry point
(`balanceOf` -> `balance_of`) and ABI-encodes the result. Types: uint8 to
uint256, bool, address (aliases map to Starknet addresses both ways). The
registry admin calls `link(alias, native)` and `set_adapter(alias, class)`.
Native links have no EVM twin, so `diff` refuses them; `hyperdrive run`
exercises them (locally `native = "$value_token"` is the runner's token).
`build` prints the registry calls and ASSUMPTIONS.md lists each link.

### Value (implemented)
The registry admin sets the network's value token once (`set_value_token`:
ETH or STRK; the local runner deploys `HdValue`, a minimal ERC20). Value
moves by pull, so a failing callee takes nothing, as on the EVM:

- An external call with value: the account approves the contract, then
  calls `__evm_call_value(calldata, value)`, which `transfer_from`s the
  amount before running with `callvalue = value`.
- `call` with value from a contract: fails without running the callee if
  the balance is too small; to an address without code it is a plain
  `transfer`; otherwise it approves the callee and calls its
  `__evm_call_value`. Value in a static frame halts that frame.
- `balance(a)` and `selfbalance()` read the token balance.

Without a value token every balance is 0 and every value transfer fails.
`diff` and `test` fund each test account with 100 ether on both chains and
compare every balance at the end.

### Two ABIs
Each compiled contract exposes `__evm_call(calldata)` (raw EVM ABI, for
existing tooling via an RPC adapter) and, in a later milestone, typed
Cairo-ABI entry points.

## 5. Correctness statement (target)

For a compiled contract C and its Yul source Y, and any sequence of external
calls: storage (through `h`), return data, revert or success, and emitted
events of C match Y's Yul semantics, excluding gas. Out of gas is an allowed
divergence. This holds under the profile's mapped assumptions.

Trusted computing base, made explicit: solc (Solidity to Yul), the Yul
parser, the Cairo-Core printer, the Cairo compiler, the runtime library's
conformance to its specs (tested, and specified in Lean over time), the
Sierra-to-CASM compiler and the Starknet OS.

What is proved (proofs/, Lean 4 core, no Mathlib, no `sorry`):

- `lower_correct`: for every Yul statement execution (big-step, relational,
  arguments right to left), its Cairo-Core lowering has an execution from
  any environment agreeing on Yul's variables, ending in the same state with
  a corresponding outcome (normal, break, continue, leave, halt). Builtins
  and calls are an oracle shared by both sides, so the result holds for any
  meaning of sstore, call, keccak256 and so on.
- `call_correct`: the same for function bodies (return variables, `leave`).
- `program_correct`: whole programs of user functions over any builtin
  semantics, at every call depth.

The lowering in Lean (`Hyperdrive.lowerS`) mirrors crates/hd-lower rule by
rule, including the continue-wrapper (`let stop = loop { body; break false };
if stop { break }`) used for loops whose body contains `continue`, since a
Cairo `continue` would skip the `post` block. Name mangling, ANF temporaries
and `?` propagation live in the trusted printer. The runtime builtins'
agreement with the EVM is tested against revm, not proved.

`hyperdrive prove` builds the embedded proof with `lake`, rejects `sorry` and
non-standard axioms, and with a contract writes out/<Name>/CERTIFICATE.md:
theorems, axioms, environment hypotheses, what is tested and what is trusted.

## 6. Developer experience

Commands, each available from the milestone that introduces it:

- `hyperdrive doctor` - toolchain status, fetches pinned solc.
- `hyperdrive yul <file.sol>` - show the Yul that solc produced, pretty-printed.
- `hyperdrive check <file.sol>` - environment report with source-mapped
  diagnostics.
- `hyperdrive build <file.sol>` - compile and write `out/<Name>/`: the
  Sierra contract class, CASM, the generated Cairo source and
  `ASSUMPTIONS.md` (the environment hypotheses this build relies on).
- `hyperdrive run <file.sol> [--args ".."] [--from bob] <steps...>` -
  deploy locally and execute steps on the compiled Cairo; returns, reverts
  and events are ABI-decoded. Steps: `f(1)`, `bob: g()`, `token.f(..)`,
  `deploy Token(..) as token`, `from bob`. Accounts (alice, bob, carol,
  dave) and instance names work wherever an address is expected.
- `hyperdrive diff <file.sol> ...` - same arguments as `run`; also runs
  solc's bytecode on revm and compares returns, reverts, events and every
  touched storage slot. Prints EVM gas and Cairo steps.
- `hyperdrive test [paths]` - run every `Name.scenario` (next to
  `Name.sol`) through `diff` on both optimized and unoptimized Yul.
  Scenario lines: `deploy <ctor args>`, `from <account>`, calls, `#` comments.
- `hyperdrive prove` - check the Lean proofs and print the certificate.
- `hyperdrive cache [--clean]` - size and location of the build cache.

Fast feedback:
- Steps are replayed against the ABIs before compiling (names, arities,
  constructor args, instances, accounts), with "did you mean" suggestions.
- Build cache: `~/.hyperdrive/cache/<ab>/<sha256>.gz`. A key hashes
  everything a compile reads: the generated Cairo files (path and text),
  a fingerprint of every corelib file, the Cairo version, hyperdrive's
  version, the source of the compile driver (`hd-cairo/src/compile.rs`),
  the compile options (`HD_INLINE`) and the class path. Values are only
  written after a successful compile (tmp file + rename). Size capped,
  LRU by mtime. solc output is memoized per process.
- A revert or failure re-runs that call with a trace (only after it
  failed, so deployed classes and step counts are unchanged; `@src`
  reaches Cairo only as comments) and maps the Sierra statements, via the
  Cairo debug info and the `// @src` comments, to a Solidity line.
- `hyperdrive test -j N` runs scenarios in parallel (default: half the
  cores, at most 4) and prints them in input order; `--timings` prints a
  per-phase breakdown for any command.

UX principles: errors point at Solidity lines, not Yul. Every
diagnostic says what to do next. Output is quiet by default and becomes
detailed with `-v`. No command needs anything installed beyond
`hyperdrive` itself.

## 7. Repository layout

```
crates/hyperdrive     CLI (bin: hyperdrive)
crates/hd-solc        pinned solc fetch + standard-json driver
crates/hd-yul         Yul lexer/parser/AST/printer, source locations
crates/hd-check       environment classification + diagnostics
crates/hd-lower       Yul -> Cairo-Core -> Cairo source
crates/hd-cairo       in-process Cairo compile + execution harness
crates/hd-evm         revm harness for differential testing
runtime/              hyperdrive Cairo runtime library
examples/             Solidity contracts used in demos and tests
proofs/               Lean 4 project: semantics, lowering, theorems
```

## 8. Milestones

- [x] M0 skeleton, spec, `doctor`
- [x] M1 Yul frontend, `yul`
- [x] M2 `check`
- [x] M3 lowering + runtime, `build`, `run`
- [x] M4 contracts: storage, events, constructor; `diff` and `test` vs revm
      (try: `hyperdrive test examples`)
- [x] M5 environment mapping: aliases, Ethereum-key accounts, external
      calls, delegatecall, create, links (translated and native with
      adapters), value (try: `hyperdrive test examples`,
      `hyperdrive run examples/Wallet.sol "fund{value: 5}()" "holdings()"`)
- [x] M6 Lean: Yul semantics, Cairo-Core semantics, lowering proof, `prove`
      (try: `hyperdrive prove examples/Token.sol`)
- [x] M7 real code: every Osaka precompile (try:
      `hyperdrive test examples/Bls.scenario`; a KZG proof costs 926,977
      Cairo steps + 167,677 AddMod/MulMod ops, a two-pair bls12-381 pairing
      check 1,252,497 steps + 180,140 ops, measured), `create2` at the EVM's addresses,
      immutables under delegatecall, `new` with value, `selfdestruct`,
      library linking, symlinked dependencies,
      signed EIP-2612 permits in scenarios (`erin signs token.permit(...)`);
      unmodified OpenZeppelin v5.1.0 ERC20 (Burnable, Permit, Ownable) and
      ERC721 (Enumerable, URIStorage, AccessControl) match the EVM
      (try: `scripts/fetch-oz.sh && hyperdrive test tests/oz`)
- [x] M8a runtime proofs, word arithmetic: rt/word.cairo transcribed in
      proofs/Hyperdrive/Word.lean and proved equal to the Yellow Paper
      definitions (sub, not, slt, sdiv, smod, exp, addmod, shl, shr, sar,
      byte, signextend); checked by `prove` and listed in certificates
      (try: `hyperdrive prove`)
- [x] M8b runtime proofs, memory: rt/memory.cairo's chunked mload and
      mstore proved to read and write exactly the EVM's bytes at every
      offset (proofs/Hyperdrive/Memory.lean)
- [x] M8c runtime proofs, byte copies: mstore8 and copy_from_bytes
      (calldatacopy, codecopy, returndatacopy, mcopy), whole-chunk windows
      at any source alignment included, write exactly the source bytes;
      memory reads into Bytes (return, revert, keccak256) are chunk-wise
      and exact
- [x] M8d runtime proofs, keccak and storage: keccak256 hands the syscall
      exactly memory[p..p+n] (byte-reversed 16-byte chunks, given
      corelib's u128_byte_reverse spec) and returns the big-endian digest; sload/sstore
      (and the transient and internal namespaces) behave as the EVM's word
      map, under Poseidon collision resistance (Keccak.lean, Storage.lean)
- [x] M8e runtime proofs, boundaries: calldata, returndata, revert data
      and event data cross a Starknet call as exactly the sender's bytes
      (Boundary.lean)
- [x] M8f runtime proofs: call frames and rollback, create, the registry:
      the caller sees a callee's return, revert or halt as the EVM's
      success flag and bytes; calls with value move the EVM's balances
      and leave no approval; the CREATE preimage is the Yellow Paper's
      RLP and CREATE2's is EIP-1014's; nonces advance as on the EVM; the
      registry stays consistent, so aliases are unique and resolve back
      (Frames.lean, Create.lean, Registry.lean; try: `hyperdrive prove`)
- [x] M9 deployable and cheaper: `hyperdrive bench` prices every call in
      Starknet L2 gas and checks class sizes; every example and the
      OpenZeppelin ERC20, ERC721, ERC1155, ERC4626, Governor, Timelock and
      VestingWallet contracts fit Starknet's class size limit (precompile
      classes, boxed frame, class splitting; try:
      `hyperdrive bench examples/Token.scenario`). An ERC20 transfer costs
      2.45M L2 gas, from 12.4M (target 2.5M; native Cairo 528k): table
      shifts, chunk-wise keccak input and memory copies, one felt per
      storage word, and a per-frame keccak cache.
- [ ] M10 performant in general (agreed 2026-12-06):
      [x] (a) native baselines: Cairo ERC721, ERC4626 and Governor in
      `hyperdrive bench` next to the ERC20, so each contract kind has a
      native-vs-compiled ratio. Done: OpenZeppelin Contracts for Cairo
      4.0.1 (fetched sha256-pinned into ~/.hyperdrive, compiled with the
      embedded Cairo 2.22) as component presets in bench/native/: ERC20
      with Ownable; ERC721 with Enumerable, URI storage and AccessControl
      (as HyperNFT); ERC4626 over an ERC20; ERC1155; Governor (settings,
      simple counting, 4% quorum fraction) over an ERC20Votes token.
      Every actor is an OZ account, so safe transfers check a real
      account. Same runner and harness, same cost model; event data of
      the called contract only, as for compiled calls. `bench` prints a
      compiled-vs-native table (L2 gas ratio, CASM felts) and adds the
      comparison columns to `--csv`. tests/oz gained Vault4626 and Multi
      (copies of the wider OZ set). Measured 2026-12-06 (try:
      `hyperdrive bench examples tests/oz bench`), L2 gas per call:

      | kind    | op (compiled call)                  | compiled | native | ratio |
      |---------|-------------------------------------|---------:|-------:|------:|
      | ERC20   | transfer (Token)                    |    2445k |   580k |  4.2x |
      | ERC20   | transferFrom (Token)                |    3622k |   836k |  4.3x |
      | ERC20   | approve (Token)                     |    1752k |   334k |  5.3x |
      | ERC20   | balanceOf (Token)                   |     747k |   188k |  4.0x |
      | ERC20   | transfer (HyperToken)               |    1748k |   580k |  3.0x |
      | ERC20   | transferFrom (HyperToken)           |    2711k |   836k |  3.2x |
      | ERC20   | approve (HyperToken)                |    1529k |   334k |  4.6x |
      | ERC721  | mint (HyperNFT, safe, with URI)     |    6269k |  2045k |  3.1x |
      | ERC721  | transferFrom                        |    6349k |  1979k |  3.2x |
      | ERC721  | safeTransferFrom to an account      |    5656k |  1838k |  3.1x |
      | ERC721  | approve                             |    1795k |   320k |  5.6x |
      | ERC721  | ownerOf / balanceOf                 | 750k/754k | 171k/189k | 4.4x/4.0x |
      | ERC4626 | deposit (Vault4626)                 |    6738k |  1685k |  4.0x |
      | ERC4626 | withdraw                            |    7129k |  1841k |  3.9x |
      | ERC4626 | redeem                              |    5656k |  1542k |  3.7x |
      | ERC1155 | safeTransferFrom (Multi)            |    3576k |   952k |  3.8x |
      | ERC1155 | safeBatchTransferFrom (one id)      |    5009k |  1005k |  5.0x |
      | ERC1155 | setApprovalForAll                   |    1759k |   262k |  6.7x |
      | ERC1155 | balanceOf                           |    1108k |   209k |  5.3x |
      | Governor| propose / castVote                  | n/a (Gov.sol does not build: one function over the class limit) | 850k / 1483k | - |

      CASM felts, compiled (all classes incl. constructor and split parts)
      vs native: Token 139073 (3 classes) vs 8487 (16.4x); HyperToken
      154345 (4) vs 8487 (18.2x); HyperNFT 191505 (4) vs 21551 (8.9x);
      Vault4626 210655 (6) vs 13385 (15.7x); Multi 177551 (4) vs 10452
      (17.0x); NativeGovernor 26512, NativeVotesToken 14231. Compiled
      calls cost 3.0x to 6.7x native L2 gas (where the gap goes needs
      `bench --profile`).
      (b) storage slot hashing pass: solc's keccak mapping slots become
      Poseidon slots when no slot hash escapes storage and no slot comes
      from outside (else keccak, with a diagnostic at the Solidity line);
      delegatecall frames check a per-storage slot-mode marker so code
      compiled with different modes never shares storage;
      (c) range analysis: provably small values (addresses, bools,
      lengths, counters) in felt arithmetic instead of u256;
      (d) solc's scratch space and free memory pointer (0x00-0x7f) in
      locals instead of the memory dictionary.
      Open for discussion: msg.sender registry lookup and value-token cost.
