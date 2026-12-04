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
  `h(slot) = poseidon(slot.high, slot.low) mod (2^251 - 256)`, with the value's
  low half at offset 0 and high half at offset 1. Assumption A-STORAGE-HASH:
  `h` has no collisions on reachable slots. This is the same kind of
  assumption the EVM already makes for keccak-based mapping slots.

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
  Planned: accounts controlled by an Ethereum key register their real
  Ethereum address after a signature check.
- Assumption A-ALIAS: aliases are unique (the registry refuses duplicates).

### Calls (implemented)
`call`/`staticcall` resolve the target alias and invoke `__evm_call` or
`__evm_staticcall` with the same calldata; return and revert data flow
back into `returndata`. A static frame turns `sstore`, `tstore` and `log`
into a failure of that frame. Calls to addresses without code succeed with
no data, and `extcodesize` is 1 exactly for registered contracts, as on the
EVM. A failing callee returns 0 locally, as on the EVM; on Starknet today it
reverts the transaction, so inspecting the success flag is HD0161.
`delegatecall`, `create` and precompiles are not supported yet.

### Links
Address literals and immutables that flow into call targets become link
symbols. The profile resolves each one as `translate` (compile with hyperdrive),
`native` plus `adapter` (generated ABI shim, tested, not proven) or
leaves it unresolved, which is a build error.

### Value
No address holds native value: `callvalue`, `balance` and `selfbalance`
are 0, and a call carrying value fails, which is exactly the EVM's
behaviour in a world without balances. Planned: map `msg.value` to a
configured ERC20 (`native_value`) through a value router.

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

Until M6 lands, this is checked by differential testing against revm, not
proven.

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
- [~] M5 environment mapping: aliases and external calls done
      (try: `hyperdrive test examples/Bank.scenario`); links and value pending
- [ ] M6 Lean: Yul semantics, Cairo-Core semantics, lowering proof, `prove`
