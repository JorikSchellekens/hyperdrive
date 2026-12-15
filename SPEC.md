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
  assumption the EVM already makes for keccak-based mapping slots. With
  slot hashing (HD0123) the reachable slots include Poseidon slot hashes
  2^255 + Poseidon(preimage); A-SLOT-HASH below states their own
  separation.
- keccak256 caches digests per call frame, keyed by Poseidon of the input's
  length and chunks (KeccakProof.cache_eq; A-STORAGE-HASH covers the key).
  Solidity hashes a mapping key again for each access (an ERC20 transfer
  runs 5 keccaks on 3 inputs), and each Keccak syscall costs ~175k L2 gas.
  The cache shares the memory dictionary (key k mod 2^200 owns dictionary
  keys 2^32 + 4(k mod 2^200) + {0, 1, 2}, above every memory chunk key),
  so `Ctx` is three felts and a frame squashes one dictionary.

### Halts: values for success, panics for failure

A successful halt (`return`, `stop`) commits the frame, so it reaches the
entry point as `Err(Halt::..)` through `?`. A failing halt (`revert`,
`invalid`, `returndatacopy` past the end) undoes the whole Starknet call
anyway: the entry point (`rt::entry::finish_call`, `finish_constructor`)
always turns `Err(Halt::Revert(b))` into a panic with `['hd_revert', b..]`,
and nothing between a halt and the entry point can catch it (other frames
are other Starknet calls). So `rt::ctx::revert` and `rt::ctx::invalid`
panic at the halt with exactly that data, and a Yul function that cannot
reach `return`/`stop`/`selfdestruct` (hd-lower `halts.rs`, a fixed point
over the call graph) is lowered without `Result`: it returns its values
and its call sites have no `?`. In the Lean model this is the printer's
realisation of a `halt` outcome; Cairo-Core and `lower_correct` are
unchanged. Measured on examples/Token.sol: 92,626 -> 87,739 CASM felts.

### Passes before the lowering

Yul -> Yul passes (hd-lower `passes.rs`) run on each object before it is
lowered; `HD_NO_OPT=fold,memfwd,scratch` (or `all`) switches them off to measure
them. Each is separate from the lowering and justified on its own:

- Child-offset propagation (`dataprop.rs`, always on; only
  `HD_NO_OPT=dataprop` switches it off): `let x := dataoffset(l)` with `x`
  never assigned puts `dataoffset(l)` back at every read of `x`, keeping the
  `let`. The lowering recognises `new Child` by the syntax
  `datacopy(t, dataoffset("Child"), s)` (-> `rt::create::prepare`); solc's
  via-IR optimizer may bind the offset to a variable that two copies read
  (Seaport's ConduitController constructor hashes `type(Conduit).creationCode`
  and then creates the Conduit from the same `_4`), which the syntactic rule
  missed: the copy became a plain `codecopy` and `create2` reverted with
  'hd: create of unknown object'. `dataoffset(l)` is a constant that reads
  and changes no state (0 in rt::ctx), so the rewrite keeps every
  execution (Lean `PipelineProof.DataProp.dataprop_correct`, assuming
  `DataConst`). hd-check runs the same pass and reports a `datacopy` it
  still cannot resolve to a child (an offset passed through a function
  argument) as HD0165, blocked. `datasize` needs nothing: its argument is
  always a literal and its lowering depends only on it.
- Constant folding (`fold.rs`): a pure builtin applied to literals becomes
  the literal of its EVM value (Lean `PassesProof.fold_call`; `eval` is
  tested against revm opcode by opcode and proved equal to the Yellow
  Paper, `PipelineProof.eval_spec`; the whole pass is proved,
  `PipelineProof.fold_correct`), never-assigned variables bound to
  a literal are replaced by it, `iszero(iszero(c))` as a condition is `c`,
  and `if`/`switch` on a literal keep only the branch taken. solc's
  optimized Yul still computes `shl(160, 1)`, `not(31)` and error
  selectors at run time.
- Memory forwarding (`memfwd.rs`): `mload(o)` at a literal offset is
  replaced by the value last stored there when it is a literal or a
  never-reassigned variable in scope, tracked along control flow, across
  calls by a write summary per function and into a function from the facts
  common to all its call sites. Memory writes are untouched, so memory and
  `msize` are exactly as before; only reads of solc's free memory pointer
  and scratch words disappear (Lean `PassesProof.mload_mstore`,
  `mload_frame`; precise rules M1-M5 in the module comment). Folding then
  turns allocations at 0x80 into literal offsets.
- Conditions (lowering, `Lowerer::cond`): `if lt(a, b)` is printed as
  `if a < b` instead of building the 0/1 word and testing it against 0
  (likewise `gt`, `eq`, `iszero`): these builtins return 1 exactly when
  the comparison holds. A plain word condition `c` (and `iszero(c)`) is
  `!rt::word::is_zero(c)` (`rt::word::is_zero(c)`): one felt test of
  `c.low + c.high` instead of u256 `!= 0`, which compares both halves.
  Both halves are below 2^128, so their felt sum is below 2^129 < P and
  is 0 exactly when the word is (Lean `Word.is_zero_eq`). Measured with
  `add` below on four survey contracts: 2.4% fewer CASM felts.

Runtime (`rt::word::add`, `sub`): never inlined. Inlined, each `add`
cost about 40 CASM felts per call site (solc emits `add` for every
pointer bump and checked addition), 923k felts summed over the survey's
classes (`scripts/survey/sizes.py`). One shared copy per class instead:
on SkyUSDS, PEPE, WLD and SkyToken 265,959 -> 235,068 felts (-11.6%),
for +1.37% Cairo steps and +0.64% L2 gas on the Token and HyperToken
benches (transfer: 3592 -> 3635 steps). Behaviour is unchanged: inlining
is not observable. `lt` never inlined was also measured (-1.8% felts,
+0.33% L2 gas) and not kept; a bounded-int `add` (-2.9% felts, +1.5%
steps) neither.

Runtime (`rt::bytes::join`, `window`, `chunk_at`): joining two parts of
16-byte chunks into one 16-byte window is done in felt arithmetic,
`a * s + q` with a single range check back to u128, instead of u128
`*` and `+` with overflow checks: `MemoryProof.chunkAt_lt` shows the
window is below 2^128, so the felt result never wraps and the final
`try_into` never fails.

- Slot hashes of known words (`memfwd.rs`, M6 and M7): after the slot
  hashing pass, `hd.slot_hash(p, 64)` with facts for p and p + 32 becomes
  `hd.slot_hash_words(a, b)` (likewise `hd.slot_hash(p, 32)` ->
  `hd.slot_hash_word(a)`): memory[p..p+64] is then the big-endian bytes
  of a and b, whose 16-byte chunks are a.high, a.low, b.high, b.low, so
  `rt::ctx::slot_hash_words` computes slot_hash's spec value without
  reading memory (the `diff` runner checks every slot hash against the
  spec). So that the stored word has a name a fact can hold, `mstore(o, e)`
  with o in {0, 32} and e a call becomes `let t := e  mstore(o, t)` (Yul
  evaluates e before the literal o, so the order of effects is the same).
  Function write summaries leave out blocks that surely halt (a halt at
  their top level and no `break`/`continue`/`leave` inside), whose writes
  no continuation can see.
- Dead scratch stores (`scratch.rs`): a backward liveness analysis of the
  64 scratch bytes (gen/kill per byte; reads of every memory-reading
  builtin, non-literal ranges and unknown builtins read all; halts end the
  frame; function summaries gen | (live & thru), exact for gen/kill,
  least fixed points over the call graph; loops to a fixed point) removes
  `mstore(p, v)` at a literal p <= 32 whose bytes are all dead (keeping
  `pop(v)` when v is a call). A dead store changes no later memory read;
  its only other effect, expansion, is void because the pass requires the
  object to start with `mstore(64, ..)`, after which msize >= 96.
  Measured on Token transfer: slot hashing of known words and dead
  scratch stores together, 4,035 -> 3,592 steps.

Runtime, same values computed more cheaply: Poseidon of 2, 3 and 5 felts
unrolled into Hades permutations (`rt::env::poseidon2/3/5`, the sponge of
`poseidon_hash_span` without the array and per-pair gas withdrawal; checked
equal in a runtime bench), used for storage addresses and slot hashes of
aligned 32/64-byte inputs; `memory::read` of one aligned word reads its two
chunks directly (MemoryProof `read_fast`); `caller()` reads the execution
info once (it held two syscalls) and the frame remembers its caller's alias
until its next call or create, the only points where other code can run
and change the registry's answer, so repeated `msg.sender` costs one
registry call and returns what a fresh lookup would (the runtime's own
calls in between, to the registry, the value token's `balance_of` and the
precompile classes, never call back into a contract).

Code size, same functions called differently: Cairo inlines small runtime
functions at every call site and specializes non-inlined ones on constant
arguments (one copy per constant). `slot_hash*`, `caller`,
`word::shl/shr/slt`, `memory::read/copy_from_bytes` and
`codecopy/returndatacopy` are `#[inline(never)]` (one copy each; `shr`
has a branch for solc's selector shift by 224), and
the lowering calls `mload_at`/`mstore_at` (never inlined, the same function)
when the offset is not a literal, keeping the inlined `mload`/`mstore`
where a constant offset folds to two dictionary accesses. The choice
depends only on the syntax of the argument, so the lowering stays 1:1.
The keccak digest cache moved into the memory dictionary (keys above every
memory chunk key; KeccakProof's cache model keyed by the key mod 2^200).
`bytes::load_word` stays specialized: its per-offset copies are faster
for calldata decoding (measured: a never-inlined copy cost Token transfer
84 steps). Unsplit HyperNFT with the typed ABI (003abfb): 89,557 CASM
felts (measured on 003abfb) -> see M10 status.

Range analysis proper (felt252 variables for provably small values) was
not built: on Token transfer the u256 word operations are a small part of
the steps (dictionary memory, calldata decoding, keccak and storage
dominate, see M10). It remains the next lever for code size.

### Storage slot hashing (M10b, HD0123)

solc puts mapping values and dynamic array data at `keccak256(key . slot)`
and `keccak256(slot)`, plus an offset for struct members and elements.
Those hashes only name storage locations, so a separate Yul -> Yul pass
(hd-lower `slots.rs`, run after `check` and before the lowering, which
stays 1:1) renames each such `keccak256(p, n)` to `hd.slot_hash(p, n)`:
`rt::ctx::slot_hash`, 2^255 + Poseidon(n, 16-byte chunks of memory[p..p+n]).
sload/sstore then map the slot to a Starknet address as before
(Poseidon again). Hashing straight to the Starknet address would save that
second Poseidon (one builtin, about 500 L2 gas plus a few steps, against
~175k for the Keccak syscall it replaces), but would break `slot + offset`
arithmetic and the two-felt word encoding, so the slot stays a u256.

Eligibility is whole-contract (creation and runtime objects) and
conservative. An abstract interpretation (flow-sensitive in functions,
context-sensitive across calls, fixpoint over loops and recursion) tracks
for every value whether it may be a constant, a constant plus an offset, a
free-memory pointer, a hash from given keccak256 call sites plus an
offset, or anything else, and tracks the scratch space (bytes 0..64) byte
by byte, with "torn" hash words after partial overwrites. The pass applies
only if:

- every slot of sload/sstore/tload/tstore is a constant, a constant plus an
  offset, or a hash plus an offset; a slot from calldata, memory, storage
  or a call (extsload, `StorageSlot.getUint256Slot(userSlot)`) keeps
  keccak256 for the whole contract, with note HD0125 at the Solidity line;
- slot material (hashes that reach a slot, and every hash stored into the
  preimage of one: nested mappings, arrays in mappings) is used for
  nothing else: no comparison, other arithmetic, condition, stored value,
  call argument, return or revert data, event, heap memory, partial or
  untracked memory read; else note HD0124 at the line. All slot material
  is renamed, at every call site, so one EVM slot is never split in two;
- every object uses solc's memory-safe layout (`memoryguard`), so pointers
  from the free memory pointer never address the scratch space.

`[storage] slots = "keccak"` in hyperdrive.toml turns the pass off.

Why storage is unchanged: no slot hash is observable, so both programs
take the same steps; the original accesses slot c + o or E(m) + o, the
rewritten one c + o or P(m') + o at the same point (m' is m with embedded
hashes renamed the same way, inductively). If on each side the regions
[H(m), H(m) + 2^64) of distinct reachable preimages are disjoint from each
other and from the constant slots (A-SLOT-HASH: keccak's side is what
Solidity's layout already assumes; Poseidon's is collision resistance,
and constants below 2^255 are clear of [2^255, 2^255 + 2^252) by
construction) and offsets stay below 2^64 (solc caps array lengths at 2^64
and bounds-checks indices), renaming is injective and every read returns
the original's word: `SlotsProof.slot_hashing_preserves_storage`
(proofs/Hyperdrive/Slots.lean).

Slot modes and delegatecall (A-SLOT-MODE): code of different modes must
never share storage. A contract whose code hashes slots records its mode
(1 keccak, 2 poseidon) in its storage (namespace `hd.slotmode`) in the
constructor, and every delegatecall frame of such code (`__evm_delegatecall`)
records the mode in the storage owner if unset, and reverts with
`Error("hyperdrive: storage slot mode mismatch")` if it differs. Code with
only constant slots (a plain ERC-1967 proxy) is neutral: no marker. Not
covered: `replace_class` upgrades must keep the slot mode (listed in
ASSUMPTIONS.md).

Testing keeps full strength: `diff`/`test` builds (never `build` or
`bench`) emit each slot hash's preimage as an `hd.slot_trace` event; the
runner checks it against slot_hash's spec, recovers the EVM's keccak256
slot of each Poseidon slot (crates/hyperdrive/src/slotmap.rs), and compares
every slot revm touched at its renamed place.

### Fitting Starknet's class size limit

Starknet refuses to declare a class over any of these limits
(starkware-libs/sequencer main 690cc6a, 2026-12-07; the Sepolia and mainnet
overlays override none of them; hd-cairo `declare_limits.rs` measures each
the way the sequencer does):

| Limit (sequencer config) | Where | What is counted | Max |
|---|---|---|---|
| `max_sierra_program_size` | apollo_http_server | decompressed `sierra_program` JSON bytes | 4,194,304 |
| `max_contract_bytecode_size` | apollo_gateway stateless validator | Sierra felts (`sierra_program.len()`) | 81,920 |
| `max_contract_class_object_size` | apollo_gateway stateless validator | `serde_json::to_string(SierraContractClass)` bytes | 4,089,446 |
| `max_bytecode_size` | apollo_compile_to_casm (`--max-bytecode-size`) | CASM bytecode felts | 81,920 |
| `max_compiled_contract_class_object_size` | apollo_class_manager | compact JSON bytes of the compiled class with pythonic hints | 4,089,446 |

`build` splits until every class is under each felt limit and under 97% of
each byte limit (`declare_limits::MARGIN`; `[split] max_class_bytes` caps
the Sierra class JSON lower). The splitter sizes classes in CASM felts; a
class whose fullest limit is another one counts as that fill times 81,920,
so classes whose CASM size binds split exactly as before. Measured at about
9 CASM felts per byte of EVM runtime code, a contract over roughly 6 KB of
EVM code does not fit in one class. Three measures, each separate from the
lowering:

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
  (same storage, caller and address: LC-CONTEXT; routing proved in Lean,
  `SplitProof.split_correct`, `ctor_correct`). The constructor
  moves to its own class too. Part classes are declared with the ABI `[]`,
  so their class hashes are known at build time and embedded in the main
  class (hd-cairo `class_hash.rs`, checked against starknet-rs vectors).
  Common token functions and `[split] main = ["sig(...)"]` stay in the main
  class. The plan is `out/<Contract>/split.json`; `run`, `test` and `bench`
  reuse it. Cost: one LibraryCall per call to a part (measure with `bench`).
  Packing counts shared code once per class (`split::shared`,
  `assign_shared`): a class's estimated size is the code outside the
  dispatcher, its cases' own code and the union of the user functions they
  reach, and each case goes to the part where it adds least. Summing each
  case's whole closure instead counted the helpers cases share once per
  case: Governor (ozwide Gov.sol) went from 9 classes to 5.
  The dispatcher is recognised by value, not spelling (`split::Defs`):
  the switch expression must equal `shr(224, calldataload(0))` through
  variables declared once outside functions and never assigned (solc
  0.8.17 and older write `let _2 := 0 ... calldataload(_2)`), constants
  folded with the EVM's definitions (fold::eval), one-line functions
  (`shift_right_224_unsigned`, unoptimized IR), `div(.., 2^224)` and a
  mask keeping the low 32 bits. Each is an equality of values in every
  state (calldata does not change within a frame), so the routing
  argument above is unchanged. The main class and the parts get separate
  capacity estimates, each tightened only when its own class is over the
  limit, and the rounds stop when the plan stops changing; `build` then
  fails naming each class over the limit (for a part with one function,
  its signature). `build` never succeeds with a class over the limit:
  without a dispatcher to split by it fails too (`HD_NO_SPLIT`, a
  measuring switch, is the one exception).
- Compaction (`build.rs` `compact`): after a plan fits, `build` tries
  merging two classes (the constructor into the main class or into a
  part, two parts, a part into the main class), estimated from the
  compiled classes' per-function CASM sizes (`fn_sizes`: a function both
  classes compile counts once, at its larger size; the dispatchers add),
  best estimated saving first. Each candidate is compiled; it is kept only
  if every class still fits and the total is lower, and three rejected
  candidates end the search. The constructor may then live in a part
  (`split.json` `ctor_part`: that part also has the `__hd_ctor` entry
  point). Routing is unchanged in kind: a call still reaches exactly the
  class whose runtime object has its dispatcher case, by library call
  (Lean `SplitProof.merge_wf`: every merge keeps the plan well formed;
  `build` rejects a plan with a selector in two parts), so the argument
  above holds for every merged plan. Each
  class repeats the runtime library, so fewer classes is fewer declared
  felts; a call to a selector moved into the main class saves its
  LibraryCall, one moved out of it pays one.
- Outlining inside a function (`outline.rs`, `rt::outline`): when one
  external function with what it reaches is over the limit alone (its
  part has that one selector and still does not fit), `build` moves Yul
  functions it calls into outline classes `<C>_O<k>`. Chosen greedily from
  the case's call graph (Yul weight, scaled by the felts the part
  measured): while a class (the part, then each outline class) is over its
  estimate, outline the best fit among the functions it reaches: the
  smallest saving that brings it within the estimate (preferring one whose
  own class fits), else the largest saving. That outlines few functions,
  as far from the hot helpers as the code allows. An outline class that is
  still too large outlines further (its calls to other outline classes are
  stubs too). The functions are then packed into as few classes as fit,
  keeping the classes' calls acyclic: each embeds the hashes of those it
  calls, so they compile in that order. The rounds tighten the target when
  a class still comes out over. In the part classes and outline classes
  (not the main class, which fits and keeps its calls local) an outlined
  function's body becomes a stub with the same signature; its outline
  class has the runtime object's functions and runs it on entry. Only Yul
  functions can move: code solc inlined into one large function stays
  with it. The convention:
  - in: the function id, its arguments, and the frame: memory below msize
    (dense, as `[len, chunks]`), calldata, returndata, constructor
    arguments (`code`), the static flag, call value, the last datacopy'd
    child, the delegatecall code owner and the caller cache;
  - out: a status (0 returned, with the results; 1 `return`, with its
    bytes; 2 `stop`), returndata, the child, the caller cache and memory
    below the new msize, written back into the caller's dictionary;
  - a failing halt (`revert`, `invalid`, a runtime panic) panics in the
    outline class; the library call's error re-panics in the caller with
    the same data, as the halt would have done there (LC-PANIC);
  - the keccak256 digest cache does not travel: it is keyed by content and
    holds only digests keccak256 would compute, so a cold cache changes
    cost, not results.
  Why behaviour is unchanged: a Yul function's effect depends only on its
  arguments, the frame and the world (storage, balances, other contracts:
  the library call has the same storage, caller and address). The stub
  gives the outline class the arguments and a frame equal in every part
  the function can read, and takes back every part it can change, so the
  caller continues in the same state as after a local call. Results,
  `return` and `stop` come back as values, so `halts.rs`'s `Result`
  discipline is unchanged in the caller. The Yul -> Yul passes stay
  sound: in the caller they still see the function's body (it is
  stubbed only when lowered), and the outline class's object calls the
  function once on unknown arguments and then reads all memory, so
  memory forwarding assumes nothing on entry and no store it leaves is
  dead (scratch elimination does not run: the object lacks solc's
  `mstore(64, ..)`). Proved in Lean (proofs/Hyperdrive/Outline.lean,
  `OutlineProof.outline_correct`): over a concrete frame (rt::memory's
  chunks and msize, the keccak cache, rt::ctx::Frame) and the
  transcribed wire format, the unsplit and the outlined program have the
  same outcomes at every call depth, in both directions; every frame
  component round-trips (`frameIn_out`, `memB_copy`, `restore_eq`) and
  sound keccak caches are interchangeable (`builtin_sim`, from
  `KeccakProof.cache_eq`). Proved for the 20 transcribed frame builtins
  (OutlineRt.lean `table_good`, `outline_correct_rt`): mload, mstore,
  mstore8, msize, mcopy, memoryguard, callvalue, calldataload,
  calldatasize, calldatacopy, returndatasize, returndatacopy, codesize,
  codecopy, extcodecopy, keccak256, return, revert, stop and invalid keep
  rt's frame invariants (u128 chunks, memory zero from msize on, msize a
  multiple of 32 below 2^32 that only grows, calldata, code, static flag,
  value and code owner fixed, canonical halt data, 256-bit results) and
  only keccak256 touches the cache, with the runtime's panics modelled
  (`off32` at 2^31, `expand`'s u32 overflow, returndatacopy past the
  end). Proved for the other 71 builtins the lowering accepts
  (OutlineEnv.lean `full_good`, `outline_correct_env`): the word builtins
  and `pop`, the constants, the environment queries, storage,
  immutables, `linkersymbol`, logs, `selfdestruct`, call, staticcall,
  delegatecall, create, create2, `datacopy` (codecopy or
  `create::prepare`), `datasize` and the slot hashes, each transcribed
  from runtime/rt as a frame monad: ctx-touching lines exactly, every
  run of lines without `ctx` (syscalls, rt::alias, rt::value, storage
  slots, Poseidon) as a step of an arbitrary world function, so nothing
  is assumed about Starknet; byte strings that reach the frame are
  transcribed down to `from_felts(_prefix)` (proved canonical:
  `fromFeltsPrefix_canon`). Only keccak256 and create2 (its init code
  hash) use the cache. A-OUTLINE-RT (recorded in the build's
  ASSUMPTIONS.md when a contract outlines) is now: the builtins are
  their transcriptions (differentially checked: `hddiff runtime`
  suites `pure` and `frame` beside word, memory and keccak) and the
  lowering accepts no other builtin (hd-lower `builtins_match_lean`
  checks every Yul builtin name against `hddiff builtins`); and the
  library call model (LibCall.lean: LC-CONTEXT, LC-RESULT, LC-PANIC). It
  is also tested against revm: `tests/rt/Outline.sol` with a
  hand-written plan (memory both ways, storage, events, value, calldata,
  returndata, `return`, `stop`, custom error, `require`, `invalid`
  inside; scenarios.rs `outlined_functions_match_evm`) and Universal
  Router v1.2's `execute` (TRANSFER of ETH, through the outlined
  `execute_inner` and helpers).
  Cost: one LibraryCall per call of an outlined function plus copying
  memory and the frame both ways. Measured on Universal Router v1.2
  `execute` with one ETH TRANSFER: 4,755k L2 gas split and outlined
  against 2,779k for the same code as one class (112,157 felts, which
  Starknet would refuse), 23,521 against 7,567 Cairo steps. The split
  alone costs one LibraryCall; the rest is outlined helpers called per
  command, because solc inlined the command dispatch into `execute_inner`.
  Of the six survey contracts over the limit, only Universal Router v1.2,
  Balancer V3 Vault (`_removeLiquidity`) and Seaport 1.6
  (`validateOrdersAndPrepareToFulfill`, `validateOrder`) outline; the
  word change (`add`/`sub` never inlined, one-felt conditions) brought
  the other three under the limit.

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
- Accounts controlled by an Ethereum key may `claim` their real Ethereum
  address: the registry checks an EIP-191 `personal_sign` signature over the
  account's Starknet address (`verify_eth_signature`). Whether a contract
  honours claims is its address mode (below).
- Assumption A-ALIAS: an unregistered account's low 160 bits are not a
  registered alias. Registered aliases are unique and resolve back to their
  address: proved (Registry.lean), from the registry's guards.

Address mode (`[addresses]` in hyperdrive.toml, decided 2026-12-06). The
registry is shared and mode-independent; each contract applies its mode
when it maps addresses (generated `addr_mode` module, constants, so a
class carries only its mode's code; the shared codec HdAbi gets the mode
in the type descriptors, address tag `[8 + mode]`):

- Default (`ethereum_accounts = false`): every account is the low 160
  bits of its Starknet address, and claims are ignored everywhere: for
  `msg.sender`, `tx.origin`, typed address arguments, call targets, value
  recipients and the deployer of an account-deployed contract. The rule
  must hold for every account address, not only `msg.sender`: otherwise a
  claimed account would receive tokens through `transfer(to)` at its
  Ethereum address (registry) and spend as its low 160 bits (fast path),
  and could not reach them. Registry entry points: `contract_alias_of`
  (the alias of a registered contract or link, 0 for unregistered and
  claimed accounts), `resolve_with(alias, 1)` (a claimed alias counts as
  unregistered), `register_with(deployer, 1)` (a claimed deployer counts
  as its low 160 bits for the CREATE alias).
  Fast path: when the caller is the transaction's account
  (`tx_info.account_contract_address`, from the execution info the frame
  already fetches), `msg.sender` is its low 160 bits with no registry call;
  `tx.origin` likewise. Justification (A-TX-ACCOUNT): a Solidity contract
  compiled by hyperdrive has no `__validate__`/`__execute__` entry points,
  so it can never be a Starknet account, and so the transaction's account
  is never a registered contract; the remaining case is a native link
  (`[links] X = { native = ... }`) naming an account contract, which is
  excluded. Other callers (inner calls, always contracts; outside
  execution, SNIP-9) and typed address arguments ask `contract_alias_of`.
  Proved (Registry.lean `resolve_accounts_mode`): a registered contract
  resolves back from its alias, and an account, claimed or not, from its
  low 160 bits.
- `ethereum_accounts = true`: claimed accounts are seen at their Ethereum
  address everywhere (registry `alias_of`, `resolve`, `register`), so
  `ecrecover` results, permits and allowlists made on Ethereum match
  `msg.sender`; every `msg.sender` lookup is a registry call.

- `contract_aliases = "starknet"` (opt-in, combines with either account
  setting): a contract's alias is the low 160 bits of its Starknet address
  instead of its CREATE address. With claims off, mapping a Starknet
  address to 160 bits is then a pure function for every address, so
  `msg.sender`, `tx.origin` and typed address arguments need no registry
  call at all; the registry still maps aliases back (calls,
  `extcodesize`, value). Registration: `register_with(deployer, mode)`
  with the STARKNET_ALIASES bit registers the caller under
  low160(caller) (a pinned link alias still wins), rejecting a taken
  alias, so `Registry.lean`'s uniqueness and resolve-back theorems cover
  it (`register_with_ok`). The registry also records `by_low`: the low 160
  bits of every registered contract (and native link target) to its
  address, so a contract in this mode reaches contracts registered under
  CREATE aliases (`resolve_with`; proved: `resolve_starknet_mode`).
  `create` returns the low 160 bits of the child's Starknet address;
  CREATE2 deploys with Starknet salt `poseidon(salt.low, salt.high, h.low,
  h.high)` (h = keccak256 of the init code), so the child's address is a
  function of (creator, salt, init code) and a repeated CREATE2 fails as on
  the EVM, but the address is not the EVM's. HD0169 (divergent) marks code
  that builds an EVM address preimage (a 0xff, 0xd6..0xd9 or 0x94 prefix
  byte: `bytes1(0xff)`, `mstore8(p, 0xff)`); not detectable: addresses
  predicted off-chain or passed in, and preimages built without those
  literals. Known differences: a CREATE2 whose constructor reverted leaves
  the Starknet deployment in place, so retrying the same salt and init
  code fails (the EVM would succeed); a `translate` link contract keeps its
  pinned alias for `address(this)` and calls, but other contracts in this
  mode see it as the low 160 bits of its Starknet address when it calls
  them. Assumption A-LOW160: distinct Starknet addresses a contract sees
  have distinct low 160 bits (registered contracts are checked by the
  registry; among n random addresses a collision has probability about
  n^2 / 2^161, likely only near 2^80 addresses), listed in ASSUMPTIONS.md
  when the mode is on. Differential testing: revm creates every contract at
  the address the Starknet side gives it (an inspector replays rt::create's
  Starknet address computation: deployer, salt, class hash, `[-2,
  registry]`), so return data, events, storage and balances compare as
  before (tests/rt/starknet/: Factory, Clones, Who).

Contracts on one network built with different modes disagree on a claimed
account's address (low 160 bits vs Ethereum address). HD0104 (info) notes
the default at each `ecrecover` of a contract that also reads
`msg.sender` or `tx.origin`. The local runner claims erin's address in
every mode; by default erin's Ethereum address is plain data and she sends
from her low 160 bits on both chains (tests/rt/Who.scenario; the
`ethereum_accounts` copy is tests/rt/eth/).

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
Precompiles ecrecover (0x01: R from Starknet's secp256k1 syscall, then
u1 G + u2 R on the AddMod/MulMod builtins, falling back to the syscalls on
an exceptional step; s above n/2 accepted, as on the EVM), sha256 (0x02,
its sha256 syscall), ripemd160 (0x03, in Cairo), identity (0x04) and
modexp (0x05, 4-bit windows on the builtins for any modulus up to 32
bytes; longer moduli fail at run time), and bn254 ecAdd (0x06) and ecMul
(0x07) (ecMul: 4-bit windows of affine circuit steps; invalid points make
the call fail, as on the EVM), the bn254 pairing check (0x08: optimal ate
pairing with every heavy step one circuit on Cairo's AddMod/MulMod
builtins; G2 subgroup checks included; generated by scripts/pairing from a
Python reference checked against py_ecc), blake2f (0x09, in Cairo), the
KZG point evaluation (0x0a, EIP-4844:
compressed points, versioned hash, the ceremony's [tau]G2), all of
bls12-381 (EIP-2537: G1/G2 add and MSM, pairing check, map to G1/G2 by
simplified SWU, isogeny and cofactor clearing; rt/bls.cairo, generated by
scripts/bls on the shared circuit engine scripts/circuits.py) and
P256VERIFY (0x100, EIP-7951: u1 G + u2 Q on the builtins, the secp256r1
syscalls on an exceptional step; scripts/ecdsa) give the EVM's
results and are exact (also through delegatecall). That is every
precompile of the Osaka EVM; HD0168 remains for precompiles of later forks.
`[precompiles] proved_g2 = true` in hyperdrive.toml selects the proved
mode: the subgroup checks of G1MSM, G2MSM, PAIRING_CHECK, KZG and the
bn254 pairing compute [r] q = O, and MAP_FP2_TO_G2 clears the cofactor by
[h_eff], both with the double-and-add over g1_add/g2_add (proved with no
hypothesis, section 5, M8m). The default keeps the endomorphism checks
(Scott; El Housni-Guillevic-Piellard) and the h(psi) clearing, 1.2x to
6.9x cheaper in L2 gas on the scenario calls that reach them (M8m), and
also proved with no hypothesis: the checks are true exactly when
[r] q = O and the clearing is [h_eff] (M8n). The proved mode is no
longer needed for the proofs. The precompile classes are shared, so
the mode travels with each call: rt::precompile::call adds PROVED (2^128)
to the address word.
Contracts carry no precompile code: rt::precompile::call runs it by
library call in shared classes (runtime/precompiles.cairo), each declared
once per network and registered by the registry admin with
`declare(name, class_hash)`; `hyperdrive build` writes them next to the
contract. All precompiles in one class are over Starknet's 81,920-felt
declare limit, so they are split by address: HdPrecompiles as
`'hd.precompiles'` (0x01..0x09, 0x100; 75,198 felts) and HdPrecompilesBls
as `'hd.precompiles.bls'` (0x0a..0x11; 71,526 felts). Circuit constants
count (about 3 felts per gate), and so does glue code: Fp12, G2 and
compressed values travel boxed (one pointer per argument, not 48 felts),
routed by rt::precompile::class_of. `hyperdrive bench` lists these
infrastructure classes' sizes against the limit. `selfdestruct` (HD0164) has Cancun
semantics (EIP-6780): the balance moves to the beneficiary and the frame
stops; a contract created in the same transaction (its creation tx hash is
recorded) would be deleted on the EVM, which Starknet cannot do, so that
case fails the transaction. `callcode` (HD0167, deprecated since
EIP-7 and unreachable from Solidity outside assembly) is not supported. `block.chainid` is the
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

Linked external libraries (implemented, HD0171; hd-lower `link.rs`,
`pipeline::link_libraries`): a library with external functions, which
solc calls by DELEGATECALL at an address the linker writes into the code
(`linkersymbol("file:Lib")` in Yul), is built as its own class, and as
several classes when over the class size limit (the same splitting as a
contract). Its address is the low 160 bits of its main class hash, and a
Yul -> Yul pass replaces `linkersymbol` by that literal, as solc's linker
writes the address into EVM code (the expression is constant for the
whole execution, so behaviour is unchanged given that value). The
generated `crate::libs` table maps each library address to its class
hash: `rt::call::delegatecall` runs that class by library call (no
instance, nothing to deploy or register: `hyperdrive deploy` only
declares the library classes, dependencies first), with the frame's code
owner set to 2^251 + the library address, which is what the library's only
immutable, `library_deploy_address` (solc's guard against direct calls),
reads; `extcodesize` counts the address as code. Each library's own
libraries are in its own table, so library class hashes are fixed before
their callers embed them. Code that shares storage must agree on the slot
mode (A-SLOT-MODE): a library given storage pointers keeps keccak slots
(HD0125), so the contract and all its libraries then keep keccak slots.
Every build checks the table before generating it (link.rs
`check_table`): aliases nonzero, not precompile addresses and pairwise
distinct, class hashes nonzero; a collision fails the build. Proved
(Link.lean): the link pass keeps every execution given that
`linkersymbol` evaluates to the linked address (`link_correct`), the
table maps each alias to its class and every other address to 0
(`classOf_lookup`, `classOf_ne_zero`), and delegatecall to an alias has
the EVM DELEGATECALL outcome of the library's code in the caller's
context (`lib_delegatecall`). Assumption A-LIBRARY, narrowed: no
registered contract alias equals a library alias (a 160-bit collision),
and the class declared under each embedded hash is the library class
hyperdrive compiled. `diff` places each library's EVM code at the same
address on revm (tests/rt/libraries). Libraries outside the compiled
sources keep the earlier mechanism: the registry's alias for the name.
Verification covers library classes: `verify` lists them (role
`library`), their hashes enter the attested classes hash, and
`--starknet` checks they are declared.

Code and randomness of other accounts (HD0141, HD0142, HD0155; divergent,
acknowledgeable): an address that is not a hyperdrive contract has no
code, as extcodesize already says (HD0140): `extcodecopy` writes zero
bytes (the EVM's result for an account without code, so `a.code` is
empty) and `extcodehash` gives keccak256("") (the EVM gives 0 instead for
an address that never had a nonce, balance or code). A hyperdrive contract
has no EVM bytecode: its code reads as one zero byte and its hash is its
class hash. Serving solc's deployed bytecode instead was measured with the
`new Child` embedding, the same constant-bytes mechanism: 4,742 more
bytes of embedded EVM code cost 994 more CASM felts (0.21 per byte), so a
contract at the EVM's 24,576-byte code limit would carry about 5,150
felts (extrapolated), 6% of the class limit, in every class, and its
immutables would still differ; not done. `prevrandao`/`difficulty` is
the Starknet block hash of block number - 10 (the newest block
get_block_hash_syscall serves; 0 before block 10): public, fixed before
the block, different in every block and open to the sequencer's
influence, as PREVRANDAO is to the proposer's; never randomness. The
runner's revm uses the same value (tests/rt/codes).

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

Known raw init code (implemented 2026-12-09, a shim outside the lowering):
`create`/`create2` of init code that no `new Child` prepared reverts with
'hd: create of unknown object', except for init code in a fixed table
(rt::create::known_init, exact length and bytes), which deploys a shared
class standing in for the runtime code that init code returns. The table
has one entry: Seaport 1.6's TLOAD probe (ReentrancyGuard
`_prepareTloadTest`, `mstore(0, 0x6002601e613d5c3d52f3)` then
`create(0, 22, 10)`). Those 10 bytes are PUSH1 2, PUSH1 30, PUSH2 0x3d5c,
RETURNDATASIZE, MSTORE, RETURN: the runtime code is 0x3d5c, RETURNDATASIZE
TLOAD (then STOP), so every call to it succeeds with no data on an EVM with
transient storage and fails without one. Its stand-in is HdTloadProbe
(runtime/precompiles.cairo, registry name `'hd.probe.tload'`, declared once
per network with the precompile classes): `__evm_call`, `__evm_staticcall`,
`__evm_call_value` and `__evm_delegatecall` read transient slot 0 and
return no data. It is created in two phases like any child (constructor
`[registry]`, then `__hd_init(mode)` with the creator's address mode), so
it gets the EVM's CREATE or CREATE2 address, takes value sent along and
emits `Registered`. hyperdrive has transient storage (HD0121), so Seaport's
`_tstoreInitialSupport` is true, as on Ethereum since Cancun, and its
reentrancy guard uses TSTORE/TLOAD. hd-check reports the probe as HD0174
(mapped) and any other `create`/`create2` in an object without child
objects as HD0173 (blocked); in an object with child objects a raw create
is not told apart statically and is still reported as HD0163/HD0166.
Proved (TloadProbe.lean, a model of the six instructions involved):
`probe_init` (the init code returns 0x3d5c), `probe_runtime` (with TLOAD
the runtime code stops with no output and changes nothing),
`probe_runtime_no_tload`, and `known_init_exact` (known_init's word
comparison accepts exactly those 10 bytes). That HdTloadProbe's Cairo
entry points do what `probe_runtime` says is checked by test
(tests/rt/tload, against revm), not proved.

Minimal proxies (implemented 2026-12-11, a shim outside the lowering):
the table also holds the minimal proxy init codes (rt::create::clone_of),
checked against the sources each library ships (OpenZeppelin Contracts 3.4
to 5.4 proxy/Clones.sol, Solady v0.0.150 to v0.1.27 utils/LibClone.sol,
0xSplits v2 libraries/Clone.sol 23e9ef6, wighawag ClonesWithImmutableArgs
96f7855, Euler's MetaProxyDeployer 93a1de4, ERC-6551 registry da16a63;
the last four vendored in tests/rt/clones/vendor). clone_of reads an init
form, then the runtime form of the code that init code returns:

| init form | returns |
|---|---|
| `3d60 L 80600a3d3981f3` | c[10 .. 10+L] (OZ, ERC-6551 L = 0xad) |
| `60 L 3d8160093d39f3` | c[9 .. 9+L] (Solady, 0xSplits v2) |
| `60 L 5f8160095f39f3` | c[9 .. 9+L] (Solady PUSH0) |
| `61 LLLL 3d81600a3d39f3` | c[10 .. 10+L] (OZ 5.2+ / Solady args, CWIA) |
| `600b380380600b3d393df3` | c[11 ..] (EIP-3448) |

A slice past the end is zero padded, as CODECOPY does, and bytes after
the slice are allowed (0xSplits passes 15 zero bytes after its 98-byte
init code). Runtime forms: the EIP's 45 bytes R(impl), Solady's 44
S(impl), PUSH0 Z(impl), each followed by anything (immutable args);
0xSplits' `36602c57343d527f topic 593da1005b3d3d3d3d363d3d37363d73 impl
5af43d3d93803e605757fd5bf3` (empty calldata: LOG1 of the call value under
topic, else forward); CWIA `3d3d3d3d363d3d3761 E 6037363936 61 E 013d73
impl 5af43d3d93803e603557fd5bf3 args` (forwards calldata ++ the E bytes
after it); EIP-3448 `363d3d373d3d3d3d60368038038091363936013d73 impl
5af43d3d93803e603457fd5bf3 metadata` (forwards calldata ++ metadata). A
separate exact form is Solady's ERC-1967 proxy: init
`603d3d8160223d3973 impl 60095155f3` then a 61-byte runtime; it stores
impl in the ERC-1967 slot and the runtime delegatecalls sload(slot), so
the implementation can upgrade it. Size limits: init code at most 49152
bytes, runtime at most 24576.

A match deploys HdClone (runtime/precompiles.cairo, registry name
`'hd.clone'`, a PRECOMPILE_CLASSES entry declared once per network), in
the same two phases as any child: constructor `[registry]`, then
`__hd_init(mode, kind, impl, runtime code, recv, topic, suffix)` (kind 1,
ERC-1967, also writes the slot). So the clone gets the EVM's CREATE or
CREATE2 address (`predictDeterministicAddress` agrees), takes value sent
along and emits `Registered`. Its `__evm_call`, `__evm_staticcall`,
`__evm_call_value` (which takes the value) and `__evm_delegatecall` run
HdClone `run`: with recv and empty calldata, emit the receive event (a
revert in a static frame); else rt::call::forward to impl (kind 1: the
slot's value in the executing storage) with calldata ++ suffix: resolve
impl in the creator's address mode, arm the delegatecall slots in the
executing storage with impl as the code owner, library-call impl's class
`__evm_delegatecall`, and return its return data or re-raise its revert
data. So the implementation's code runs on the clone's storage, sees the
clone's caller and value as msg.sender and msg.value, address(this) is the
clone's alias, and its immutables are the implementation's (as on the
EVM, where they live in its code). A delegatecall into a clone reads the
record from the clone (`__hd_clone`) and forwards in the delegating
storage. A precompile as impl runs the precompile; an address without code
succeeds with no data. EXTCODESIZE, EXTCODEHASH and EXTCODECOPY of a clone
(HD0140/HD0141/HD0142) read its EVM runtime code (`__hd_code`,
`__hd_code_hash`), so OZ `fetchCloneArgs`, Solady `argsOnClone` and the
ERC-6551 account footer read as on the EVM; telling a clone apart costs a
`get_class_hash_at` and a registry `class_of` on every extcode* of a
contract. A clone has no typed entry points (one shared class serves every
implementation): it is called through `__evm_call`. Not covered: Solady's
ERC1967I and beacon proxies and Solady v0.0.150's `clone(impl, data)`
(receive event plus args, another layout): still 'hd: create of unknown
object'. hd-check reports a raw create in an object holding a literal with
one of the runtime tails as HD0175 (mapped); `codesize()` as the offset of
a zero-length call region (Solady's ERC-1967 creation with value; the size
is the literal 0 or, in optimized Yul, a variable only ever declared
`let x := 0` in that function) reads no code and is not HD0180. Proved (Clones.lean, a model of the instructions
involved): every init form returns its runtime (`init_returns_*`,
`init_1967`), every runtime forwards or emits its receive event
(`runtime_forwards_*`, `runtime_receive_splits`), and clone_of's
transcription is sound (accepted code behaves as HdClone runs its record)
and complete for every library above (`clone_of_sound`,
`clone_of_complete`). That HdClone does what the runtimes do is checked by
test (tests/rt/clones, the libraries' own code, against revm), not proved.

Stored creation code (implemented 2026-12-11, a shim outside the
lowering): Balancer v2's and Pendle v2's BaseSplitCodeFactory keep a
creation code over the code size limit in two code-data contracts and
create from it later. A code-data contract is created from CodeDeployer's
32-byte init code `602038038060206000396000f3` + 19 x `fe` followed by
data; the init code returns the data, which becomes the contract's code.
rt::create::clone_of matches exactly that word at offset 0 and deploys
HdClone with kind 2 holding the bytes (at most 24576 of them; bytes that are
a minimal proxy runtime make a kind 0 clone instead). EXTCODESIZE,
EXTCODEHASH and EXTCODECOPY read the bytes as for any clone; a call
returns no data when the bytes are empty or start with STOP (as on the
EVM) and fails otherwise (the EVM would run them as code). The factory
reads both halves back with EXTCODECOPY, appends the ABI-encoded
constructor arguments and calls create/create2. rt::create::stored_of
looks the init code up in a per-build table (generated
`crate::libs::stored_codes()`: name selector, length, last 32 bytes,
keccak256) of the EVM creation codes of the contracts named in
hyperdrive.toml `[create] stored` and of the children each contract
embeds: the first entry whose length n fits, whose last word equals the
word at offset n - 32, and whose keccak256 equals the hash of the first n
bytes deploys that entry's class (registry `class_of(selector(name))`),
with bytes n.. as constructor arguments, at the EVM's CREATE or CREATE2
address (the hash is of the whole init code, as on the EVM). The order is
child object, known_init, clone_of, stored_of; a pending child object is not taken when the init code is shorter than its creation code or starts with the CodeDeployer word (BaseSplitCodeFactory copies a child's code with datacopy, then writes the CodeDeployer prefix over it). hd-check: HD0176 (mapped)
for a raw create in an object holding the CodeDeployer word, HD0177
(mapped) for a raw create in an object that calls EXTCODECOPY when
`[create] stored` is set (HD0173 without it). `hyperdrive deploy` builds
and declares the stored contracts with the factory. Proved
(StoredCode.lean): the init code returns its data (`init_returns_deployer`),
clone_of's transcription with the code-data branch is sound and complete
for code data and agrees with clone_of on every other init code
(`clone_of_d_sound`, `clone_of_d_complete`), and stored_of is sound (a
match is the stored code followed by the rest, under A-KECCAK: no keccak256
collisions on compared prefixes) and complete (a stored code followed by
anything is found) (`stored_of_sound`, `stored_of_complete`). That HdClone
and the deployed class do what the EVM does is checked by test
(tests/rt/splitcode against revm), not proved.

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
uint256, bool, address (aliases map to Starknet addresses both ways), and
bytes32 as a result type for a returned felt252 (a Chainlink round id; not
an argument type, since a bytes32 can exceed the field). The
registry admin calls `link(alias, native)` and `set_adapter(alias, class)`;
`hyperdrive deploy` does both in the deployment's transaction (as the
registry admin) and declares the adapter class, for every native link the
build has an adapter for or calls, unless `resolve(alias)` already gives
that contract and adapter (an alias resolving elsewhere stops the deploy).
An account seen at its low 160 bits does not resolve back to its Starknet
address (only registered contracts, links and claimed Ethereum addresses
do), so a native token cannot `transfer_from` an account through an
adapter: a Morpho market cannot pull STRK collateral from an account this
way (measured on a devnet fork of Sepolia: "transferFrom reverted").
Native links have no EVM twin, so `diff` refuses them; `hyperdrive run`
exercises them (locally `native = "$value_token"` is the runner's token).
`build` prints the registry calls and ASSUMPTIONS.md lists each link.
registry/oracles holds Morpho Blue oracles reading Pragma and Chainlink on
Starknet Sepolia this way (PragmaOracle's price() read the live Pragma
ETH/USD and STRK/USD medians on a devnet fork; Chainlink's Starknet proxies
refuse reads from contracts not on their access list).

Native tokens as ERC20s (decided 2026-12-07; the blocker above is fixed).
The runtime recovers one account above 2^160 without any registry write:
the transaction's account (`tx_info.account_contract_address`). When the
registry resolves an alias to nothing and the alias equals that account's
low 160 bits, rt::alias::resolve_adapter returns the account (it was
`a` itself). The adapter's address arguments use a fixed lookup
(rt::alias::resolve_account): registry `resolve_with` in mode 2, then the
transaction's account, then the alias's own number if a contract is
deployed there (`get_class_hash_at` nonzero), else none; on none a
function that changes state reverts with `Error("hd: unknown account")`
(fail closed: the tokens would be lost), a view reads the number. The fix
lives in the adapter class and the runtime of new builds: the deployed
registry is not upgradeable and needs no change, and deployed contracts
(their rt::call already dispatches to adapters) need no redeploy, only the
new adapter classes. Proofs (Registry.lean): `resolveTx_eq` (nothing
changes for other aliases or accounts below 2^160, so the revm diffs see
the same addresses), `resolve_tx_account` / `resolve_tx_default` (the
transaction's account resolves back from the alias the contract sees,
given A-ALIAS for its low bits), `adapter_sound` (the adapter passes on
only the registered address, a registered contract with those low bits,
the transaction's account with those low bits, or a deployed contract at
exactly that number), `adapter_tx`, `adapter_registered`. A-ALIAS is
unchanged; it now also covers the transaction's account. Limitation: an
account that is neither the transaction's sender nor registered cannot be
paid through an adapter (Morpho `borrow(..., receiver = someone else)`
reverts until the receiver calls the registry's `register_account()`, see
"Value"). registry/native/sepolia.toml holds the STRK, ETH and USDC links
for any project (`include` in hyperdrive.toml merges `[links]`); the
site's EIP-1193 provider answers ERC20 reads of a native token from its
entry points, sends approve/transfer/transferFrom to the token itself and
turns its Transfer and Approval events into EVM logs. Tested: StarkAccount
(diff against revm, a Starknet-sized `frank` account), the
`native_vault_pulls_from_starknet_account` scenario, and
crates/hyperdrive/tests/fork_native.rs on a devnet fork of Sepolia (the
deployed Morpho Blue and PoolManager with real STRK and ETH).

First Sepolia demo (2026-12-08, archived). The first demo ran on a
registry whose value token was ETH; its state is archived at
registry/state/archive/sepolia-eth-value-registry.json and it is no
longer the live demo. On it, `hyperdrive deploy
registry/native/src/NativeTokens.sol` linked STRK, ETH and USDC and set
their adapters (5 transactions, 54.55 STRK; NativeTokens at
0x01031cf5...a65b reads decimals 18/18/6 and balances through them). A
second PragmaOracle (STRK/USD, 0x053b5e9c...46a8, EVM 0xa45dd218...40E1)
priced a Morpho Blue market: loan a test deployment of Ethena's USDe
source, collateral native STRK (0xEe98Ffb2...938d), AdaptiveCurveIrm,
LLTV 77%, seeded with 50,000 of the test USDe. Exercised from the deployer
account: `hyperdrive starknet-invoke` approved Morpho on the STRK contract
itself, `supplyCollateral` pulled 1,000 STRK through the adapter, `borrow`
paid out 20. `hyperdrive starknet-invoke <address> <entry point> [felts]`
sends a transaction to any native Cairo entry point (raw felts; a u256 is
low then high). A Uniswap v4 pool of that test USDe against STRK (fee
0.3%, tick spacing 60, no hooks; the test USDe was currency0) on the
PoolManager, initialized at Pragma's price (19.23 STRK per USD) and
seeded through the PositionManager with a full-range position of 1,000
test USDe and 19,229.47 native STRK (Permit2 allowances; STRK approved
Permit2 on the token itself). A swap of 10 test USDe through the
UniversalRouter (V4_SWAP, SWAP_EXACT_IN_SINGLE) paid out 189.83 STRK from
the PoolManager.

Tokens other projects issue (decided 2026-12-08). hyperdrive does not
launch other projects' tokens on Starknet: whether USDe, USDS, GHO, PYUSD,
weETH, PEPE, WETH9 and the like exist on Starknet is their issuers'
decision. Their catalog entries carry `not_launched` (the reason): they
still build and run their scenarios against revm, `hdreg deploy` skips
them and the site does not offer them as deployed contracts. Their
compile, diff and gas results stay valid.

STRK-value redeploy (done 2026-12-09). The live demo runs on a registry
whose value token is STRK (the default; see Value). Its stablecoin is
hyperdrive Test USD (tUSD, registry/oracles/src/TestToken.sol, a test token
with no value) with a faucet (1,000 tUSD per claim, once per 24 h). On it: a
Uniswap v4 tUSD/STRK pool with native STRK (currency `address(0)`), a
Morpho Blue market lending tUSD against native STRK collateral priced by
Pragma's STRK/USD feed, and a MetaMorpho vault "hyperdrive Test USD Vault"
(hdtUSD) over that market. Addresses: registry/state/sepolia.json. Governance
(registry/governance, M13) owns Morpho Blue and the PoolManager on it;
registry/governance/handover-sepolia.sh routes every fee to its timelock
and gives it live timings (M13, fees to governance).

One command runs the whole launch (2026-12-09): `registry/launch/sepolia.sh`
(a dry run with fee estimates by default; `--send` deploys, idempotent:
recorded contracts and wiring are skipped). It deploys the catalog's local
contracts (`[[local]]`: NativeTokens, tUSD, its faucet, the Pragma STRK/USD
reader and a Chainlink-style aggregator over it, the governance contracts),
the Uniswap v4, Morpho, ENS and ready-for-integration entries, runs each
entry's `after` wiring, funds the faucet, initializes and seeds the pool at
Pragma's price, creates and supplies the market, submits the vault cap and
hands Morpho Blue and the PoolManager to the timelock. Verified end to end
on a Sepolia-forked starknet-devnet. The ConduitController deploys since
the lowering follows a variable bound to `dataoffset("Child")` (hd-lower
`dataprop.rs`, 2026-12-09, local devnet), and Seaport 1.6 after it since
`create` recognises its constructor's transient-storage probe (10 bytes of
hand-written EVM init code; HdTloadProbe, see Calls; 2026-12-09, local
devnet: validate, getOrderStatus and a fulfillOrder with native STRK). Bridges and oracle networks (Chainlink,
CCIP, LayerZero, Stargate, Across, ERC-4337) are shown as "Ready for
integration" (catalog `integration`) with what their operators must add.

### Value (implemented)
The registry admin sets the network's value token once (`set_value_token`:
STRK by default, ETH or any ERC20; the local runner deploys `HdValue`, a
minimal ERC20). STRK is the default because it is Starknet's native token,
the one fees are paid in, as ether is on Ethereum: WETH9 wraps STRK, a
Uniswap v4 pool on `address(0)` is a native-STRK pool, and payable
functions take STRK. One value token per registry keeps every value
transfer between contracts in the same unit. Value
moves by pull, so a failing callee takes nothing, as on the EVM:

- An external call with value: the account approves the contract, then
  calls `__evm_call_value(calldata, value)`, which `transfer_from`s the
  amount before running with `callvalue = value`.
- `call` with value from a contract: fails without running the callee if
  the balance is too small; to an address without code it is a plain
  `transfer` to a known account (below); otherwise it approves the callee
  and calls its `__evm_call_value`. Value in a static frame halts that
  frame.
- `balance(a)` and `selfbalance()` read the token balance.

Recipients (fixed 2026-12-09, HD0112). A Starknet account is seen at the
low 160 bits of its address, and the full address cannot be recovered
from those bits (A-ALIAS). Value sent to an address without a contract is
therefore paid only to a known account (rt::alias::can_pay, Registry.lean
`payeeOf`): the Starknet address `resolve_adapter` gives it when that is
not the alias's own number (the registry's account, a claimed Ethereum
address with `ethereum_accounts = true`, or the transaction's account),
or the alias's own number when a contract (an account) is deployed there
(class hash nonzero; the local runner's accounts below 2^160). To any
other address the payment fails and nothing moves: `call{value: v}`
returns false (so `transfer` reverts), selfdestruct reverts with 'hd:
unknown beneficiary'. Before the fix the runtime transferred to the
alias's number, where no account lives, and the value was lost without a
revert (a Seaport seller or a Morpho receiver that is not the
transaction's sender). Divergence from the EVM, where the value would
arrive: a contract can pay value only to the transaction's sender,
contracts, claimed accounts in `ethereum_accounts` mode, accounts that
registered their low 160 bits (`register_account`, below), and accounts
deployed at their 160-bit number. `check` notes HD0112 at every `call`
with a non-literal-zero value and at selfdestruct. Foundry tests: an
address named by `makeAddr`/`vm.addr`, `deal`, `label` or `prank` gets the
test contract's class placed at its number (as in Foundry, where any
address can receive value), so tests that pay such addresses behave as on
the EVM. Proofs: `RegistryProof.payee_sound` (value goes only to the
alias's registered address, a registered contract with its low bits, the
transaction's account with its low bits, or a deployed contract at its
number), `RegistryProof.payee_tx` (the transaction's account is paid at
any size), `ValueProof.value_unknown_fails` (an unknown recipient fails
the call, or halts a static frame, with the token state unchanged),
`ValueProof.selfdestruct_unknown`; `call_value_eq` and `selfdestruct_eq`
now cover known recipients. Native adapters already failed closed on
unknown accounts (rt::alias::resolve_account); a create endowment goes to
the new registered contract, so neither changes.

Registered accounts (implemented 2026-12-09, needs the new HdRegistry
class). An account makes itself payable by contracts with one call to
the registry: `register_account()`, which records `accounts[low160(caller)]
:= caller`. `resolve_with` (every mode) and `resolve` return it as a
non-contract when no alias (and, in `contract_aliases = "starknet"` mode,
no contract's low bits) holds those bits, so `rt::alias::resolve_adapter`,
`can_pay` and the native adapters (`resolve_account`) reach it with no
runtime change: a contract pays it value, and a native token behind an
adapter transfers to it, whoever sends the transaction (a Seaport seller,
a Morpho receiver). The forward direction is unchanged: an account is
still its low 160 bits for `msg.sender`, `tx.origin` and typed address
arguments.

- Entry point: `register_account()`, Starknet invoke to the registry,
  selector `0x0297498bcd1cb0ce4f46fe386626f2f21aeee49ee647c8bf29575f5b60588eda`
  (`sn_keccak("register_account")`), empty calldata. The caller registers
  only itself. Calling it again is a no-op.
- Refusals: `'hd: bad alias'` (the caller's low 160 bits are 0),
  `'hd: registered contract'` (the caller is a registered contract; a
  claimed account may register), `'hd: alias taken'` (the bits are
  another account's, a registered alias: contract, link or claim, or a
  registered contract's low bits, `by_low`).
- The other entry points keep the bits free: `free_alias` (`pin`, `link`,
  `claim`) refuses an account's bits, `register_with` refuses an alias or
  a contract whose own low 160 bits are an account's, and `link` refuses a
  target whose low bits are an account's (a 2^-160 event for honest
  deployments).
- View: `account_of(alias: u256) -> felt252` (selector
  `0x03a8811430aebb75d552578aa4b5de4d0be0630bc4d3f4d82ea3fd41242de6f9`,
  calldata `[alias.low, alias.high]`): the account registered under the
  bits, or 0. A wallet UI checks `account_of(low160(account)) ==
  account` to show whether receiving is enabled.
- Event `AccountRegistered`: keys `[sn_keccak("AccountRegistered")]` =
  `0x00d794ec410de16b00270557d3f2f0a9447efec1a50a4b41262e8699a47569bd`,
  data `[account, alias.low, alias.high]`.
- Scenarios: `register <account>` runs it (nothing on revm, where every
  address can receive value); examples/Piggy.scenario pays frank (above
  2^160) after `register frank`, compared with revm.

Proofs (Registry.lean): `register_account_ok` (the index only maps bits to
an account with those bits, `AcOk`, and stays disjoint from aliases and the
contracts' low-bits index, `AcFree`), `register_with_acfree`,
`claim_acfree`, `link_acfree` (the other writes keep it disjoint, given
their new guards), `resolve_registered_account` (a registered account
resolves back from its low 160 bits at any size, in every mode, for every
transaction, with no assumption on its bits), `adapter_registered_account`,
`payee_registered_account`; `resolveWith`, `resolveTx`, `adapterAddr` and
`payeeOf` take the index, and the earlier resolve-back theorems for
unregistered accounts gain the hypothesis that no other account registered
their bits (`nac`), part of A-ALIAS. The Lean-Cairo registry differential
(crates/hd-cairo/tests/lean_diff.rs, suite `registry`) runs
`register_account` with colliding and Starknet-sized addresses against
the model's guards and checks `resolve`, `resolve_with` and rt::alias's
resolution afterwards.

Without a value token every balance is 0 and every value transfer fails.
`diff` and `test` fund each test account with 100 ether on both chains and
compare every balance at the end.

### Two ABIs (implemented)
Each compiled contract exposes `__evm_call(calldata)` (raw EVM ABI as
`[len, 16-byte chunks]`, used between hyperdrive contracts and by
`hyperdrive call`/`invoke`) and typed Starknet entry points generated from
solc's ABI (crates/hd-lower/src/typed.rs, runtime/rt/abi.cairo). A
typed entry point takes and returns raw felts (`rt::abi::Rest`); the class
ABI gets the typed signatures (`typed::patch_abi`; checked identical to
what the Cairo compiler writes for typed parameters). Two paths:
- Static signatures (every parameter and result a uintN, intN, bool,
  address, bytes32, or a fixed array or struct of these): the entry point
  calls the contract's one `#[inline(never)] __hd_fast` with a u128
  descriptor of 4-bit ops per leaf and a head (selector, calldata bytes,
  Serde felt count). `rt::abi::fast_calldata` builds the calldata,
  `__hd_exec` (the same function behind every `__evm_*` entry point)
  runs solc's dispatcher, routing to part classes as usual, and
  `rt::abi::fast_decode` gives the Serde result. No library call and no
  storage access.
- Dynamic signatures (bytes, string, T[], bytesN with N < 32): one
  library call to the shared codec class `HdAbi` (runtime/precompiles.cairo)
  with the selector, the raw Serde arguments and packed (LEB128)
  descriptors; HdAbi ABI-encodes, runs the contract's own
  `__evm_call`/`__evm_staticcall` by library call (same frame, so the
  caller stays the caller) and decodes. HdAbi's class hash is embedded at
  build time (`__hd_abi_class`): hyperdrive compiles HdAbi and computes
  its class hash with ABI `[]` (tool-independent, like the part classes),
  `build` checks the written HdAbi class has that hash, and `deploy`
  declares that class. It is still registered as `'hd.abi'` for
  discovery. Test builds use HdAbi's test class hash.
Both paths give the same results as `__evm_call` (checked on every call of
every optimized `hyperdrive test` run and in `bench`: the runner makes the
typed call on a snapshot of the chain and compares results, revert data
and events, crates/hyperdrive/src/typed_abi.rs). The split planner counts
the wrappers and fast-path helpers against the main class only (measured
as the typed minus untyped main class). The lowering of the Yul itself is
unchanged, so the proof is unaffected; the codec is glue outside the
lowering proof (tested against the raw path and devnet). It is proved
separately in proofs/Hyperdrive/Abi*.lean: `typed_calldata_eq`,
`typed_result_eq`, `fast_calldata_eq`, `fast_decode_eq` and `unpack_pack`
show both paths write solc's ABI encoding and read results back into
their Serde felts, for every supported type.

- Types: `uintN` -> `u8..u128` or `u256` (next Cairo width up), `intN`
  (N <= 128) -> `i8..i128`, wider ints -> `u256` two's complement, `bool`,
  `address` -> `ContractAddress` (argument) or `EthAddress` (result),
  `bytes32` -> `u256`, `bytesN` (N < 32) -> `felt252` (the N bytes as an
  integer), `bytes`/`string` -> `ByteArray`, `T[]`/`T[k]` -> `Array<T>`,
  structs -> ABI structs (`<Name>Out` for a result struct with
  addresses). Functions with other types (external function pointers) are
  skipped with a build hint; they stay reachable through `__evm_call`.
- Names: snake_case of the Solidity name (`balanceOf` -> `balance_of`),
  keyword-safe (`type_`). Overloads append their parameter type tags
  (`safe_transfer_from_address_address_uint256`). A name that still
  collides, or starts with `__`, gets `_0x<selector>`.
- `view`/`pure` functions are `self: @ContractState` and run as a static
  frame; everything else is external. `payable` value cannot ride a
  typed call (Starknet has no call value); use `__evm_call_value`.
- Addresses, alias mapping: an argument `ContractAddress` is mapped to the
  160-bit alias the contract sees for that address (rt::alias::alias_of:
  registered contracts' CREATE alias, claimed Ethereum addresses with
  `ethereum_accounts = true`, else the low 160 bits; HD0101). A result is the 160-bit value as `EthAddress`: an
  account's Starknet address cannot be recovered from its low 160 bits
  (A-ALIAS), and returning a guess would be wrong for accounts.
  `HdRegistry.resolve` maps contract and claimed aliases back (HD0160).
- Events stay in the EVM layout (HD0130), by decision for now: keys are
  the topics as (high, low) u128 felts, data is `[len, chunks]`. They are
  not declared in the class ABI (a typed event per Solidity event would
  need keys[0] = sn_keccak(name), so the runner and `diff` would have to
  map it back to topic0). `hyperdrive invoke` decodes them with the
  Solidity ABI.
- Parameter names come from solc's ABI; unnamed ones (public mapping
  getters: solc does not name their keys) are `arg0`, `arg1`, ....
- Constructor calldata, by its first felt (rt::abi::ctor_data):
  `[-1, registry, len, chunks]` ABI-encoded Solidity args (runner,
  `hyperdrive deploy`); `[-2, registry]` deferred (`create` from another
  hyperdrive contract; `__hd_init` runs the constructor); anything else
  is typed, `[registry, typed args...]` (starknet.js, sncast, UDC). The
  class ABI's constructor entry is patched to the typed form.
- The contract's alias deployer: through the Universal Deployer the
  deploying account is the deployer (the UDC is the caller there, as an
  EVM creation transaction is sent by its account), both for the alias
  nonce and for `msg.sender` in the constructor (rt::alias::deployer).
  The registry admin is the transaction's account for the same reason.
- `[abi] typed = false` in `hyperdrive.toml` leaves only `__evm_call`.
  `__hd_sload` (storage reads for `diff`) exists only in test builds.

### Deployment (implemented)
`hyperdrive deploy <file.sol> --network <name|url> --account ...`
(crates/hyperdrive/src/cmd/deploy.rs, net.rs, starknet-rust):
1. Once per network, idempotent, recorded in `~/.hyperdrive/networks.toml`:
   declare and deploy `HdRegistry` (UDC), set its value token (STRK by
   default, `--value-token`), declare the shared classes (precompiles and
   the typed-ABI codec HdAbi, HdTloadProbe and HdClone, hd-lower
   `runtime::PRECOMPILE_CLASSES`) and register them with `registry.declare`. Each step is skipped when the chain
   already has it.
2. Declare the split part classes, then the main class (Blake2s compiled
   class hash, retried with the Poseidon one when the node rejects it).
3. Deploy through the UDC with `[-1, registry, ABI-encoded args]` and
   print the Starknet address, the EVM alias, class hashes, explorer
   links and fees. Recorded in `out/<Name>/deployments.json`.
`--dry-run` estimates fees without sending. `hyperdrive call` and
`hyperdrive invoke` take Solidity call syntax, go through `__evm_call`,
and decode returns, events and revert reasons with the Solidity ABI.
Tested end to end against starknet-devnet 0.12
(`cargo test -p hyperdrive --test devnet -- --ignored`).

## 5. Correctness statement (target)

For a compiled contract C and its Yul source Y, and any sequence of external
calls: storage (through `h`), return data, revert or success, and emitted
events of C match Y's Yul semantics, excluding gas. Out of gas is an allowed
divergence. This holds under the profile's mapped assumptions.

Trusted computing base, made explicit: solc (Solidity to Yul), the Yul
parser, the Cairo compiler (that it runs the printed Cairo as
proofs/Hyperdrive/Surface.lean models it), the runtime library's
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
- Class splitting and outlining (LibCall.lean, Split.lean, Outline.lean),
  over a model of Starknet's library call (LC-CONTEXT, LC-RESULT,
  LC-PANIC): `SplitProof.split_correct` / `ctor_correct` (a split
  contract has the unsplit contract's outcomes, including the
  constructor in a part), `prune_iff`, `sel_correct` (SplitSel.lean:
  every switch split.rs `Defs::is_selector` accepts evaluates to the
  dispatcher value where the execution reaches it; A-SPLIT-SEL is no
  longer assumed), `dispatch_sel`, `routes_eq_route`,
  `Plan.classNames_*`, `merge_wf` (compaction);
  `OutlineProof.outline_correct` (an outlined function gets and gives
  back the whole frame; failing halts re-panic with the same data).
  Residual: A-SPLIT-HASH (embedded class hashes name the compiled
  classes), A-OUTLINE-RT (the
  builtins are their transcriptions in OutlineRt.lean and
  OutlineEnv.lean, differentially checked, and the lowering accepts no
  other builtin; their frame invariants and cache independence are
  proved for all 91, for any Starknet behaviour).
- Linked libraries (Link.lean), over the same library call model:
  `LinkProof.link_correct` / `link_simulates` (link.rs `apply`
  transcribed: the linked program has exactly the original's executions
  at every call depth, given that `linkersymbol(name)` evaluates to the
  linked address without changing the state, which is what solc's linker
  makes true on the EVM); `aliasOf_eq` (the alias is the low 160 bits of
  the class hash); `classOf_lookup` / `classOf_ne_zero` (the generated
  `crate::libs::class_of` maps each alias to its library's class and
  every other address to 0, given link.rs `check_table`, which every
  build runs); `lib_delegatecall` (rt::call `delegatecall`,
  `run_delegate`, `decode` and `delegate_entry` transcribed: the library
  runs in the caller's context with the caller's value and static flag,
  from a world EVM code cannot tell from the caller's, and the caller
  gets success, return data and the library's world, or failure, revert
  data or none, and its own world back; every run of the library code is
  reached); `immutable_lib`; `storage_laws` (the bookkeeping slots read
  back and leave every other namespace unchanged). Residual: A-LIBRARY
  (no registered contract alias equals a library alias; the declared
  class under each embedded hash is the compiled library), LC-*, H-TAG
  with canonical byte strings for the library's outcomes.
- Passes as whole program transformations (proofs/Hyperdrive/Pipeline/):
  `PipelineProof.fold_correct` (fold.rs transcribed: F1-F4 on every
  function and the top-level code; the folded program simulates the
  original at every call depth, for well-scoped Yul without shadowing and
  builtins pure on the folded names), `PipelineProof.eval_spec` (fold::eval
  transcribed equals the Yellow Paper on every word), `ev_cond` (F3),
  `PipelineProof.cond_correct` (`Lowerer::cond`: native comparisons and
  `is_zero` compute `c != 0`), `PipelineProof.halts_sound` and
  `no_success_halt` (halts.rs: a function lowered without `Result` never
  halts successfully, so dropping `?` changes no run), and
  `compile_correct` / `simulates_trans` (simulating passes compose with the
  lowering).
  `ScratchProof.scratch_correct`: scratch.rs transcribed (byte liveness
  S1-S5, gen/thru/exit summaries, loop heads equal to Rust's loop, the
  free pointer gate); runs of the rewritten program match the original's
  with final states equal except on bytes 0..63, given builtins that read
  only their S1 bytes (`ScratchHyp`, grounded for mload/mstore in the byte
  model). The summary rounds reach a fixed point within their bounds
  (128 * |fns| + 1 for gen/thru, 64 * |fns| + 1 for exit sets), so the
  `convB` check always passes (`tabsOf_conv`, `scratchProg_eq`), and
  scratch.rs's early-exit loops, bounded the same way, return the same
  summaries on the 64 scratch bytes (`genRust_eq`, `exitRust_eq`).
  `PipelineProof.memfwd_correct`: memfwd.rs transcribed (facts along
  control flow M1-M4, write summaries, call-site entry facts M5 checked by
  `entryOK`, slot hashes M6, fresh stores M7 with proved-fresh names);
  the rewritten program has the same runs and final states, given the
  builtins' memory laws (`Laws`: mload/mstore/frame proved for mload and
  mstore in a byte model with msize; frame for the other writing builtins,
  halts never returning, `memoryguard(x) = x` and H-M6 assumed). The
  write summary rounds reach a fixed point within 33 * |fns| + 1 rounds,
  so `summOK` always passes, and memfwd.rs's loop (bounded by
  34 * (|fns| + 1)) returns the same summaries (`summaries_eq`,
  `summaries_rust`). M5: memfwd.rs iterates `entryStep` as Lean does (from
  no facts, |fns| + 1 times or to a fixed point; fresh names numbered in
  function order) and runs the same `entryOK` check; at a fixed point the
  check passes (`entryOK_of_fix`, `entries_fix`). Residual: that the
  iteration reaches a fixed point within |fns| + 1 rounds is not proved
  (it does when no cycle of calls links functions with entry facts;
  otherwise the check may fail and the pass uses no entry facts, which is
  sound). halts.rs: the rounds close within |fns| rounds and Rust's loop
  (BTreeMap order, in place, bounded by |fns| + 1) returns the same set
  (`resultIter_closed`, `result_functions_eq`). Generic argument:
  `Fix.stable_after`.
  `PipelineProof.DataProp.dataprop_correct` (dataprop.rs transcribed: the
  rewritten program has every execution of the original, same outcomes and
  final states, at every call depth, on well-scoped Yul without a function
  named `dataoffset`, given `DataConst`: `dataoffset(l)` returns a constant
  and leaves the state alone, which rt::ctx::dataoffset does, returning
  0; assumed, as it is not among the transcribed builtins of
  Pipeline/Builtins.lean), `dataG_sim` (with its check) and
  `pipeline_data_correct` (then `passes::run` and the lowering).
  `PipelineProof.passes_correct` / `pipeline_correct`: `passes::run` for
  any number of rounds, then the lowering, matches every run of the input
  Yul, final states equal except on scratch bytes 0..63, with no
  well-formedness hypothesis: each pass runs only when its input passes
  wf.rs's check (Yul scoping without shadowing, no function named like a
  builtin the passes treat specially, the free pointer setup calling no
  user function), transcribed in Pipeline/WF.lean and proved to imply each
  pass's hypothesis (`scS_sound`, `wfB_foldOK`, `wfB_memfwd`,
  `scratchB_wf`), and is skipped otherwise (`foldG`, `memfwdG`,
  `scratchG`). The lowering runs the check, plus distinct function names,
  on the parsed Yul and fails the build when it does not hold; debug
  builds report a skipped pass. That the passes preserve well-formedness
  is not proved (the check makes it unnecessary; no skip occurs on the
  test corpus).
  `PipelineProof.Builtins` (Pipeline/Builtins.lean) derives the pass
  hypotheses from the runtime transcriptions: `foldPure_of_rt` (FoldPure
  in full: the 17 folded builtins are their rt/word.cairo transcriptions),
  `successHalts_of_lift`, `laws_of_lift`, `table_ni` and
  `scratchHyp_of_lift` on byte states `LSt W` (memory packed in u128
  chunks), and `pipeline_correct_rt`, `pipeline_correct` with these
  derived. Residue, with reasons: builtins without a transcription
  (calls, `create*`, `log*`, `sstore`, `datacopy`, `selfdestruct`, `pop`,
  `hd.slot_hash*`) keep their part of each hypothesis as a field;
  `Laws.mload` says mload returns a value, but the runtime's mload halts
  out of gas at offsets of 2^31 or more, so that halt is left out of the
  oracle (`LiftRt`; `mload_rt` states the law that holds with it);
  keccak256's input model is abstract and needs `InpLocal` (it hashes the
  bytes it reads); ScratchHyp is proved only on byte states `LSt W`, not
  on the frame `Ctx W`.
- `SlotsProof.slot_hashing_preserves_storage`: running the same storage
  operation sequence on slots c + o / keccak(m) + o and on c + o /
  P(m') + o reads the same words, if both hash regions are separated
  (A-SLOT-HASH) and offsets are below 2^64; `poseidon_small_consts` shows
  constants below 2^255 never meet the Poseidon region. The eligibility
  analysis (that the rewritten program accesses exactly those slots and
  never observes a hash otherwise) is an argument in "Storage slot
  hashing", checked by revm comparison, not proved.

The lowering in Lean (`Hyperdrive.lowerS`) mirrors crates/hd-lower rule by
rule, including the continue-wrapper (`let stop = loop { body; break false };
if stop { break }`) used for loops whose body contains `continue`, since a
Cairo `continue` would skip the `post` block. Name mangling, ANF temporaries
and `?` propagation are proved in the printer proof (Surface.lean). Runtime builtins are
proved against their specs as line-by-line transcriptions: the typed ABI
(Abi*.lean), value transfers with rollback (Value.lean), the environment
and call builtins (Env.lean) and the precompiles in Precompiles/ (routing,
modexp, blake2f, ripemd160, ecAdd, and the input guards of ecrecover,
sha256 and P256VERIFY). The bn254 modulus p and group order r are proved
prime by kernel-checked Pocklington certificates (Precompiles/Prime.lean,
`decide +kernel`, no native_decide), so ecAdd needs no primality
hypothesis. The guard and encoding layer of ecMul, ecPairing, KZG and the
EIP-2537 precompiles is proved against EIP-196, EIP-197, EIP-4844 and
EIP-2537 (Precompiles/Guards.lean): ecMul's point check, infinity and
scalar mod r handling and its window schedule; ecPairing's length,
coordinate, curve and subgroup checks and which pairs reach the pairing
check; KZG's length, versioned hash, field element and compressed point
checks and output constants; EIP-2537's field element encoding, limb
conversions, input lengths and record loops. The modular-arithmetic
circuits are transcribed gate by gate (Precompiles/Circuits/*.lean,
generated by crates/hd-cairo/tests/circuits_lean.rs, which fails when
they are stale), shown definitionally equal to Lean mirrors of the
generator's building blocks (CircuitRef.lean, BnRef.lean, BlsRef.lean,
`kernel_rfl`), and those proved against algebraic specs by `grind`'s ring
normalizer over Fin p (Tower.lean, BnTower.lean, BlsTower.lean,
EcdsaCurve.lean): Fp12 product, conjugation and Frobenius (with the
Frobenius constants checked by kernel computation), the curve and twist
equations, the G1 chord and tangent circuits (and that they keep points
on the curve), each Miller doubling and addition step (tangent or chord
on the twist, times the line), and the ecdsa circuits as chains of
chord and tangent steps. The bls12-381, secp256k1 and secp256r1 base
fields are proved prime (PrimeCerts.lean). Still tested against revm,
not proved: the loops over the circuits (scalar multiplication as a
whole, the Miller loop schedule, final exponentiations, cyclotomic and
compressed squarings, square roots, subgroup tests, map to curve, the
ecdsa Straus schedule); sha256 and secp256k1/r1 are Starknet syscalls
(trusted). Later milestones (M8k, M8l, M8m) prove most of these loops;
M8n proves the last cited theorems and hypotheses of both precompile modes.
M8o proves the remaining scalar multiplications (bls12-381 `g1_smul`,
MAP_FP_TO_G1's clearing) and KZG end to end up to one hypothesis shared
with both pairing checks: that the Miller loop's circuits and the Fp12
inverse do not fail on valid inputs (tested). M8p proves it for
bls12-381 and M8q for bn254, so no precompile pairing check has a
hypothesis on its circuits. docs/proofs.md has the table of theorems per
precompile address.

The printer is proved (proofs/Hyperdrive/Surface.lean to Render.lean):
Surface.lean models the Cairo fragment the printer emits (let, let mut,
tuple lets, nested calls, `?` on `Result<_, Halt>`, loop/break, loops with
a value, if/else-if chains) with big-step semantics in Cairo's evaluation
order; Printer.lean transcribes `Lowerer` from Cairo-Core to it.

- `Surface.print_ok`: a printed Cairo-Core statement runs as the statement
  does: temporaries reproduce the right-to-left argument order, `?`
  propagates a success halt as `Err`, a revert is a panic.
- `Surface.printed_correct`, `Surface.program_printed_correct`: composed
  with `lower_correct` / `program_correct`, Yul to printed Cairo is a
  theorem, for whole programs at every call depth (functions printed
  without `Result` provably never see an `Err`).
- `Surface.text_injective`, `fnText_injective`, `text_not_reserved`,
  `fn_not_reserved`, `text_ne_fn`: the mangling is injective and never
  produces a Cairo keyword or a name the module binds.

Still trusted: that the Cairo compiler runs the printed text as Surface.lean
says (one flat variable map where Cairo scopes `let`s; the printer never
reads a name out of its scope), and that the runtime functions are the
oracle the theorems assume.

Transcribed and differentially checked: Lower.lean + Printer.lean +
Render.lean print 2,000 random Yul programs to the same Cairo text as
crates/hd-lower (`cargo test -p hd-lower --test lean_diff`, about 7s;
`HD_LEAN_DIFF_N` for more). The runtime models run about 13,500 random
and edge cases on the Cairo VM (`cargo test -p hd-cairo --test lean_diff`,
36s run plus 2s compile on the development machine; `HD_LEAN_DIFF_RT_N`,
`HD_LEAN_DIFF_SEED`, `HD_LEAN_DIFF_SUITES`): Word.lean and Memory.lean
against rt/word.cairo and rt/memory.cairo (8,500 cases); Keccak.lean
(`keccak_input`, the digest's byte order and the frame cache, through
`ctx::keccak256` after mstore/mstore8, with Keccak-256 itself computed in
Diff.lean; about 2,200); Storage.lean (`write_slot`/`read_slot`, `sstore`/
`sload`, and the raw felts at the slot's Poseidon base; about 1,300);
Boundary.lean and LibCall.lean's `fromFeltsPrefix` (`from_felts_prefix`,
`byte_at`; 500); Registry.lean against a deployed HdRegistry (`pin`,
`register_with`, `link`, `alias_of`, `resolve`, `resolve_with` in all
four modes, and rt::alias `alias_of_at` and `resolve`; 600, about 24s);
and Create.lean (`create_address` / `create2_address` against `createPre`
/ `create2Pre`, CREATE nonces through register and `create_failed`
against `runCreate`, and `take_deferred` against `take`; about 340). A
deliberately wrong transcription in each of the five new suites was
caught. OutlineEnv.lean adds 8,968 cases (about 3s run when alone):
`pure`, every word builtin of `pureFns` against rt/word.cairo (6,750),
and `frame`, 250 frames through call's `decode` / `store_returndata`,
`create::prepare`, `env::log` (the emitted keys and data) and
`ctx::slot_hash` (the Poseidon input, the slot and its trace event),
comparing msize, memory, returndata and the child after them (2,218);
wrong transcriptions of clz, `store_returndata`'s length, the log topic
halves, `prepare`'s clamp and slot_hash's chunk order were each caught.
`hddiff builtins` lists the names of OutlineEnv.lean's table; hd-lower's
`builtins_match_lean` lowers a call of every Yul builtin name and checks
that the lowering accepts exactly those (91 of 95 names; dropping one
from the table was caught). Both tests use `proofs/Diff.lean` (`lake exe
hddiff`); a new model gets a suite there.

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
  Also runs Foundry tests (`*.t.sol`) on Cairo; see below.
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
- `hyperdrive init [dir]` - scaffold a project (Counter.sol, a scenario,
  Counter.t.sol, foundry.toml, hyperdrive.toml), or add hyperdrive.toml to
  an existing Foundry project. Projects read foundry.toml (src, test, libs,
  remappings, evm_version) and remappings.txt, as forge does. `--solc`
  takes any official 0.8.x release (fetched and sha256-checked); before
  0.8.8, which has no `--include-path`, include directories are passed as
  absolute remapping targets.
- `hyperdrive completions <shell>`; `--json` on check, test and bench;
  exit codes 0 ok, 1 found a problem, 2 usage, 3 could not run; colors
  off when piped, with NO_COLOR or `--color never`.

Foundry tests on Cairo (crates/hyperdrive/src/cmd/forge.rs,
runtime/forge.cairo): a test contract is lowered like any contract, except
that its module imports `forge::shim` as `rt`, the runtime with `call` and
`staticcall` routed through the cheatcode layer. The lowering itself is
unchanged and the contracts under test are compiled as for deployment.
Cheatcodes run in the test contract's frame with the local runner's
`testing` hints (set_contract_address for prank, deal, load and store;
pop_log_raw for expectEmit; set_block_timestamp/number for warp and roll).
Assertions and other pure cheatcodes are Cairo too, dispatched by a
selector table generated by scripts/forge-std-mini.py; their messages are
forge's. An empty `HdVm` contract sits at the cheatcode address so that
solc's extcodesize checks pass. Anything unsupported reverts with
`HdUnsupportedCheatcode(bytes4)`, reported by name and Solidity line. Each
test runs from a snapshot of the state after `setUp()`. Projects without
forge-std get a minimal one (runtime/forge/forge-std).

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
crates/hd-registry    registry backend (bin: hdreg): catalog, Sourcify, attestations, site data
registry/             catalog.toml, attestation contract, scenarios, configs, explorer site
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
- [x] M6b printer proved (Surface.lean model of the printed Cairo, Yul to
      printed Cairo for whole programs, mangling injective and unreserved);
      transcriptions differentially checked (try: `cargo test -p hd-lower
      --test lean_diff -- --nocapture`)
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
- [x] M8g proofs, class splitting and outlining: a library call model
      (LibCall.lean); split routing, pruning, the constructor part and
      compaction (Split.lean); the outline stub's frame round trip and
      the keccak cache (Outline.lean). A-SPLIT and A-OUTLINE narrowed to
      A-SPLIT-HASH, A-SPLIT-SEL and A-OUTLINE-RT; A-SPLIT-SEL since
      proved (`SplitProof.sel_correct`) (try: `hyperdrive prove`)
- [x] M8h proofs, linked libraries: the link pass as a whole-program
      transformation, the libs table (with a build-time collision check)
      and delegatecall to a library as the EVM's DELEGATECALL (Link.lean);
      A-LIBRARY narrowed to contract aliases and declared class hashes
      (try: `hyperdrive prove`)
- [x] M8i more transcriptions differentially checked: Keccak,
      Storage, Boundary, Registry and Create suites beside Word and Memory
      (try: `HD_REQUIRE_LEAN=1 cargo test -p hd-cairo --test lean_diff --
      --nocapture`)
- [x] M8j proofs, remaining hypotheses: bn254 p and r proved prime
      (kernel-checked Pocklington certificates, Prime.lean), so ecAdd has
      no primality hypothesis; the guards and encodings of ecMul,
      ecPairing, KZG and EIP-2537 (Guards.lean); A-OUTLINE-RT proved for
      the 20 transcribed frame builtins and narrowed to the others
      (OutlineRt.lean) (try: `hyperdrive prove`)
- [x] M8k proofs, precompile circuits: the bn254, bls12-381 and ecdsa
      circuits transcribed from the Cairo (checked fresh by
      `cargo test -p hd-cairo --test circuits_lean`); Fp12 product,
      conjugation and Frobenius, curve equations, G1 chord and tangent
      steps with curve closure, Miller doubling and addition steps, and
      the ecdsa steps proved against their algebraic specs; bls12-381,
      secp256k1 and secp256r1 base fields proved prime (try:
      `hyperdrive prove`)
- [x] M8l proofs, A-OUTLINE-RT for every builtin: the other 71
      builtins the lowering accepts transcribed from runtime/rt with
      Starknet as an arbitrary world step; all 91 keep the frame
      invariants and are independent of sound keccak caches
      (OutlineEnv.lean `full_good`, `outline_correct_env`); new `pure`
      and `frame` lean_diff suites, and `builtins_match_lean` for the
      lowering's builtin set (try: `hyperdrive prove`)
      steps with curve closure, Miller doubling and addition steps (and
      that they keep T on the twist: `Twist.lean`, ring identities over
      Fp2 checked by the reflective normalizer `ring_eq`/`lin_comb` of
      `Ring.lean`), and the ecdsa steps proved against their algebraic
      specs; bls12-381, secp256k1 and secp256r1 base fields proved prime.
      Final exponentiations (F12Ring, FinalFrob, BnFinal, BlsFinal: Fp12
      as a commutative ring, the Frobenius as the p-th power, inv12,
      Granger-Scott and Karabina squarings, exp_x and final_exp transcribed
      1:1, differentially tested against the Cairo with 7 mutants:
      `cargo test -p hd-cairo --test final_diff`) equal f^((p^12-1)/r)
      (bls12-381: its cube); bls12-381
      hash-to-curve (BlsMap*: SWU, isogenies, sqrt, psi, endomorphism
      checks) proved against RFC 9380; the Cairo sgn0/sgn0_f2 on u384
      limbs equal the model's on reduced values (`sgn0_rep`,
      `sgn0F2_rep`), and every u384 reaching them is reduced (read_fp's
      guard, zero(), and the circuit outputs, which the corelib's
      U96LimbsLtGuarantee checks to be below the modulus: trusted, as
      in Circuit.lean). bls12-381 G2 (EcModule, BlsG2): g2_add,
      g2_neg, g2_xmul, g2_mul, g2_xmul_any and psi_opt (transcribed 1:1)
      are +, -, [|x|], [s] and psi on the twist E2 (associative:
      `assocT`); psi is an endomorphism with psi^4 - psi^2 + 1 = 0;
      map_g2's cofactor clearing is RFC 9380's h(psi) (`clearG2_poly`)
      and equals [h_eff] Q (`clearG2_heff`) given PsiFrob
      (psi^2 - t psi + p = 0) and OrderE2 (h2 r kills E2(Fp2)), both
      proved by certificate in M8n. The reduction is a kernel-checked certificate
      in the ideal (X^2 - tX + p, X^4 - X^2 + 1, n); the Frobenius
      relation alone does not suffice. G2 subgroup checks
      (G2Subgroup): bls12-381 in_g2 is true exactly when
      psi(q) = [x] q (Scott 2021); bn254 in_subgroup exactly when
      [x+1] q + psi([x] q) + psi^2([x] q) = psi^3([2x] q) (El
      Housni-Guillevic-Piellard 2022), when their circuits succeed, and
      false when one fails. That these tests are equivalent to order r
      is proved in M8n. Miller loops (Miller*: drivers
      transcribed 1:1 and differentially tested by
      `cargo test -p hd-cairo --test pairing_diff`; untwisting bridge;
      after the final exponentiation equal to the textbook Miller
      functions, so `final_exp(miller(pairs)) = 1` is the EIP-197 /
      EIP-2537 pairing check: `MillerFinal.bn_check`, `bls_check`).
      Scalar multiplication (EcGroup, EcAssoc, EcScalar, EcStraus): the
      affine group law's closure, commutativity and associativity on
      every nonsingular curve (`EcGroup.assoc`: each sum read through
      its line, the generic case through the conic x^2 + beta x +
      gamma - s y vanishing on both lines' points; every identity a
      certificate of at most eight terms, the file checks in seconds),
      so ecMul's window loop is (s mod r) P and the ecdsa Straus loops
      are u1 G + u2 Q with no hypothesis left; EcOrder: for P of prime
      order r, ecMul's loop never meets an exceptional step
      (`g1smul_total`), while the Straus loops can (Q = G,
      u1 = u2 = 1) and then fall back to the syscalls (`k1_sel`,
      `r1_sel`), with the constant tables
      kernel-checked to be j G (try: `hyperdrive prove`)
- [x] M8m proofs, proved precompile mode (2026-12-07): with
      `[precompiles] proved_g2 = true` the runtime computes the
      definitions with operations already proved to be the group law
      (ProvedMode.lean, no hypothesis): bls12-381 `in_g1_r` and
      `in_g2_r` and bn254 `in_subgroup_r` are true exactly when
      [r] q = O (`G1Bls.inG1R_iff`, `G2SubBls.inG2R_iff`,
      `G2SubBn.inSubgroupR_iff`; g1_add and the bn254 g2_add, with a new
      chord circuit g2_d0a, proved to be the group law: `g1Add_eq`,
      `G2SubBn.g2Add_eq`), and `map_g2_heff` is [h_eff] of the
      isogeny's point, RFC 9380's clear_cofactor (`mapG2Heff_some`;
      `g2_mul_wide` over 256-bit limbs: `ProvedMode.mulWide_eq`).
      `mapG2Heff_eq_mapG2`: both maps agree (given PsiFrob and OrderE2
      here; on every input since M8n). The default mode then still
      rested on the cited equivalences (Scott's psi(q) = [x] q and El
      Housni-Guillevic-Piellard's check are order r) and on PsiFrob and
      OrderE2 for map_g2, and G2MSM's GLS scalar multiplication
      (g2_smul) was tested, not proved; M8n proves all of them. Measured L2 gas, default -> proved
      (`hyperdrive bench examples/Bls.scenario examples/Pairing.scenario`
      and `hyperdrive bench tests/rt/proved`): MAP_FP2_TO_G2 10.35M ->
      68.4M (+561%), G1MSM one pair 5.23M -> 17.4M (+233%), G2MSM one
      pair 8.62M -> 31.3M (+263%), PAIRING_CHECK two pairs 71.2M ->
      141.0M (+98%), KZG valid proof 79.2M -> 103.6M (+31%), bn254
      pairing two pairs 87.3M -> 127.4M (+46%); calls failing early are
      unchanged, rejecting a point outside the subgroup costs up to 6x
      more. Every affected call is over 15% dearer, so the fast path
      stays the default and the proved mode is opt-in. The mode split
      costs the default 8 Cairo steps per precompile call; the shared
      classes grow to 76,916 (HdPrecompiles) and 72,608
      (HdPrecompilesBls) CASM felts. Conformance: tests/rt/proved runs
      the Bls and Pairing scenarios in the proved mode against revm;
      `cargo test -p hd-cairo --test proved_diff` runs both modes on
      subgroup points, random curve points, points of small order and
      their sums (bls12-381 G1 and G2, bn254 G2) and on map inputs, and
      checks equal outputs and [r] q = O as ark computes it (try:
      `hyperdrive prove`, `hyperdrive test tests/rt/proved`)
- [x] M8n proofs, default precompile mode fully proved (2026-12-07): the
      group orders are computed, not counted with Frobenius theory.
      EcCount.lean: a point (x, y) has code 2 enc(x) + [y the larger
      root], injective, so a curve over Fq has at most 2q + 1 points; a
      coset lemma turns that bound into generation by one point
      (`gen1`) or two independent points (`gen2`); orders follow from
      prime factorizations (`order_of_cert`, Pocklington certificates
      in GroupPrimes.lean) and scalar multiplications in Jacobian
      coordinates that the kernel runs (`smulJ`, `decide +kernel`).
      BlsE2Order.lean: E2(Fp2) is spanned by P1 (x = 2, order N / 299)
      and P2 (order 299), so `orderE2` (h2 r kills E2) and `psiFrob`
      (psi^2 + (|x| - 1) psi + p = 0) are theorems, and
      `clearG2_heff`, `mapG2_some` and `mapG2Heff_eq_mapG2` have no
      hypothesis. SubgroupOrder.lean: psi(q) = [x] q exactly when
      [r] q = O (`BlsG2.psi_eig`, integer certificates), g2_xmul never
      fails on order-r points, so bls12-381 `in_g2` is true exactly when
      [r] q = O (`G2SubBls.inG2_iff`). BnE2Order.lean: the bn254 twist is
      cyclic of order r (2p - r), so `in_subgroup` is true exactly when
      [r] q = O (`G2SubBn.inSubgroup_iff`). G1Order.lean: phi^2 + phi +
      1 = 0, the order-r points of G1 are the multiples of the
      generator, so `in_g1` is true exactly when [r] p = O
      (`G1Bls.inG1_iff`). G2Smul.lean: g2_smul (GLS, transcribed 1:1)
      is [s] q for every q with [r] q = O and every s
      (`BlsG2.g2Smul_eq`). The proved mode stays as an option; the
      proofs no longer need it (try: `hyperdrive prove`)
- [x] M8o proofs, the last precompile scalar multiplications and KZG
      (2026-12-07): G1Smul.lean: bls12-381 `g1_smul` (G1MSM, KZG; 4-bit
      windows, `nibbles` over the u128 halves, the g1_mul fallback;
      transcribed 1:1) is [s mod r] p for every point of the curve
      (`G1Bls.g1Smul_mod`, `nibbles_spec`); the MSM loop bodies sum
      s_i p_i over accepted records (`G1Bls.msm_fold`,
      `BlsG2.msm_fold`); MAP_FP_TO_G1's clearing (g1_xmul plus the point)
      is [h_eff] of the isogeny's point (`G1Bls.mapG1_some`). KzgEval.lean:
      the constants g1_gen, g2_gen and tau_g2 from their u384 limbs, with
      [r] G2 = [r] [tau]G2 = O by kernel computation (`gG2_r`, `gTau_r`);
      the decompression (`decompress_none`, `decompress_some`, `big_rep`:
      the y with the flag's sign, none when x^3 + 4 is not a square);
      pmy = C - [y] G1, xmz = [tau]G2 - [z] G2 (`pmy_eq`, `xmz_eq`); and
      `accepts_iff`: kzg accepts exactly when the product of the textbook
      Miller values over (C - [y] G1, -G2) and (W, [tau - z] G2), to
      (p^12 - 1)/r, is 1, given that the Miller loop's circuits and the
      Fp12 inverse succeed (the remaining hypothesis of `bls_check` and
      `bn_check`, tested). docs/guide.md lists every precompile entry
      point with its theorems and remaining gap. `hyperdrive prove`: 82 s wall clock on this machine (443 theorems; 23 min when the machine was swapping)
      (try: `hyperdrive prove`)
- [x] M8p the bls12-381 pairing checks without hypotheses (2026-12-08):
      BlsMillerOk.lean: the Miller driver succeeds and keeps an invariant
      when its steps do (`miller_spec`); on pairs with y_P != 0 and Q of
      order r on the twist, the loop's point is [k] Q with k <= |x| < r, so
      every tangent and chord is defined (`cairoMillerOf_ok`).
      F12Norm.lean: the Fp12 inverse gate's argument (the norm to Fp) is
      nonzero for f != 0 when N(xi) is neither a square nor a cube
      (`inv12Arg_ne`). BlsEasyOk.lean: the loop's value is a unit, so
      `easy` succeeds; PAIRING_CHECK and KZG are their pairing equations
      with no hypothesis (`bls_check_valid`, `accepts_valid`). The bn254
      loop (NAF digits, Frobenius lines) is still tested, not proved.
      (try: `hyperdrive prove`)
- [x] M8q the bn254 pairing check without hypotheses (2026-12-08):
      BnMillerOk.lean: the bn254 Miller driver succeeds and keeps an
      invariant when its steps do (`miller_spec`: NAF digits of 6u + 2,
      digit -1 as T - Q, then the two Frobenius lines). On pairs with
      y_P != 0 and Q of order r on the twist, the loop's point is [k] Q
      with 1 <= k < 2^70 < r (prefixes checked by the kernel, `kRun`), so
      every tangent and chord with +-Q is defined; pi(Q) = psi(Q) =
      [p mod r] Q, and the chords through [6u + 2] Q and pi(Q), then
      [6u + 2 + p] Q and -pi^2(Q), are defined (`frob_step`,
      `cairoMiller_spec`). The loop's value is a unit and N(9 + u) = 82 is
      neither a square nor a cube mod p, so `easy` succeeds
      (`cairoMillerOf_easy`). ECPAIRING is EIP-197's pairing equation with
      no hypothesis (`bn_check_valid`; `bn_check_curve` for P on
      y^2 = x^3 + 3, where y != 0 as -3 is not a cube mod p).
      `hyperdrive prove`: 7 min 21 s wall clock on this machine (450
      theorems) (try: `hyperdrive prove`)
- [x] M9 deployable and cheaper: `hyperdrive bench` prices every call in
      Starknet L2 gas and checks class sizes; every example and the
      OpenZeppelin ERC20, ERC721, ERC1155, ERC4626, Governor, Timelock and
      VestingWallet contracts fit Starknet's class size limit (precompile
      classes, boxed frame, class splitting; try:
      `hyperdrive bench examples/Token.scenario`). An ERC20 transfer costs
      2.45M L2 gas, from 12.4M (target 2.5M; native Cairo 528k): table
      shifts, chunk-wise keccak input and memory copies, one felt per
      storage word, and a per-frame keccak cache.
- [x] M10 performant in general (agreed 2026-12-06):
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
      compiled with different modes never shares storage. Done (M10b, see
      "Storage slot hashing"; try: `hyperdrive check tests/rt/SlotRaw.sol`
      for the HD0125 note, `hyperdrive bench examples/Token.scenario`
      for the cost: ERC20 transfer 2.44M -> 1.70M L2 gas, no Keccak
      syscalls left in Token, HyperToken or HyperNFT calls);
      (c) range analysis: provably small values (addresses, bools,
      lengths, counters) in felt arithmetic instead of u256;
      (d) solc's scratch space and free memory pointer (0x00-0x7f) in
      locals instead of the memory dictionary.
      Open for discussion: msg.sender registry lookup and value-token cost.
      Status 2026-12-06 (c, d partly): constant folding, memory
      forwarding of the free memory pointer and scratch words (memory
      itself and `msize` unchanged), halts as panics, native conditions
      and felt-arithmetic memory windows (§3). Measured against 56db701
      with `hyperdrive bench`: Token transfer 10,129 -> 8,669 steps
      (code L2 gas 1,140k -> 978k), Token unsplit 97,952 -> 75,808 CASM
      felts (fits without splitting). Not done: felt252 range
      specialization proper, and solc's scratch words as locals (forwarding
      removes the reads but keeps the writes).
      Status 2026-12-06 (later): slot hashes of known words, dead scratch
      stores, unrolled Poseidon, a per-frame caller cache, the keccak cache
      in the memory dictionary, shared-closure split packing and fewer
      inlined runtime copies (§3). Measured with `hyperdrive bench`
      (target scenario: examples/Token.scenario calls), L2 gas: Token
      transfer 1,551k -> 1,198k (7,046 -> 3,792 steps), approve 1,139k ->
      734k, transferFrom 2,161k -> 1,373k, balanceOf 418k -> 323k. Unsplit
      CASM felts with the typed ABI: Token 69,336, HyperToken 74,120,
      HyperNFT 81,411 (one class; 89,557 before). Governor (OZ Gov.sol)
      builds in 4 classes (9 before).
      (e) precompile L2 gas. Done 2026-12-06 (try: `hyperdrive bench
      examples/Bls.scenario examples/Pairing.scenario`): bls12-381 with
      Scott's endomorphism subgroup checks, GLS (G2) and 4-bit windows
      (G1) for MSM, one multi-pair Miller loop with lines scaled by 1/y_P,
      Karatsuba Fp6/Fp12 products, complex squaring, Granger-Scott and
      Karabina cyclotomic squarings; bn254 with the same plus a NAF Miller
      loop, El Housni-Guillevic-Piellard G2 checks, width-3 windows for
      f^x and circuit ecMul; ecrecover and P256VERIFY by Straus' method on
      the builtins (syscalls only on exceptional steps); modexp on the
      builtins; blake2f without a dictionary; ripemd160 with tabled
      rotations. Suite total (`hyperdrive bench examples tests/oz bench`)
      3,674M -> 1,759M L2 gas (calls present before: 3,676M -> 1,580M; the
      rest are new edge-case calls, 4 of them P256 keys equal to +-G that
      take the syscall path). Per scenario: Bls 1,698M -> 635M, Pairing
      701M -> 349M, Crypto 695M -> 151M (+77M new calls), P256 178M -> 53M
      (+102M new calls), HyperToken 37.6M -> 27.4M. Classes:
      HdPrecompiles 75,198, HdPrecompilesBls 71,526 CASM felts.
- [x] DX: `hyperdrive init`, Foundry tests on Cairo with forge-std
      cheatcodes and forge-style reports (steps and L2 gas per test,
      `--compare` against forge), `doctor` that says what is missing and
      times the fetch, `completions`, `--json`, exit codes, NO_COLOR;
      docs/guide.md, docs/costs.md, docs/diagnostics.md
      (try: `hyperdrive init demo && cd demo && hyperdrive test`)
- [x] M11 a first-class Starknet citizen: typed Starknet ABI from solc's
      ABI (views, typed constructor, structs, strings, arrays, overloads),
      split classes included; one-command deployment with network setup,
      `call` and `invoke` with decoded results, events and reverts.
      The codec is the shared class HdAbi (16,266 CASM felts, declared
      once per network); a contract carries only its wrappers. Measured
      main class CASM felts, untyped -> typed: Counter 19,153 -> 20,153,
      Token 77,747 -> 80,455 and HyperToken 78,948 -> 81,438 (both still
      one class), HyperNFT unsplit 86,543 -> 89,557 (4 classes either
      way), Governor unsplit 157,992 -> 163,320 (9 classes either way).
      A typed ERC20 transfer on devnet costs 4,002,880 L2 gas against
      2,223,360 through `__evm_call` (registry lookup, library calls into
      HdAbi and back into `__evm_call`, codec).
      Typed cost (2026-12-06): static signatures encode and decode in the
      class (`__hd_fast`, rt::abi::fast_calldata/fast_decode) and run the
      dispatcher directly; HdAbi's class hash is embedded at build time
      (no registry lookup or storage cache). Devnet ERC20 transfer: typed
      2,162,880 L2 gas against 1,903,360 through `__evm_call`. `bench`
      prints typed L2 per call (runner, Token): transfer 2,695k -> 1,442k
      (raw 1,200k), approve 2,231k -> 977k (736k), transferFrom 3,158k ->
      1,831k (1,375k), balanceOf 1,735k -> 555k (325k); the rest over raw
      is the encoding and the registry `alias_of` call per address
      argument. Dynamic signatures (string, bytes, T[], bytesN < 32) keep
      HdAbi. Typed results, reverts and events are checked equal to
      `__evm_call` on every optimized `hyperdrive test` call
      (tests/rt/TypedAbi.scenario covers small and wide signed ints, fixed
      arrays, structs, addresses, bytesN, dynamic types and reverts).
      Classes: Counter 20,713, Token 69,653, HyperToken 74,489, HyperNFT
      81,752 CASM felts (each one class), Governor 4 classes
      (try: `starknet-devnet --seed 0 &` then
      `hyperdrive deploy examples/Counter.sol --args 5 --account devnet`,
      `hyperdrive invoke examples/Counter.sol "increment()" --account devnet`;
      `cargo test -p hyperdrive --test devnet -- --ignored`)
- [x] M11b address mode (2026-12-06): `[addresses]` in hyperdrive.toml.
      Default: accounts are their low 160 bits and claims are ignored for
      every account address; the transaction's account is `msg.sender`
      and `tx.origin` with no registry call; other callers and typed
      address arguments use registry `contract_alias_of`. Opt-in
      `ethereum_accounts = true` keeps claimed Ethereum addresses. HD0104
      (info) at `ecrecover` in contracts that read `msg.sender`.
      Proof: Registry.lean `resolve_accounts_mode`; assumption
      A-TX-ACCOUNT. Measured (`hyperdrive bench`, L2 gas raw / typed,
      before -> after): Token transfer 1,200k / 1,442k -> 1,009k / 1,254k,
      approve 736k / 977k -> 545k / 790k, transferFrom 1,375k / 1,831k ->
      1,184k / 1,648k, balanceOf 325k / 555k -> 325k / 559k; HyperToken
      transfer 953k / 1,194k -> 761k / 1,007k, approve 789k / 1,030k ->
      597k / 843k, transferFrom 1,156k / 1,612k -> 964k / 1,429k, mint
      909k / 1,144k -> 718k / 957k; HyperNFT mint 3,049k / 4,669k ->
      2,826k / 4,453k, approve 807k / 1,042k -> 616k / 855k, transferFrom
      1,862k / 2,312k -> 1,671k / 2,129k, safeTransferFrom 2,040k /
      2,489k -> 1,817k / 2,275k. Classes: Token 69,611, HyperToken 74,450,
      HyperNFT 81,713 CASM felts (each one class), Governor 4 classes.
      (try: `hyperdrive test tests/rt/Who.scenario tests/rt/eth`)
- [x] M11c `contract_aliases = "starknet"` (opt-in, 2026-12-06): a
      contract is the low 160 bits of its Starknet address; with claims
      off no Starknet address needs a registry call to become 160 bits.
      Registry `register_with` (STARKNET_ALIASES bit) and `by_low`;
      Registry.lean `register_with_ok`, `resolve_starknet_mode`;
      assumption A-LOW160; HD0169 for EVM address preimages. The runner
      creates revm contracts at the Starknet side's addresses
      (tests/rt/starknet: Factory, Clones, Who). Measured (`hyperdrive
      bench`, L2 gas, default mode -> this mode): raw ERC20 calls are
      unchanged (the transaction's account is already free and raw
      calldata carries 160-bit addresses); HyperNFT raw mint 2,826k ->
      2,862k and safeTransferFrom 1,817k -> 1,853k (they call the
      receiver, an account; resolving it now misses by_alias and reads
      by_low as well); typed: Token transfer 1,254k
      -> 1,059k, approve 790k -> 595k, transferFrom 1,648k -> 1,258k,
      balanceOf 559k -> 364k; HyperToken transfer 1,007k -> 812k,
      transferFrom 1,429k -> 1,038k; HyperNFT transferFrom 2,129k ->
      1,739k, safeTransferFrom 2,275k -> 1,921k, mint 4,453k -> 4,294k.
      Classes: Token 69,194, HyperToken 74,120, HyperNFT 81,383 CASM felts
      (one class each), Governor 4 classes.
      (try: `hyperdrive test tests/rt/starknet`)
- [ ] M12 publish: verified equivalents of Ethereum contracts (agreed
      2026-12-06).
      (a) Compile survey: the ~30 most used solc 0.8.x mainnet contracts,
      sources from Sourcify, `check` and `build` each, failures grouped by
      cause; the harness and contract list are kept so the survey can rerun.
      Done 2026-12-06 (try: `uv run scripts/survey/survey.py run`, results
      in scripts/survey/results/README.md): 34 contracts; `check` runs
      with the deployed solc for 32; 28 build, 17 fit Starknet's class
      limit as built, 21 with the pinned solc or without the typed ABI.
      Causes: 11 do not split because the dispatcher reads
      `calldataload(_x)` with `let _x := 0` (split.rs), 4 have one
      function or the main class over the limit, Seaport needs blockhash
      in the lowering, Lido's solc 0.8.9 crashes in IR codegen.
      Grown to 50 the same day (16 added: aggregators, bridges, oracles,
      account abstraction, LSTs, vaults, NFTs, governance, infra; reasons
      in the survey tables of registry/catalog.toml, formerly scripts/survey/contracts.toml): 38 build and fit. After the dispatcher is
      recognised by value, the split's main and part capacities are
      separate and blockhash lowers, what is left: 6 have one external
      function over the limit with the code it reaches (Universal Router
      1.2 and 2 execute, Balancer addLiquidity/removeLiquidity, v4
      PositionManager unlockCallback, UniswapX executeWithCallback,
      Seaport; the next step is a split inside a function), 3 use
      prevrandao or extcodecopy (blocked by design), 3 fail in the
      deployed solc. `survey.py smoke` runs `hyperdrive diff` on 20 of
      them: all identical to revm.
      (b) `hyperdrive verify <eth address> <starknet address>`: Sourcify
      match of the Ethereum bytecode, then a reproducible hyperdrive build
      whose class hashes must equal the deployed ones (inputs: source, solc
      version and settings, hyperdrive version, hyperdrive.toml).
      Done 2026-12-06 (try: `hyperdrive verify
      0x000000000004444c5dc75cB358380D2e3dE08A90`): Sourcify v2 sources laid
      out as a project (exact solc, remappings, evmVersion), check + build,
      class hashes (main, parts, HdAbi) compared with
      starknet_getClassHashAt; `--json`; without `--starknet` it prints the
      expected hashes. Same hashes from two directories with the cache off.
      Builds with `--build-solc` (solc < 0.8.13 has no IR modifiers) are
      verdict `built`, never a verification, and are never attested.
      (c) Attestation registry on Starknet only: (chain, Ethereum address,
      code hash, class hashes, hyperdrive version, config hash, attester).
      A backend is the first attester; anyone running `verify` can add one.
      ZK proofs of the build are a later, stronger attestation kind, after a
      spike measures their cost.
      Done 2026-12-06: registry/cairo/attestations.cairo (anyone attests;
      the owner features and revokes; events on every write; lists by
      Ethereum and Starknet address), `hyperdrive verify --attest`,
      `hyperdrive attestations deploy|show|feature|revoke`, and `hdreg`
      (catalog, sync, deploy, attest, site, status, publish). Try on a
      devnet: `hdreg registry --network devnet --account devnet`, then
      `hdreg deploy uniswap-v4-pool-manager ...` and `hdreg attest ...`.
      Catalog grown to the 50 survey contracts (2026-12-06): the survey
      reads registry/catalog.toml (`[contract.survey]` tables) and the
      scenarios in registry/scenarios/, so there is one list. Catalog
      `args`/`init` take `$deployer` and `$<slug>` (another catalog
      contract, deployed first); `undeployable` marks builds whose
      constructor needs contracts the registry lacks. `hyperdrive deploy`
      declares and registers the contracts a constructor creates (`new
      Child()`), sends `--init` in the deployment's transaction, and
      `--dry-run --json` prints the fee steps; `hdreg plan` sums them per
      contract. Try on a devnet (registry/README.md): `hdreg deploy --all
      --network http://127.0.0.1:5090/rpc --account devnet`: 38 of 50
      build, 34 deploy and answer a view call, 4 are marked undeployable.
      Remaining survey contracts (2026-12-07): Aave v3 Pool builds with
      its five linked libraries as their own classes (10 classes; its
      scenario matches revm; deployed on a devnet, mintToTreasury runs
      PoolLogic by library call); Odos Router v2 and Safe4337Module build
      with their deployed solc from IR-only output; Lido's queue builds
      with solc 0.8.17 (0.8.9 to 0.8.16 crash in IR codegen); Across,
      Multicall3 and CreateX build with HD0142/HD0155 acknowledged. The
      ENS set (registry, fallback registry, ReverseRegistrar,
      BaseRegistrar, price oracle, NameWrapper) is in the catalog, with
      `setup` calls handing addr.reverse to the ReverseRegistrar; the
      controller deploys. sUSDS deploys on a devnet against UsdsJoin
      (0.8.21) whose Vat is the Ethereum address with no contract (Maker's
      Vat is 0.5.12); both are `not_launched` (Sky's tokens), so they are
      not deployed on public networks. Still not deployable: sDAI (DaiJoin, Vat, Pot, Dai are all
      solc 0.5.12, before solc's via-IR pipeline), Lido's queue (wstETH
      0.6.12, stETH 0.4.24) and Comet (AssetList's constructor is 97,570
      CASM felts; constructors are not split).
      (d) Explorer site on a subdomain of mempoolsurfer.com, for developers
      bringing a protocol over and for users judging a deployment: clean,
      simple, beautiful. Per contract: source, both addresses, the `check`
      report, the certificate's assumptions, differential test results,
      gas next to the EVM, the reproduce command. Same code, not same
      state: the Starknet deployment starts empty.
      Next: find popular new Ethereum contracts automatically and deploy
      their equivalents on Starknet.
- [x] M13 governance by STRK holders, demoed on a devnet fork of Sepolia
      (2026-12-08; registry/governance/README.md). vSTRK (the STRK
      locking contract, 0x035c332b...d492, OZ Cairo ERC20Votes) keys its
      checkpoints by block timestamp: measured read-only on Sepolia, a
      checkpoint's key equals the timestamp of the block that wrote it
      (key 1707314165 = block 31262), a block-number timepoint reads 0, a
      future timestamp reverts "Votes: future Lookup"; vSTRK has no
      `clock`. VSTRKVotes reads vSTRK through a native link with an
      adapter (IVSTRK) and adds `clock() = block.timestamp`,
      `CLOCK_MODE() = "mode=timestamp"`. HyperGovernor (OZ 5.1.0 Governor,
      Settings, CountingSimple, Votes, VotesQuorumFraction,
      TimelockControl; split into 3 classes), GovTimelock
      (TimelockController) and TokenStreams (cancellable streams, spec in
      the contract) build unmodified. Governance.scenario: three proposals
      through propose, vote, queue, execute against a mock votes token,
      identical to revm (73 calls, 86 slots, optimized and unoptimized);
      scenarios gained `warp <timestamp>`. `diff` now maps Poseidon slots
      per contract (a keccak-slot contract sharing an EVM slot with a
      Poseidon-slot contract was read at the wrong key and reported as a
      mismatch; tests/rt/SlotMapPerContract.sol). Fork test
      (crates/hyperdrive/tests/fork_governance.rs): two accounts lock 300
      and 100 STRK with `lock_and_delegate`; Morpho Blue and the
      PoolManager move to the timelock; Morpho `enableLltv(91.5%)` and a
      0.001 STRK/s stream from the timelock pass and execute; the
      recipient withdraws STRK. 27 transactions, 22.13 STRK at devnet
      prices. Limitation: a read-only call has no transaction account, so
      VSTRKVotes' `getVotes(account)` reads 0 off-chain (votes are read
      correctly inside `propose` and `castVote`). registry/governance/
      sepolia.sh (dry run by default) estimates 388.86 STRK on Sepolia for
      the steps it can simulate, 99.7% of it class declarations; not run
      with --send.
      Site (2026-12-11): /governance/ is a top-level page (nav item; the
      old /apps/governance/ redirects with its hash route) with live
      numbers (vSTRK supply, quorum, proposals, contracts owned by the
      timelock, treasury STRK), a data-driven "What governance controls"
      table (owner() reads of GOVERNED and every deployed contract with
      owner()), treasury and protocol fees; a governance band on the home
      page; a "Governed by STRK holders" badge on governed contract pages.
      `npm run test:gov` (registry/site/js).
      Fees to governance (2026-12-11; registry/governance/README.md,
      "Fees and ownership"): an inventory of every Sepolia deployment's
      fee source, rate setter, recipient and controller (chain reads);
      registry/governance/handover-sepolia.sh (dry run by default,
      idempotent) moves what the deployer owned (MetaMorpho recipients and
      ownership, the ENS controller, registrars and roots, LayerZero,
      Stargate, Chainlink) to the GovTimelock, and one proposal on the
      current governor sets Morpho Blue's fee recipient and the
      PoolManager's protocol fee controller to the timelock, accepts the
      two-step owners and sets voting delay 1 day, voting period 5 days,
      timelock delay 2 days (in place: GovernorSettings and updateDelay, no
      new governor). Rates stay 0; `--rates` and `--collect` are the
      proposals that turn them on and collect. Catalog `after` lines make
      the timelock the fee recipient from the first deployment on a new
      network. On a devnet fork of Sepolia: phase 1 (14 transactions)
      0.0236 STRK, the proposal with locks and votes 0.3308 STRK (738 s
      wall time on the governor's 60 + 300 + 60 s), ENS withdraw 0.0036;
      473.35 STRK of ENS rent reached the timelock. Kept by the deployer:
      HdRegistry admin (no transfer function), the attestations owner
      (native Cairo), tUSD and its faucet (test token, no fee).
- [x] M14 minimal proxy clones (2026-12-11): `create`/`create2` of OpenZeppelin
      Clones' and Solady LibClone's minimal proxy init code (plain, PUSH0,
      with immutable args; see Calls) deploys the shared class HdClone at
      the EVM's address, and calls to it run the implementation's code on
      the clone's storage. tests/rt/clones/Clones.scenario (the released
      OZ 5.3.0 and 4.4.0 Clones and Solady v0.1.27 LibClone, unchanged):
      58 calls, identical to revm, optimized and unoptimized. Aerodrome's
      Pool and PoolFactory (Base, Sourcify sources, unchanged; catalog
      candidates): createPool, mint, swap and burn on the clone identical
      to revm (19 calls, 61 slots), and on a local starknet-devnet:
      createPool's pool runs class HdClone at the address cast computes
      with the EVM's CREATE2 formula, then a mint and a swap give the
      revm results. extcode* of a non-clone contract costs about 20 more
      Cairo steps (`hyperdrive diff`, 10 reads: extcodesize 2794 to 3019,
      extcodehash 2587 to 2781) plus a get_class_hash_at and a registry
      call. Extended the same day to the other minimal proxies (see
      Calls): 0xSplits v2, wighawag ClonesWithImmutableArgs, EIP-3448,
      the ERC-6551 account and Solady's ERC-1967 proxy, by one matcher
      (init form x runtime form). tests/rt/clones/Proxies.scenario (the
      libraries' own code, vendored unchanged): 40 calls identical to
      revm, optimized and unoptimized. 0xSplits v2 (monorepo 23e9ef6, OZ
      4.9.5, Solady 0.0.156, unchanged; catalog candidates): revm diff of
      deploy, createSplitDeterministic, a plain transfer, distribute and
      the warehouse balances identical (8 calls, 7 slots); on a local
      starknet-devnet the split runs class HdClone at the address `cast
      create2` computes from its 113-byte init code, a plain STRK transfer
      to it emits ReceiveETH(1000) with no delegatecall, and distribute
      credits 599 and 399 in the warehouse. The local runner now also
      counts events of contracts created inside a typed-entry run.
      `hyperdrive verify` of the factories HD0173 blocked before (chain
      1): 0xSplits PullSplitFactory 0x80f1...E017, Coinbase Smart Wallet
      factory 0x0BA5...428a, Light Account factory 0x0000...BC24, Euler
      EVK GenericFactory 0x29a5...CC8e, EulerSwap v2 factory
      0xD052...DF5F and the ERC-6551 registry 0x0000...5758 build; Ajna
      ERC20PoolFactory 0x6146...C625 builds with HD0151 acknowledged
      (block.timestamp in its libraries, unrelated to clones).
      Clones.lean: 18 theorems (see Calls).
- [ ] M15 stored creation code and Pendle v2: code-data contracts and
      `[create] stored` (see Calls, "Stored creation code"). A build records
      a stored code with its libraries linked, also when the built contract
      does not link them. `hyperdrive test registry/pendle/Pendle.scenario`:
      55 calls, 522 slots identical to revm, optimized and unoptimized,
      `slots = "keccak"`. registry/pendle/devnet.sh on a fork of Sepolia:
      deploys, trades and redeems. Live on Sepolia since 2026-12-15 with a
      market and its first liquidity, owned by the GovTimelock
      (registry/pendle/README.md). Open: swaps on Sepolia; the two YT swaps
      exceed devnet's block capacity.
