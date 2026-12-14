# Proofs

`hyperdrive prove` builds the Lean 4 proof in `proofs/` and checks that each
of its 491 listed theorems uses no `sorry` and only Lean's standard axioms
(`propext`, `Quot.sound`, `Classical.choice`). It prints each theorem with
a one-line reading. With a contract, `hyperdrive prove <file.sol>` writes
`out/<Name>/CERTIFICATE.md`: the theorems, the hypotheses on the
environment and the assumptions that contract relies on.

```sh
hyperdrive prove
hyperdrive prove examples/Token.sol
```

The summary is in the guide:
[What is proved, tested and trusted](guide.md#what-is-proved-tested-and-trusted).

## Proved

- The lowering: every execution of a Yul statement, function or program is
  matched by its Cairo lowering, for any meaning of the builtins.
- The runtime's 256-bit word arithmetic equals the Yellow Paper's
  definitions.
- Memory: `mload`, `mstore`, `mstore8` and the byte copies behind
  `calldatacopy`, `returndatacopy`, `codecopy` and `mcopy` read and write
  exactly the EVM's bytes.
- keccak256 hashes exactly the memory bytes; storage behaves as the EVM's
  word map (assuming Poseidon is collision resistant).
- Calldata, returndata, revert data and event data cross a Starknet call
  unchanged; call frames, rollback, CREATE and CREATE2 addresses and nonces
  behave as on the EVM.
- Known raw init code (a shim outside the lowering): Seaport 1.6's TLOAD
  probe init code 0x6002601e613d5c3d52f3 returns the runtime code 0x3d5c,
  which with TLOAD stops with no output and changes nothing (and without
  TLOAD halts exceptionally), and `create` recognises exactly those 10
  bytes. That the shared class HdTloadProbe does what the runtime code does
  is tested against revm (tests/rt/tload), not proved.
- Minimal proxies (a shim outside the lowering): the init codes of
  OpenZeppelin Clones, Solady LibClone (plain, PUSH0, with immutable args,
  ERC-1967), 0xSplits v2, wighawag ClonesWithImmutableArgs, EIP-3448 and
  the ERC-6551 registry return their runtime code (the ERC-1967 one also
  stores the implementation in the slot), and each runtime makes exactly
  one call, a DELEGATECALL of the implementation with the calldata
  followed by its suffix, then returns or reverts with its return data;
  0xSplits' runtime emits its receive event on empty calldata. `create`
  accepts exactly those init codes and HdClone's record matches what the
  runtime does (`clone_of_sound`, `clone_of_complete`). That the shared
  class HdClone does what the runtime code does is tested against revm
  (tests/rt/clones), not proved.
- **Stored creation code** (StoredCode.lean): Balancer v2's CodeDeployer
  init code returns the bytes after it; `clone_of` with that form is sound
  and still accepts every proxy form above; `stored_of` matches exactly the
  recorded creation codes followed by any bytes, assuming keccak256 has no
  collision between them (A-KECCAK). That HdClone and the deployed class do
  what the EVM does is checked by test (tests/rt/splitcode), not proved.
- Splitting a contract into classes and outlining functions keep
  behaviour: each call reaches the class that serves its selector and has
  the unsplit contract's outcome (including that every dispatcher switch
  the build recognises, through variables, constants and one-line
  functions, computes the selector), and an outlined function gets and gives
  back the whole frame (assuming the Starknet OS runs a library call in the
  caller's context and returns its result or panic data unchanged).
- Linked libraries: replacing `linkersymbol` by the library's address
  keeps every execution; the generated table finds each library's class
  (the build fails if two library addresses collide); and a delegatecall
  to a library has the EVM DELEGATECALL outcome of its code run in the
  caller's context (assuming no contract alias equals a library address).
- The passes before the lowering, as whole program transformations:
  child-offset propagation (`new Child` recognised when solc binds the
  child's code offset to a variable; assuming `dataoffset` of a name is a
  constant), constant folding (with its evaluator equal to the Yellow Paper), the
  condition shortcuts of the lowering, the analysis that lets functions
  which cannot halt successfully drop `Result`, memory forwarding and dead
  scratch store elimination, and all of them composed with the lowering.
  Their fixed-point loops (halts, write summaries, scratch summaries) are
  proved to finish within their round bounds and to return what the Rust
  loops return. Each pass runs only when its input passes a
  well-formedness check (Yul scoping, no function named like a builtin,
  the free pointer setup), proved to imply what the pass needs; the build
  fails when solc's Yul does not pass it.
  The builtin properties the passes rely on (folded builtins are pure,
  which builtins halt successfully, memory laws, which bytes a builtin
  reads and writes) are proved from the runtime transcriptions; they stay
  assumed for builtins without a transcription, for keccak256's input
  model, and for mload's out-of-gas halt at offsets of 2^31 or more.

- The typed ABI: the codec (HdAbi) and the static fast path write exactly
  solc's ABI encoding of the arguments and read results back into their
  Serde felts, for every supported type; both paths agree.
- Value transfers (with failure and rollback; value goes only to a
  contract or a known account, else fails with nothing moved), the
  environment and call
  builtins, and the precompile routing; modexp, blake2f, ripemd160 and
  ecAdd equal their EIPs (the bn254 p and r are proved prime), and
  ecrecover, sha256, P256VERIFY, ecMul, ecPairing, KZG point evaluation
  and the BLS12-381 precompiles check and encode their inputs and outputs
  as the EIPs say.
- The modular-arithmetic circuits (transcribed gate by gate from
  rt/pairing.cairo, rt/bls.cairo and rt/precompile.cairo): for bn254 and
  bls12-381, the Fp12 product, conjugation and Frobenius are the tower
  field's operations, the G1 doubling and addition circuits are the
  chord-tangent rules and keep points on the curve, and each Miller
  doubling and addition step is the tangent or chord rule on the twist
  times the line through the point and keeps the point on the twist (a
  ring identity over Fp2, checked by a reflective commutative-ring
  normalizer, proofs/Hyperdrive/Ring.lean); the ecdsa circuits behind ecrecover
  and P256VERIFY are chains of chord and tangent steps that keep points on
  the curve. The base fields of bn254, bls12-381, secp256k1 and secp256r1
  are proved prime.
- The final exponentiations (transcribed 1:1: the Fp12 inverse,
  Granger-Scott and Karabina cyclotomic squarings, the sliding-window
  exp_x; differentially tested against the Cairo on 20 seeded cases,
  each of 7 mutated transcriptions detected:
  `cargo test -p hd-cairo --test final_diff`) compute f^((p^12 - 1)/r)
  for bn254, and its cube for bls12-381,
  so each result is 1 exactly when f^((p^12 - 1)/r) is. The bls12-381
  hash-to-curve maps are RFC 9380's: simplified SWU over Fp and Fp2, the
  11- and 3-isogenies (onto the curve and the twist), the square roots,
  psi and the endomorphism checks. The bls12-381 G2 operations (g2_add,
  g2_neg, the [|x|] chain, g2_mul, psi) are the group law of the twist,
  and map_g2's cofactor clearing is RFC 9380's h(psi)
  (`BlsG2.clearG2_poly`), which is [h_eff] Q (`clearG2_heff`). psi's
  Frobenius relation and the twist's group order, which that step
  needs, are proved by kernel-checked certificates (`BlsG2.psiFrob`,
  `BlsG2.orderE2`): E2(Fp2) is spanned by two points of known order and
  has at most 2 p^2 + 1 points.
- The default subgroup checks are true exactly when [r] q = O, the
  definition: bls12-381 `in_g1` (`G1Bls.inG1_iff`) and `in_g2`
  (`G2SubBls.inG2_iff`), bn254 `in_subgroup` (`G2SubBn.inSubgroup_iff`).
  They are the endomorphism tests of Scott and El
  Housni-Guillevic-Piellard (`G2SubBls.inG2_spec`,
  `G2SubBn.inSubgroup_spec`), proved equivalent to order r here.
  G2MSM's scalar multiplication (GLS, using psi(q) = [x] q) is [s] q on
  G2 (`BlsG2.g2Smul_eq`).
- The proved mode (`[precompiles] proved_g2 = true`) computes the
  definitions directly: its subgroup checks are true exactly when
  [r] q = O (`G1Bls.inG1R_iff`, `G2SubBls.inG2R_iff`,
  `G2SubBn.inSubgroupR_iff`; g1_add and g2_add are the group law and
  the double-and-add loop is [s] q), and its MAP_FP2_TO_G2 is [h_eff]
  of the isogeny's point, RFC 9380's clear_cofactor
  (`BlsG2.mapG2Heff_some`), the same point as the default's
  (`BlsG2.mapG2Heff_eq_mapG2`).
- The Miller loops (transcribed 1:1, and differentially tested against
  the Cairo: `cargo test -p hd-cairo --test pairing_diff`): after the
  final exponentiation the Cairo value equals the product of the
  textbook Miller functions (bn254: Aranha et al. Algorithm 1 over the
  NAF of 6u + 2 with the two Frobenius lines; bls12-381: f_{|x|,Q}(P)),
  so `final_exp(miller(pairs)) = 1` is EIP-197's and EIP-2537's pairing
  check (`MillerFinal.bn_check`, `bls_check`).
- The bls12-381 Miller loop and Fp12 inverse never fail on valid inputs:
  for pairs with y_P != 0 and Q on the twist with [r] Q = O, every
  tangent and chord the loop computes is defined (the loop's point is
  [k] Q for k <= |x| < r, so it is never O, never 2-torsion and never
  +-Q for 1 < k; `BlsMillerOk.cairoMillerOf_ok`), and its value is a
  unit of Fp12 (lines have w^3 coefficient 1). The inverse gate's
  argument is the norm of f to Fp, nonzero for f != 0 because N(xi) = 2
  is neither a square nor a cube mod p (`F12Norm.inv12Arg_ne`). So
  PAIRING_CHECK and KZG are their pairing equations with no hypothesis
  (`BlsEasyOk.bls_check_valid`, `BlsEasyOk.accepts_valid`).
- The bn254 Miller loop and Fp12 inverse never fail on valid inputs: for
  pairs with P on y^2 = x^3 + 3 (so y_P != 0: -3 is not a cube mod p,
  `BnMillerOk.y_ne`) and Q on the twist with [r] Q = O, the loop's point
  over the NAF digits of 6u + 2 is [k] Q with 1 <= k < 2^70 < r, so every
  tangent, chord with Q and chord with -Q is defined; the two Frobenius
  lines meet [6u + 2] Q, pi(Q) = [p mod r] Q and -pi^2(Q), which are never
  equal or opposite (kernel-checked; `BnMillerOk.cairoMiller_spec`). The
  value is a unit of Fp12, and N(xi) = N(9 + u) = 82 is neither a square
  nor a cube mod p, so `easy`'s inverse succeeds. ECPAIRING is its pairing
  equation with no hypothesis (`BnMillerOk.bn_check_valid`,
  `BnMillerOk.bn_check_curve`).
- Scalar multiplication: the affine group law is associative on every
  nonsingular curve (`EcGroup.assoc`), so ecMul's window loop returns
  (s mod r) P, and the ecdsa Straus loop of ecrecover and P256VERIFY
  returns u1 G + u2 Q, whenever their circuits succeed (both transcribed
  1:1; the constant tables j G match the Cairo,
  `cargo test -p hd-cairo --test ecdsa_gtable`, and are checked by the
  kernel). The group law's closure and commutativity are proved.
- Exceptional steps: for a point of prime order r, ecMul's loop never
  doubles a point with y = 0 or adds two points with the same x
  (`EcScalar.Bn.g1smul_total`: (s mod r) P with no condition on the
  circuits). The ecdsa Straus loops can meet such a step (Q = G,
  u1 = u2 = 1); ecrecover and P256VERIFY then use the secp256k1/r1
  syscalls, so their point is u1 G + u2 Q for every input
  (`EcStraus.k1_sel`, `r1_sel`).
- Outlining's frame invariants hold for the memory, calldata, code,
  returndata, keccak256 and halt builtins (the other builtins are
  assumed to keep them: A-OUTLINE-RT).
- Outlining's frame invariants hold for all 91 builtins the lowering
  accepts, transcribed from the runtime with Starknet left arbitrary
  (A-OUTLINE-RT is now only that the transcriptions match the runtime,
  which is differentially checked).

## Cairo printer

The Cairo printer is proved: the printed surface code runs
as its Cairo-Core statement, ending in the same world state with Yul
variables in their mangled names (`Surface.print_ok`), and mangling is
injective and avoids Cairo keywords and runtime names
(`Surface.text_injective`, `text_not_reserved`, `fn_not_reserved`). That
the Cairo compiler runs the printed text as its surface code is trusted
(below).

## Transcriptions

Transcribed and differentially checked: the Lean lowering and printer print
random Yul programs to the same text as the Rust compiler; the Lean word,
memory, keccak, storage, call boundary, alias registry and create models
agree with the Cairo runtime (and a deployed registry) on random and edge
inputs
(`cargo test -p hd-lower --test lean_diff`, `cargo test -p hd-cairo --test lean_diff`).

## Tested, trusted and assumed

Tested against revm, not proved: every example and the OpenZeppelin
tests. The sha256 and secp256k1/r1 operations are Starknet syscalls
(trusted).

Trusted: solc, the Yul parser, the Cairo compiler (that it runs the printed
Cairo as the proof's model of it says), the Sierra-to-CASM compiler and the
Starknet OS.

Assumed, per contract: the mapped behaviours and acknowledged divergences
listed in its certificate.

## Precompiles

Per precompile (default mode; the proved mode, `[precompiles] proved_g2
= true`, swaps the subgroup checks for `G1Bls.inG1R_iff`,
`G2SubBls.inG2R_iff`, `G2SubBn.inSubgroupR_iff` and MAP_FP2_TO_G2 for
`BlsG2.mapG2Heff_some`). The routing to each routine is
`Wrappers.route_eq`. The theorems are about the Lean transcriptions of
the Cairo routines (written 1:1; the circuits are generated and checked
fresh by `cargo test -p hd-cairo --test circuits_lean`). Where a row
lists several theorems they cover the routine's steps in order; only
ecAdd, modexp, blake2f and ripemd160 are stated as one theorem from
input bytes to output bytes.

| Address | Precompile | Theorems | Remaining gap |
|---|---|---|---|
| 0x01 | ECRECOVER | `Wrappers.ecrecover_guard`, `Wrappers.u1_eq`, `EcStraus.k1_mul2_eq`, `EcStraus.k1_gt_eq`, `EcStraus.k1_sel`, `Wrappers.eth_address_eq` | trusted: the secp256k1 syscalls (R from r and v; the fallback on an exceptional step), corelib `u256_inv_mod` and `u256_mul_mod_n`, the keccak syscall |
| 0x02 | SHA256 | `Wrappers.sha256_out` | trusted: the sha256 syscall (the compression function) |
| 0x03 | RIPEMD160 | `Ripemd.ripemd160_eq` | none |
| 0x04 | IDENTITY | `Wrappers.identity_eq` | none |
| 0x05 | MODEXP | `Modexp.modexp_eq` | moduli above 32 bytes are not supported (the call fails); length words and offsets must fit 32 bits |
| 0x06 | ECADD | `Bn254.ecAdd_eq`, `Bn254.point_eq` | none |
| 0x07 | ECMUL | `Guards.ecMul_eq`, `Guards.nibbles_eq`, `Guards.schedule_eq`, `EcScalar.Bn.g1smul_total` | none |
| 0x08 | ECPAIRING | `Guards.Pairing.pairing_eq`, `G2SubBn.inSubgroup_iff`, `MillerFinal.bn_check`, `BnMillerOk.cairoMiller_spec`, `BnMillerOk.bn_check_valid`, `BnMillerOk.bn_check_curve` | none |
| 0x09 | BLAKE2F | `Blake2f.blake2f_eq` | none |
| 0x0a | KZG point evaluation | `Guards.Kzg.kzg_pre_eq`, `Guards.Kzg.compressed_eq`, `KzgProof.decompress_none`, `KzgProof.decompress_some`, `KzgProof.big_rep`, `G1Bls.inG1_iff`, `G1Bls.g1Smul_eq`, `BlsG2.g2Smul_eq`, `KzgProof.gG2_r`, `KzgProof.pmy_eq`, `KzgProof.xmz_eq`, `KzgProof.accepts_iff`, `BlsEasyOk.accepts_valid`, `Guards.Kzg.kzg_out` | trusted: the sha256 syscall |
| 0x0b | G1ADD | `Guards.Bls.read_fp_eq`, `BlsTower.g1_curve_eq`, `G1Bls.g1Add_eq`, `Guards.Bls.push_fp_eq` | none |
| 0x0c | G1MSM | `Guards.Bls.records_eq`, `G1Bls.inG1_iff`, `G1Bls.g1Smul_eq`, `G1Bls.msm_fold` | none |
| 0x0d | G2ADD | `Guards.Bls.read_fp_eq`, `BlsTower.g2_curve_eq`, `BlsG2.g2Add_eq` | none |
| 0x0e | G2MSM | `Guards.Bls.records_eq`, `G2SubBls.inG2_iff`, `BlsG2.g2Smul_eq`, `BlsG2.msm_fold` | none |
| 0x0f | PAIRING_CHECK | `Guards.Bls.records_eq`, `G1Bls.inG1_iff`, `G2SubBls.inG2_iff`, `MillerFinal.bls_check`, `BlsMillerOk.cairoMillerOf_ok`, `BlsEasyOk.bls_check_valid` | none |
| 0x10 | MAP_FP_TO_G1 | `BlsMapDriver.mapSwu1_spec`, `BlsMapDriver.mapIso1_spec`, `G1Bls.mapG1_some` | none |
| 0x11 | MAP_FP2_TO_G2 | `BlsMapDriver.mapSwu2_spec`, `BlsMapDriver.mapIso2_spec`, `BlsG2.mapG2_some`, `BlsG2.mapG2Heff_eq_mapG2` | none |
| 0x100 | P256VERIFY | `Wrappers.p256_guard`, `EcStraus.r1_mul2_eq`, `EcStraus.r1_gt_eq`, `EcStraus.r1_sel` | trusted: the secp256r1 syscalls (Q's curve check; the fallback), corelib `u256_inv_mod` and `u256_mul_mod_n` |

Every scalar multiplication the precompiles use is proved: `g1_smul`
of ecMul (`EcScalar.Bn.g1smul_total`), bls12-381 `g1_smul`
(`G1Bls.g1Smul_mod`), `g2_smul` (`BlsG2.g2Smul_eq`), `g1_mul`, `g2_mul`
and `g2_mul_wide` (`ProvedMode.mul_eq`, `mulWide_eq`), the [|x|] chains
`g1_xmul`, `g2_xmul` and `g2_xmul_any` (`G1Bls.g1Xmul_spec`,
`BlsG2.g2Xmul_spec`, `BlsG2.g2XmulAny_eq`), bn254 `g2_xmul` and `g2_mul`
(`G2SubBn.g2Xmul_spec`, `G2SubBn.g2Mul_eq`), and the ecdsa Straus loops
(`EcStraus.k1_mul2_eq`, `r1_mul2_eq`).
