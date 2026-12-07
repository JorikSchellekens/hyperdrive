import Hyperdrive.Precompiles.BnMiller
import Hyperdrive.Precompiles.BlsMiller

/-!
# `millerdiff`: run the Miller loop transcriptions on concrete inputs

The differential check of BnMiller.lean and BlsMiller.lean against the
Cairo `miller` of `runtime/rt/pairing.cairo` and `runtime/rt/bls.cairo`
(`crates/hd-cairo/tests/pairing_diff.rs`). `millerdiff <seed>` prints
line 1: the number of cases; line 2: records (decimal felts):

`[tag, k, (xp, yp, q.x.a, q.x.b, q.y.a, q.y.b)^k, f^12, id]`

tag 0 is bn254, 1 bls12-381; each field element is four 96-bit limbs
(u384, least significant first); f is the Lean run's result (`compPair`
for each input pair, then `compMiller`): the twelve Fp coordinates of the
Fp12 value, c0.a first. The Cairo side builds the pairs the way `pairing`
does and compares `miller`'s output.

`comp_sound` / `compPair_sound` (BnMiller.lean, BlsMiller.lean): a
computable run that returns a value is the circuits' run, which succeeds.
The inputs are the generators, small multiples of them, and random field
elements (the loop's formulas do not need points on the curve).
-/

open Hyperdrive.PrecompileProof
open Circuit Miller

namespace MillerDiff

/-- A deterministic generator (64-bit LCG). -/
def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- A random value below 2^384 and the next seed. -/
def rand (s : Nat) : Nat × Nat := Id.run do
  let mut s := s
  let mut v := 0
  for _ in [0:6] do
    s := lcg s
    v := v * 2 ^ 64 + s
  return (v, s)

def limbs (v : Nat) : List Nat := [v % 2 ^ 96, v / 2 ^ 96 % 2 ^ 96, v / 2 ^ 192 % 2 ^ 96, v / 2 ^ 288]

def f12vals {n : Nat} (f : F12 (Fin n)) : List Nat :=
  [f.c0, f.c1, f.c2, f.c3, f.c4, f.c5].flatMap (fun c => [c.a.val, c.b.val])

section Curve

variable {n : Nat} [NeZero n]

/-- Affine doubling and addition over Fp and Fp2 with checked inverses
(only to make test points; none if an inverse is missing). -/
def g1dbl (p : Fin n × Fin n) : Option (Fin n × Fin n) :=
  let d := p.2 + p.2
  let i := invC d
  if d * i = 1 then
    let l := 3 * p.1 * p.1 * i
    let x3 := l * l - p.1 - p.1
    some (x3, l * (p.1 - x3) - p.2)
  else none

def g1add (p q : Fin n × Fin n) : Option (Fin n × Fin n) :=
  let d := q.1 - p.1
  let i := invC d
  if d * i = 1 then
    let l := (q.2 - p.2) * i
    let x3 := l * l - p.1 - q.1
    some (x3, l * (p.1 - x3) - p.2)
  else none

def g2dbl (t : G2 (Fin n)) : Option (G2 (Fin n)) :=
  let d := Ref.norm2 (Ref.add t.y t.y)
  let i := invC d
  if d * i = 1 then some (tangentW i t).2 else none

def g2add (t q : G2 (Fin n)) : Option (G2 (Fin n)) :=
  let d := Ref.norm2 (Ref.sub q.x t.x)
  let i := invC d
  if d * i = 1 then some (chordW i t q).2 else none

/-- k p for k = 1, 2, 3. -/
def g1mul (p : Fin n × Fin n) : Nat → Option (Fin n × Fin n)
  | 2 => g1dbl p
  | 3 => do g1add (← g1dbl p) p
  | _ => some p

def g2mul (q : G2 (Fin n)) : Nat → Option (G2 (Fin n))
  | 2 => g2dbl q
  | 3 => do g2add (← g2dbl q) q
  | _ => some q

def g2neg (q : G2 (Fin n)) : G2 (Fin n) := ⟨q.x, Ref.neg q.y⟩

def randG1 (s : Nat) : (Fin n × Fin n) × Nat :=
  let (a, s) := rand s
  let (b, s) := rand s
  ((Fin.ofNat n a, Fin.ofNat n b), s)

def randG2 (s : Nat) : G2 (Fin n) × Nat :=
  let (a, s) := rand s
  let (b, s) := rand s
  let (c, s) := rand s
  let (d, s) := rand s
  (⟨⟨Fin.ofNat n a, Fin.ofNat n b⟩, ⟨Fin.ofNat n c, Fin.ofNat n d⟩⟩, s)

/-- The test inputs: (k_P, k_Q, negate Q) multiples of the generators, and
random pairs. -/
def inputs (g1 : Fin n × Fin n) (g2 : G2 (Fin n)) (seed : Nat) :
    List (List ((Fin n × Fin n) × G2 (Fin n))) := Id.run do
  let gen : List (List (Nat × Nat × Bool)) :=
    [[(1, 1, false)], [(2, 1, false), (1, 2, true)], [(1, 1, false), (3, 2, false), (2, 3, true)]]
  let mut out := []
  for c in gen do
    let ps := c.filterMap (fun (a, b, ng) => do
      let p ← g1mul g1 a
      let q ← g2mul g2 b
      pure (p, if ng then g2neg q else q))
    out := out ++ [ps]
  let mut s := seed
  for k in [1, 2] do
    let mut ps := []
    for _ in [0:k] do
      let (p, s1) := randG1 s
      let (q, s2) := randG2 s1
      s := s2
      ps := ps ++ [(p, q)]
    out := out ++ [ps]
  return out

end Curve

def pairVals {n : Nat} (pq : (Fin n × Fin n) × G2 (Fin n)) : List Nat :=
  [pq.1.1.val, pq.1.2.val, pq.2.x.a.val, pq.2.x.b.val, pq.2.y.a.val, pq.2.y.b.val].flatMap limbs

/-- bn254 G1 and G2 generators (EIP-197). -/
def bnG1 : Fin bnP × Fin bnP := (1, 2)
def bnG2 : G2 (Fin bnP) :=
  ⟨⟨Fin.ofNat _ 10857046999023057135944570762232829481370756359578518086990519993285655852781,
    Fin.ofNat _ 11559732032986387107991004021392285783925812861821192530917403151452391805634⟩,
   ⟨Fin.ofNat _ 8495653923123431417604973247489272438418190587263600148770280649306958101930,
    Fin.ofNat _ 4082367875863433681332203403145435568316851327593401208105741076214120093531⟩⟩

/-- bls12-381 G1 and G2 generators (EIP-2537). -/
def blsG1 : Fin blsP × Fin blsP :=
  (Fin.ofNat _ 0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb,
   Fin.ofNat _ 0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1)
def blsG2 : G2 (Fin blsP) :=
  ⟨⟨Fin.ofNat _ 0x024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8,
    Fin.ofNat _ 0x13e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e⟩,
   ⟨Fin.ofNat _ 0x0ce5d527727d6e118cc9cdc6da2e351aadfd9baa8cbdd3a76d429a695160d12c923ac9cc3baca289e193548608b82801,
    Fin.ofNat _ 0x0606c4a02ea734cc32acd2b02bc28b99cb3e287e85a763af267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be⟩⟩

def bnRun (ps : List ((Fin bnP × Fin bnP) × G2 (Fin bnP))) : Option (F12 (Fin bnP)) := do
  let pairs ← ps.mapM (fun (p, q) => BnMiller.compPair p.1 p.2 q)
  BnMiller.compMiller pairs

def blsRun (ps : List ((Fin blsP × Fin blsP) × G2 (Fin blsP))) : Option (F12 (Fin blsP)) := do
  let pairs ← ps.mapM (fun (p, q) => BlsMiller.compPair ⟨p.1, p.2⟩ q)
  BlsMiller.compMiller pairs

def records (seed : Nat) : Except String (Nat × List Nat) := do
  let mut out : List Nat := []
  let mut id := 0
  for ps in inputs bnG1 bnG2 seed do
    let some f := bnRun ps | throw s!"bn254 case {id}: an inverse is missing"
    out := out ++ [0, ps.length] ++ ps.flatMap pairVals ++ (f12vals f).flatMap limbs ++ [id]
    id := id + 1
  for ps in inputs blsG1 blsG2 seed do
    let some f := blsRun ps | throw s!"bls12-381 case {id}: an inverse is missing"
    out := out ++ [1, ps.length] ++ ps.flatMap pairVals ++ (f12vals f).flatMap limbs ++ [id]
    id := id + 1
  return (id, out)

end MillerDiff

def main (args : List String) : IO UInt32 := do
  let seed := match args with
    | [s] => s.toNat!
    | _ => 1
  match MillerDiff.records seed with
  | .ok (n, data) =>
    IO.println s!"{n}"
    IO.println (" ".intercalate (data.map toString))
    return 0
  | .error e =>
    IO.eprintln e
    return 1
