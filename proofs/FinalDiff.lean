import Hyperdrive.Precompiles.FinalComp

/-!
# `finaldiff`: run the final exponentiation transcriptions on concrete inputs

The differential check of BnFinal.lean and BlsFinal.lean against the Cairo
`final_exp` (and bls12-381's `cyc_pow`) of `runtime/rt/pairing.cairo` and
`runtime/rt/bls.cairo` (`crates/hd-cairo/tests/final_diff.rs`).
`finaldiff <seed> [mutant]` prints line 1: the number of cases; line 2:
records (decimal felts):

`[tag, k, f^12, r^12, id]`

tag 0: bn254 `final_exp f`; tag 1: bls12-381 `final_exp f`; tag 2:
bls12-381 `cyc_pow(f, k)` (k is 0 for tags 0 and 1). Each field element is
four 96-bit limbs (u384, least significant first); f is the input and r
the Lean result, the twelve Fp coordinates of the Fp12 value, c0.a first.

The Lean results come from `BnFinal.compFinal`, `BlsFinal.compFinal` and
`BlsFinal.cycPowC` (FinalComp.lean): `comp_sound` makes a returned value
the transcription's `finalExp` (with `easy`'s inverse gate nonzero), and
`cycPowC_eq` makes `cycPowC` the transcription's `cycPow`. The inputs are
1 and random Fp12 values; the `cyc_pow` cases also take values with
c1 = c2 = c5 = 0, where the compressed squarings keep g3 = 0 and the
decompression fails, so the Granger-Scott fallback runs.

With a mutant name the program prints a deliberately wrong copy's results
(`Mut`) instead; the Rust test checks that each one disagrees with the
Cairo VM on some case.
-/

open Hyperdrive.PrecompileProof
open Circuit FinalComp

namespace FinalDiff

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

def randF12 {n : Nat} [NeZero n] (s : Nat) : F12 (Fin n) × Nat := Id.run do
  let mut s := s
  let mut v : Array (Fin n) := #[]
  for _ in [0:12] do
    let (x, s') := rand s
    s := s'
    v := v.push (Fin.ofNat n x)
  let c := fun i => (⟨v[2 * i]!, v[2 * i + 1]!⟩ : F2 (Fin n))
  return (⟨c 0, c 1, c 2, c 3, c 4, c 5⟩, s)

/-- c1 = c2 = c5 = 0: `cyc_pow`'s decompression fails for every k > 1. -/
def degenerate {n : Nat} [NeZero n] (f : F12 (Fin n)) : F12 (Fin n) :=
  ⟨f.c0, ⟨0, 0⟩, ⟨0, 0⟩, f.c3, f.c4, ⟨0, 0⟩⟩

/-! ## Mutants: deliberately wrong copies of the transcription -/

inductive Mut
  | bnWindow    -- bn254 `x_windows`: the second window (5, 3) read as (5, 1)
  | bnHard      -- bn254 hard part: y2 with one Frobenius instead of two
  | bnEasy      -- bn254 `easy`: one Frobenius instead of two
  | blsSeg      -- bls12-381 `xsegs`: the segment (9, true) without its product
  | blsHard     -- bls12-381 hard part: t0 without the factor f in f^3
  | blsKdec     -- bls12-381 `kdec`: the inverse off by one
  | blsFallback -- bls12-381 `cyc_pow` fallback: k - 1 squarings
  deriving BEq

def Mut.ofName : String → Option Mut
  | "bnWindow" => some .bnWindow | "bnHard" => some .bnHard | "bnEasy" => some .bnEasy
  | "blsSeg" => some .blsSeg | "blsHard" => some .blsHard | "blsKdec" => some .blsKdec
  | "blsFallback" => some .blsFallback
  | _ => none

section Bn

open Circuits.Bn254 BnRef BnFinal

def bnExpXM (m : Mut) (f : F12 Fp) : F12 Fp :=
  let ws := if m == .bnWindow then xWindows.set 1 (5, 1) else xWindows
  let f2 := (cyc1 f).out
  let f3 := (mul12 f f2).out
  let f5 := (mul12 f3 f2).out
  let table := [f, f3, f5, (mul12 f5 f2).out]
  ws.foldl (fun r w => (mul12 (loop4 w.1 r) (table.getD w.2 f)).out) f

def bnHardM (m : Mut) (f : F12 Fp) : F12 Fp :=
  let fx := bnExpXM m f
  let fx2 := bnExpXM m fx
  let fx3 := bnExpXM m fx2
  let fp := (frob12 f).out
  let fp2 := (frob12 fp).out
  let fp3 := (frob12 fp2).out
  let y0 := (mul12 (mul12 fp fp2).out fp3).out
  let y1 := (Circuits.Bn254.conj12 f).out
  let y2 := if m == .bnHard then (frob12 fx2).out else (frob12 (frob12 fx2).out).out
  let y3 := (Circuits.Bn254.conj12 (frob12 fx).out).out
  let y4 := (Circuits.Bn254.conj12 (mul12 fx (frob12 fx2).out).out).out
  let y5 := (Circuits.Bn254.conj12 fx2).out
  let y6 := (Circuits.Bn254.conj12 (mul12 fx3 (frob12 fx3).out).out).out
  let t0 := (mul12 (mul12 (cyc1 y6).out y4).out y5).out
  let t1 := (mul12 (mul12 y3 y5).out t0).out
  let t0 := (mul12 t0 y2).out
  let t1 := (cyc1 (mul12 (cyc1 t1).out t0).out).out
  let t0 := (mul12 t1 y1).out
  let t1 := (mul12 t1 y0).out
  (mul12 (cyc1 t0).out t1).out

def bnFinalM (m : Mut) (f : F12 Fp) : Option (F12 Fp) :=
  let a := inv12ArgC xi f
  if a = 0 then none else
  let i := Miller.invC a
  let e := if m == .bnEasy then
      let g := Ref.mul12 xi (Ref.conj12 f) (inv12W xi i f)
      Ref.mul12 xi (Ref.frob12 gamma g) g
    else easyW xi gamma i f
  some (bnHardM m e)

/-- The transcription (`compFinal`) or a mutant. -/
def bnFinal (m : Option Mut) (f : F12 Fp) : Option (F12 Fp) :=
  match m with
  | none => compFinal f
  | some m => bnFinalM m f

end Bn

section Bls

open Circuits.Bls BlsRef BlsFinal

def cycPowM (m : Mut) (r : F12 Fp) (k : Nat) : F12 Fp :=
  if k = 1 then (cyc1 r).out else
  let g := kloop4 k ⟨r.c2, r.c4, r.c1, r.c5⟩
  let a := F12Ring.kdecArg g
  if a = 0 then loop1 (if m == .blsFallback then k - 1 else k) r
  else kdecW xi (if m == .blsKdec then Miller.invC a + 1 else Miller.invC a) g

def blsExpXM (m : Mut) (f : F12 Fp) : F12 Fp :=
  let ss := if m == .blsSeg then xsegs.set 3 (9, false) else xsegs
  let r := ss.foldl (fun r s => let r := cycPowM m r s.1; if s.2 then (mul12 r f).out else r) f
  (Circuits.Bls.conj12 r).out

def blsHardM (m : Mut) (f : F12 Fp) : F12 Fp :=
  let fx := blsExpXM m f
  let t3 := (mul12 (mul12 (blsExpXM m fx) (cyc1 (Circuits.Bls.conj12 fx).out).out).out f).out
  let t2 := blsExpXM m t3
  let t1 := (mul12 (blsExpXM m t2) (Circuits.Bls.conj12 t3).out).out
  let t0 := if m == .blsHard then (mul12 (blsExpXM m t1) (cyc1 f).out).out
    else (mul12 (blsExpXM m t1) (mul12 (cyc1 f).out f).out).out
  (mul12 (mul12 t0 (frob12 t1).out).out
    (mul12 (frob12 (frob12 t2).out).out (frob12 (frob12 (frob12 t3).out).out).out).out).out

def blsFinal (m : Option Mut) (f : F12 Fp) : Option (F12 Fp) :=
  match m with
  | none => compFinal f
  | some m =>
    let a := inv12ArgC xi f
    if a = 0 then none else some (blsHardM m (easyW xi gamma (Miller.invC a) f))

/-- The transcription (`cycPowC`, = `cycPow`) or a mutant. -/
def blsCycPow (m : Option Mut) (r : F12 Fp) (k : Nat) : F12 Fp :=
  match m with
  | none => cycPowC r k
  | some m => cycPowM m r k

end Bls

/-- Random final_exp inputs per curve. -/
def nFinal : Nat := 6

def records (m : Option Mut) (seed : Nat) : Except String (Nat × List Nat) := do
  let mut out : List Nat := []
  let mut id := 0
  let mut s := seed
  let rec' := fun (tag k : Nat) (f r : List Nat) (id : Nat) =>
    [tag, k] ++ f.flatMap limbs ++ r.flatMap limbs ++ [id]
  -- bn254 final_exp
  let mut bnIn : List (F12 Circuits.Bn254.Fp) := [Tower.F12.one]
  for _ in [0:nFinal] do
    let (f, s') := randF12 s
    s := s'
    bnIn := bnIn ++ [f]
  for f in bnIn do
    let some r := bnFinal m f | throw s!"bn254 case {id}: easy's inverse gate meets zero"
    out := out ++ rec' 0 0 (f12vals f) (f12vals r) id
    id := id + 1
  -- bls12-381 final_exp
  let mut blsIn : List (F12 Circuits.Bls.Fp) := [Tower.F12.one]
  for _ in [0:nFinal] do
    let (f, s') := randF12 s
    s := s'
    blsIn := blsIn ++ [f]
  for f in blsIn do
    let some r := blsFinal m f | throw s!"bls12-381 case {id}: easy's inverse gate meets zero"
    out := out ++ rec' 1 0 (f12vals f) (f12vals r) id
    id := id + 1
  -- bls12-381 cyc_pow: both paths
  let (f, s') := randF12 (n := blsP) s
  s := s'
  let (g, _) := randF12 (n := blsP) s
  let cases : List (F12 Circuits.Bls.Fp × Nat) :=
    [(f, 1), (f, 2), (f, 9), (f, 32), (degenerate g, 2), (degenerate g, 5)]
  for (r, k) in cases do
    out := out ++ rec' 2 k (f12vals r) (f12vals (blsCycPow m r k)) id
    id := id + 1
  return (id, out)

end FinalDiff

def main (args : List String) : IO UInt32 := do
  let (seed, mname) := match args with
    | [s] => (s.toNat!, none)
    | [s, m] => (s.toNat!, some m)
    | _ => (1, none)
  let m := mname.bind FinalDiff.Mut.ofName
  if mname.isSome && m.isNone then
    IO.eprintln s!"finaldiff: unknown mutant {mname}"
    return 2
  match FinalDiff.records m seed with
  | .ok (n, data) =>
    IO.println s!"{n}"
    IO.println (" ".intercalate (data.map toString))
    return 0
  | .error e =>
    IO.eprintln e
    return 1
