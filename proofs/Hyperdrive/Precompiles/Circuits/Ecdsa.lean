import Hyperdrive.Precompiles.Circuit

/-!
# The circuits of `runtime/rt/precompile.cairo`, transcribed

Generated from the Cairo source by crates/hd-cairo/tests/circuits_lean.rs
(`HD_BLESS=1 cargo test -p hd-cairo --test circuits_lean` rewrites this
file; the test fails when it is stale). One `def` per circuit function:
inputs in `.next` order, gates in order, `ok` the condition under which
`eval` succeeds (no inverse gate meets zero). 10 circuits.
-/

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Hyperdrive.PrecompileProof.Circuits.Ecdsa
open Hyperdrive.PrecompileProof.Circuit

noncomputable section

/-- `fn k1_modulus()`: the circuits' modulus is `k1P`. -/
theorem k1_modulus_eq : u384N 0xfffffffffffffffefffffc2f 0xffffffffffffffffffffffff 0xffffffffffffffff 0x0 = k1P := by decide

abbrev K1 := Fin k1P

/-- `fn r1_modulus()`: the circuits' modulus is `r1P`. -/
theorem r1_modulus_eq : u384N 0xffffffffffffffffffffffff 0x0 0xffffffff00000001 0x0 = r1P := by decide

abbrev R1 := Fin r1P

/-- `fn k1_dbl(t: Pt) -> Option<Pt>` -/
def k1_dbl (t : (Pt K1)) : Circ ((Pt K1)) :=
  let in0 : K1 := t.x
  let in1 : K1 := t.y
  let g0 := in0 * in0
  let g1 := g0 + g0
  let g2 := g1 + g0
  let g3 := in1 + in1
  let g4 := inv g3
  let g5 := g2 * g4
  let g6 := g5 * g5
  let g7 := g6 - in0
  let g8 := g7 - in0
  let g9 := in0 - g8
  let g10 := g5 * g9
  let g11 := g10 - in1
  let o0 := g8
  let o1 := g11
  ⟨g3 ≠ 0, ⟨o0, o1⟩⟩

/-- `fn k1_add(t: Pt, p: Pt) -> Option<Pt>` -/
def k1_add (t : (Pt K1)) (p : (Pt K1)) : Circ ((Pt K1)) :=
  let in0 : K1 := t.x
  let in1 : K1 := t.y
  let in2 : K1 := p.x
  let in3 : K1 := p.y
  let g0 := in3 - in1
  let g1 := in2 - in0
  let g2 := inv g1
  let g3 := g0 * g2
  let g4 := g3 * g3
  let g5 := g4 - in0
  let g6 := g5 - in2
  let g7 := in0 - g6
  let g8 := g3 * g7
  let g9 := g8 - in1
  let o0 := g6
  let o1 := g9
  ⟨g1 ≠ 0, ⟨o0, o1⟩⟩

/-- `fn k1_dbl4(t: Pt) -> Option<Pt>` -/
def k1_dbl4 (t : (Pt K1)) : Circ ((Pt K1)) :=
  let in0 : K1 := t.x
  let in1 : K1 := t.y
  let g0 := in0 * in0
  let g1 := g0 + g0
  let g2 := g1 + g0
  let g3 := in1 + in1
  let g4 := inv g3
  let g5 := g2 * g4
  let g6 := g5 * g5
  let g7 := g6 - in0
  let g8 := g7 - in0
  let g9 := in0 - g8
  let g10 := g5 * g9
  let g11 := g10 - in1
  let g12 := g8 * g8
  let g13 := g12 + g12
  let g14 := g13 + g12
  let g15 := g11 + g11
  let g16 := inv g15
  let g17 := g14 * g16
  let g18 := g17 * g17
  let g19 := g18 - g8
  let g20 := g19 - g8
  let g21 := g8 - g20
  let g22 := g17 * g21
  let g23 := g22 - g11
  let g24 := g20 * g20
  let g25 := g24 + g24
  let g26 := g25 + g24
  let g27 := g23 + g23
  let g28 := inv g27
  let g29 := g26 * g28
  let g30 := g29 * g29
  let g31 := g30 - g20
  let g32 := g31 - g20
  let g33 := g20 - g32
  let g34 := g29 * g33
  let g35 := g34 - g23
  let g36 := g32 * g32
  let g37 := g36 + g36
  let g38 := g37 + g36
  let g39 := g35 + g35
  let g40 := inv g39
  let g41 := g38 * g40
  let g42 := g41 * g41
  let g43 := g42 - g32
  let g44 := g43 - g32
  let g45 := g32 - g44
  let g46 := g41 * g45
  let g47 := g46 - g35
  let o0 := g44
  let o1 := g47
  ⟨g3 ≠ 0 ∧ g15 ≠ 0 ∧ g27 ≠ 0 ∧ g39 ≠ 0, ⟨o0, o1⟩⟩

/-- `fn k1_dbl4_add(t: Pt, p: Pt) -> Option<Pt>` -/
def k1_dbl4_add (t : (Pt K1)) (p : (Pt K1)) : Circ ((Pt K1)) :=
  let in0 : K1 := t.x
  let in1 : K1 := t.y
  let in2 : K1 := p.x
  let in3 : K1 := p.y
  let g0 := in0 * in0
  let g1 := g0 + g0
  let g2 := g1 + g0
  let g3 := in1 + in1
  let g4 := inv g3
  let g5 := g2 * g4
  let g6 := g5 * g5
  let g7 := g6 - in0
  let g8 := g7 - in0
  let g9 := in0 - g8
  let g10 := g5 * g9
  let g11 := g10 - in1
  let g12 := g8 * g8
  let g13 := g12 + g12
  let g14 := g13 + g12
  let g15 := g11 + g11
  let g16 := inv g15
  let g17 := g14 * g16
  let g18 := g17 * g17
  let g19 := g18 - g8
  let g20 := g19 - g8
  let g21 := g8 - g20
  let g22 := g17 * g21
  let g23 := g22 - g11
  let g24 := g20 * g20
  let g25 := g24 + g24
  let g26 := g25 + g24
  let g27 := g23 + g23
  let g28 := inv g27
  let g29 := g26 * g28
  let g30 := g29 * g29
  let g31 := g30 - g20
  let g32 := g31 - g20
  let g33 := g20 - g32
  let g34 := g29 * g33
  let g35 := g34 - g23
  let g36 := g32 * g32
  let g37 := g36 + g36
  let g38 := g37 + g36
  let g39 := g35 + g35
  let g40 := inv g39
  let g41 := g38 * g40
  let g42 := g41 * g41
  let g43 := g42 - g32
  let g44 := g43 - g32
  let g45 := g32 - g44
  let g46 := g41 * g45
  let g47 := g46 - g35
  let g48 := in3 - g47
  let g49 := in2 - g44
  let g50 := inv g49
  let g51 := g48 * g50
  let g52 := g51 * g51
  let g53 := g52 - g44
  let g54 := g53 - in2
  let g55 := g44 - g54
  let g56 := g51 * g55
  let g57 := g56 - g47
  let o0 := g54
  let o1 := g57
  ⟨g3 ≠ 0 ∧ g15 ≠ 0 ∧ g27 ≠ 0 ∧ g39 ≠ 0 ∧ g49 ≠ 0, ⟨o0, o1⟩⟩

/-- `fn k1_dbl4_add2(t: Pt, p: Pt, q: Pt) -> Option<Pt>` -/
def k1_dbl4_add2 (t : (Pt K1)) (p : (Pt K1)) (q : (Pt K1)) : Circ ((Pt K1)) :=
  let in0 : K1 := t.x
  let in1 : K1 := t.y
  let in2 : K1 := p.x
  let in3 : K1 := p.y
  let in4 : K1 := q.x
  let in5 : K1 := q.y
  let g0 := in0 * in0
  let g1 := g0 + g0
  let g2 := g1 + g0
  let g3 := in1 + in1
  let g4 := inv g3
  let g5 := g2 * g4
  let g6 := g5 * g5
  let g7 := g6 - in0
  let g8 := g7 - in0
  let g9 := in0 - g8
  let g10 := g5 * g9
  let g11 := g10 - in1
  let g12 := g8 * g8
  let g13 := g12 + g12
  let g14 := g13 + g12
  let g15 := g11 + g11
  let g16 := inv g15
  let g17 := g14 * g16
  let g18 := g17 * g17
  let g19 := g18 - g8
  let g20 := g19 - g8
  let g21 := g8 - g20
  let g22 := g17 * g21
  let g23 := g22 - g11
  let g24 := g20 * g20
  let g25 := g24 + g24
  let g26 := g25 + g24
  let g27 := g23 + g23
  let g28 := inv g27
  let g29 := g26 * g28
  let g30 := g29 * g29
  let g31 := g30 - g20
  let g32 := g31 - g20
  let g33 := g20 - g32
  let g34 := g29 * g33
  let g35 := g34 - g23
  let g36 := g32 * g32
  let g37 := g36 + g36
  let g38 := g37 + g36
  let g39 := g35 + g35
  let g40 := inv g39
  let g41 := g38 * g40
  let g42 := g41 * g41
  let g43 := g42 - g32
  let g44 := g43 - g32
  let g45 := g32 - g44
  let g46 := g41 * g45
  let g47 := g46 - g35
  let g48 := in3 - g47
  let g49 := in2 - g44
  let g50 := inv g49
  let g51 := g48 * g50
  let g52 := g51 * g51
  let g53 := g52 - g44
  let g54 := g53 - in2
  let g55 := g44 - g54
  let g56 := g51 * g55
  let g57 := g56 - g47
  let g58 := in5 - g57
  let g59 := in4 - g54
  let g60 := inv g59
  let g61 := g58 * g60
  let g62 := g61 * g61
  let g63 := g62 - g54
  let g64 := g63 - in4
  let g65 := g54 - g64
  let g66 := g61 * g65
  let g67 := g66 - g57
  let o0 := g64
  let o1 := g67
  ⟨g3 ≠ 0 ∧ g15 ≠ 0 ∧ g27 ≠ 0 ∧ g39 ≠ 0 ∧ g49 ≠ 0 ∧ g59 ≠ 0, ⟨o0, o1⟩⟩

/-- `fn r1_dbl(t: Pt) -> Option<Pt>` -/
def r1_dbl (t : (Pt R1)) : Circ ((Pt R1)) :=
  let in0 : R1 := t.x
  let in1 : R1 := t.y
  let in2 : R1 := cst 0xffffffff00000001000000000000000000000000fffffffffffffffffffffffc
  let g0 := in0 * in0
  let g1 := g0 + g0
  let g2 := g1 + g0
  let g3 := g2 + in2
  let g4 := in1 + in1
  let g5 := inv g4
  let g6 := g3 * g5
  let g7 := g6 * g6
  let g8 := g7 - in0
  let g9 := g8 - in0
  let g10 := in0 - g9
  let g11 := g6 * g10
  let g12 := g11 - in1
  let o0 := g9
  let o1 := g12
  ⟨g4 ≠ 0, ⟨o0, o1⟩⟩

/-- `fn r1_add(t: Pt, p: Pt) -> Option<Pt>` -/
def r1_add (t : (Pt R1)) (p : (Pt R1)) : Circ ((Pt R1)) :=
  let in0 : R1 := t.x
  let in1 : R1 := t.y
  let in2 : R1 := p.x
  let in3 : R1 := p.y
  let g0 := in3 - in1
  let g1 := in2 - in0
  let g2 := inv g1
  let g3 := g0 * g2
  let g4 := g3 * g3
  let g5 := g4 - in0
  let g6 := g5 - in2
  let g7 := in0 - g6
  let g8 := g3 * g7
  let g9 := g8 - in1
  let o0 := g6
  let o1 := g9
  ⟨g1 ≠ 0, ⟨o0, o1⟩⟩

/-- `fn r1_dbl4(t: Pt) -> Option<Pt>` -/
def r1_dbl4 (t : (Pt R1)) : Circ ((Pt R1)) :=
  let in0 : R1 := t.x
  let in1 : R1 := t.y
  let in2 : R1 := cst 0xffffffff00000001000000000000000000000000fffffffffffffffffffffffc
  let g0 := in0 * in0
  let g1 := g0 + g0
  let g2 := g1 + g0
  let g3 := g2 + in2
  let g4 := in1 + in1
  let g5 := inv g4
  let g6 := g3 * g5
  let g7 := g6 * g6
  let g8 := g7 - in0
  let g9 := g8 - in0
  let g10 := in0 - g9
  let g11 := g6 * g10
  let g12 := g11 - in1
  let g13 := g9 * g9
  let g14 := g13 + g13
  let g15 := g14 + g13
  let g16 := g15 + in2
  let g17 := g12 + g12
  let g18 := inv g17
  let g19 := g16 * g18
  let g20 := g19 * g19
  let g21 := g20 - g9
  let g22 := g21 - g9
  let g23 := g9 - g22
  let g24 := g19 * g23
  let g25 := g24 - g12
  let g26 := g22 * g22
  let g27 := g26 + g26
  let g28 := g27 + g26
  let g29 := g28 + in2
  let g30 := g25 + g25
  let g31 := inv g30
  let g32 := g29 * g31
  let g33 := g32 * g32
  let g34 := g33 - g22
  let g35 := g34 - g22
  let g36 := g22 - g35
  let g37 := g32 * g36
  let g38 := g37 - g25
  let g39 := g35 * g35
  let g40 := g39 + g39
  let g41 := g40 + g39
  let g42 := g41 + in2
  let g43 := g38 + g38
  let g44 := inv g43
  let g45 := g42 * g44
  let g46 := g45 * g45
  let g47 := g46 - g35
  let g48 := g47 - g35
  let g49 := g35 - g48
  let g50 := g45 * g49
  let g51 := g50 - g38
  let o0 := g48
  let o1 := g51
  ⟨g4 ≠ 0 ∧ g17 ≠ 0 ∧ g30 ≠ 0 ∧ g43 ≠ 0, ⟨o0, o1⟩⟩

/-- `fn r1_dbl4_add(t: Pt, p: Pt) -> Option<Pt>` -/
def r1_dbl4_add (t : (Pt R1)) (p : (Pt R1)) : Circ ((Pt R1)) :=
  let in0 : R1 := t.x
  let in1 : R1 := t.y
  let in2 : R1 := cst 0xffffffff00000001000000000000000000000000fffffffffffffffffffffffc
  let in3 : R1 := p.x
  let in4 : R1 := p.y
  let g0 := in0 * in0
  let g1 := g0 + g0
  let g2 := g1 + g0
  let g3 := g2 + in2
  let g4 := in1 + in1
  let g5 := inv g4
  let g6 := g3 * g5
  let g7 := g6 * g6
  let g8 := g7 - in0
  let g9 := g8 - in0
  let g10 := in0 - g9
  let g11 := g6 * g10
  let g12 := g11 - in1
  let g13 := g9 * g9
  let g14 := g13 + g13
  let g15 := g14 + g13
  let g16 := g15 + in2
  let g17 := g12 + g12
  let g18 := inv g17
  let g19 := g16 * g18
  let g20 := g19 * g19
  let g21 := g20 - g9
  let g22 := g21 - g9
  let g23 := g9 - g22
  let g24 := g19 * g23
  let g25 := g24 - g12
  let g26 := g22 * g22
  let g27 := g26 + g26
  let g28 := g27 + g26
  let g29 := g28 + in2
  let g30 := g25 + g25
  let g31 := inv g30
  let g32 := g29 * g31
  let g33 := g32 * g32
  let g34 := g33 - g22
  let g35 := g34 - g22
  let g36 := g22 - g35
  let g37 := g32 * g36
  let g38 := g37 - g25
  let g39 := g35 * g35
  let g40 := g39 + g39
  let g41 := g40 + g39
  let g42 := g41 + in2
  let g43 := g38 + g38
  let g44 := inv g43
  let g45 := g42 * g44
  let g46 := g45 * g45
  let g47 := g46 - g35
  let g48 := g47 - g35
  let g49 := g35 - g48
  let g50 := g45 * g49
  let g51 := g50 - g38
  let g52 := in4 - g51
  let g53 := in3 - g48
  let g54 := inv g53
  let g55 := g52 * g54
  let g56 := g55 * g55
  let g57 := g56 - g48
  let g58 := g57 - in3
  let g59 := g48 - g58
  let g60 := g55 * g59
  let g61 := g60 - g51
  let o0 := g58
  let o1 := g61
  ⟨g4 ≠ 0 ∧ g17 ≠ 0 ∧ g30 ≠ 0 ∧ g43 ≠ 0 ∧ g53 ≠ 0, ⟨o0, o1⟩⟩

/-- `fn r1_dbl4_add2(t: Pt, p: Pt, q: Pt) -> Option<Pt>` -/
def r1_dbl4_add2 (t : (Pt R1)) (p : (Pt R1)) (q : (Pt R1)) : Circ ((Pt R1)) :=
  let in0 : R1 := t.x
  let in1 : R1 := t.y
  let in2 : R1 := cst 0xffffffff00000001000000000000000000000000fffffffffffffffffffffffc
  let in3 : R1 := p.x
  let in4 : R1 := p.y
  let in5 : R1 := q.x
  let in6 : R1 := q.y
  let g0 := in0 * in0
  let g1 := g0 + g0
  let g2 := g1 + g0
  let g3 := g2 + in2
  let g4 := in1 + in1
  let g5 := inv g4
  let g6 := g3 * g5
  let g7 := g6 * g6
  let g8 := g7 - in0
  let g9 := g8 - in0
  let g10 := in0 - g9
  let g11 := g6 * g10
  let g12 := g11 - in1
  let g13 := g9 * g9
  let g14 := g13 + g13
  let g15 := g14 + g13
  let g16 := g15 + in2
  let g17 := g12 + g12
  let g18 := inv g17
  let g19 := g16 * g18
  let g20 := g19 * g19
  let g21 := g20 - g9
  let g22 := g21 - g9
  let g23 := g9 - g22
  let g24 := g19 * g23
  let g25 := g24 - g12
  let g26 := g22 * g22
  let g27 := g26 + g26
  let g28 := g27 + g26
  let g29 := g28 + in2
  let g30 := g25 + g25
  let g31 := inv g30
  let g32 := g29 * g31
  let g33 := g32 * g32
  let g34 := g33 - g22
  let g35 := g34 - g22
  let g36 := g22 - g35
  let g37 := g32 * g36
  let g38 := g37 - g25
  let g39 := g35 * g35
  let g40 := g39 + g39
  let g41 := g40 + g39
  let g42 := g41 + in2
  let g43 := g38 + g38
  let g44 := inv g43
  let g45 := g42 * g44
  let g46 := g45 * g45
  let g47 := g46 - g35
  let g48 := g47 - g35
  let g49 := g35 - g48
  let g50 := g45 * g49
  let g51 := g50 - g38
  let g52 := in4 - g51
  let g53 := in3 - g48
  let g54 := inv g53
  let g55 := g52 * g54
  let g56 := g55 * g55
  let g57 := g56 - g48
  let g58 := g57 - in3
  let g59 := g48 - g58
  let g60 := g55 * g59
  let g61 := g60 - g51
  let g62 := in6 - g61
  let g63 := in5 - g58
  let g64 := inv g63
  let g65 := g62 * g64
  let g66 := g65 * g65
  let g67 := g66 - g58
  let g68 := g67 - in5
  let g69 := g58 - g68
  let g70 := g65 * g69
  let g71 := g70 - g61
  let o0 := g68
  let o1 := g71
  ⟨g4 ≠ 0 ∧ g17 ≠ 0 ∧ g30 ≠ 0 ∧ g43 ≠ 0 ∧ g53 ≠ 0 ∧ g63 ≠ 0, ⟨o0, o1⟩⟩

end

end Hyperdrive.PrecompileProof.Circuits.Ecdsa
