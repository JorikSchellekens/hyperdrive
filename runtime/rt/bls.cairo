//! bls12-381 precompiles: 0x0a KZG point evaluation (EIP-4844), and the
//! EIP-2537 operations 0x0b G1ADD, 0x0c G1MSM, 0x0d G2ADD, 0x0e G2MSM,
//! 0x0f PAIRING_CHECK, 0x10 MAP_FP_TO_G1, 0x11 MAP_FP2_TO_G2.
//!
//! Encodings: a field element is 64 bytes big-endian whose top 16 bytes are
//! zero and whose value is below p; G1 points are (x, y), G2 points are
//! (x.c0, x.c1, y.c0, y.c1), all zero bytes is the point at infinity; scalars
//! are 32 bytes. Points must be on their curve; MSM and pairing inputs must
//! also be in the order-r subgroup. Malformed input fails the call (None).
//!
//! Fp12 = Fp2[w]/(w^6 - xi), xi = 1 + u; G2 on the M-type twist
//! y^2 = x^3 + 4 xi. The pairing check is the ate Miller loop over |x| with
//! lines scaled by w^3, then the final exponentiation with the hard part
//! raised to 3 (Hayashida et al.), which keeps the check "product == 1"
//! exact. Heavy steps are circuits on the AddMod/MulMod builtins. Generated
//! by scripts/bls/gen.py from scripts/bls/ref.py (checked against py_ecc);
//! tested against revm (examples/Bls.scenario). Do not edit by hand.

use core::circuit::{
    AddInputResultTrait, CircuitElement, CircuitInput, CircuitInputs, CircuitModulus, CircuitOutputsTrait,
    EvalCircuitTrait, circuit_add, circuit_inverse, circuit_mul, circuit_sub, u384,
};

fn modulus() -> CircuitModulus {
    TryInto::<_, CircuitModulus>::try_into([0xb153ffffb9feffffffffaaab, 0x6730d2a0f6b0f6241eabfffe, 0x434bacd764774b84f38512bf, 0x1a0111ea397fe69a4b1ba7b6]).unwrap()
}

fn u384_const(v: u256) -> u384 {
    v.into()
}

fn zero() -> u384 {
    u384 { limb0: 0, limb1: 0, limb2: 0, limb3: 0 }
}

fn one() -> u384 {
    u384 { limb0: 1, limb1: 0, limb2: 0, limb3: 0 }
}

#[derive(Copy, Drop, PartialEq)]
struct F2 {
    a: u384,
    b: u384,
}

#[derive(Copy, Drop, PartialEq)]
struct F12V {
    c0: F2,
    c1: F2,
    c2: F2,
    c3: F2,
    c4: F2,
    c5: F2,
}

/// Fp12 values travel boxed: a call passes one pointer, not 48 felts,
/// which keeps the glue code (and the class) small.
type F12 = Box<F12V>;

/// A point on the twist (affine), boxed like F12.
#[derive(Copy, Drop, PartialEq)]
struct G2V {
    x: F2,
    y: F2,
}

type G2 = Box<G2V>;

fn mk_g2(x: F2, y: F2) -> G2 {
    BoxTrait::new(G2V { x, y })
}

fn f2_zero() -> F2 {
    F2 { a: zero(), b: zero() }
}

fn f12_one() -> F12 {
    let z = f2_zero();
    BoxTrait::new(F12V { c0: F2 { a: one(), b: zero() }, c1: z, c2: z, c3: z, c4: z, c5: z })
}

use super::bytes::{self, Bytes};

const P_HI: u128 = 0x1a0111ea397fe69a4b1ba7b6434bacd7;
const P_LO: u256 = 0x64774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab;
const R: u256 = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001;

#[derive(Copy, Drop, PartialEq)]
struct G1 {
    x: u384,
    y: u384,
}

/// A cyclotomic Fp12 element compressed to (f2, f4, f1, f5) (Karabina).
#[derive(Copy, Drop)]
struct K4V {
    g1: F2,
    g2: F2,
    g3: F2,
    g5: F2,
}

type K4 = Box<K4V>;

#[inline(never)]
fn mul12(f: F12, g: F12) -> F12 {
    core::internal::revoke_ap_tracking();
    let f = f.unbox();
    let g = g.unbox();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let in4 = CircuitElement::<CircuitInput<4>> {};
    let in5 = CircuitElement::<CircuitInput<5>> {};
    let in6 = CircuitElement::<CircuitInput<6>> {};
    let in7 = CircuitElement::<CircuitInput<7>> {};
    let in8 = CircuitElement::<CircuitInput<8>> {};
    let in9 = CircuitElement::<CircuitInput<9>> {};
    let in10 = CircuitElement::<CircuitInput<10>> {};
    let in11 = CircuitElement::<CircuitInput<11>> {};
    let in12 = CircuitElement::<CircuitInput<12>> {};
    let in13 = CircuitElement::<CircuitInput<13>> {};
    let in14 = CircuitElement::<CircuitInput<14>> {};
    let in15 = CircuitElement::<CircuitInput<15>> {};
    let in16 = CircuitElement::<CircuitInput<16>> {};
    let in17 = CircuitElement::<CircuitInput<17>> {};
    let in18 = CircuitElement::<CircuitInput<18>> {};
    let in19 = CircuitElement::<CircuitInput<19>> {};
    let in20 = CircuitElement::<CircuitInput<20>> {};
    let in21 = CircuitElement::<CircuitInput<21>> {};
    let in22 = CircuitElement::<CircuitInput<22>> {};
    let in23 = CircuitElement::<CircuitInput<23>> {};
    let g0 = circuit_mul(in0, in12);
    let g1 = circuit_mul(in1, in13);
    let g2 = circuit_sub(g0, g1);
    let g3 = circuit_mul(in0, in13);
    let g4 = circuit_mul(in1, in12);
    let g5 = circuit_add(g3, g4);
    let g6 = circuit_mul(in4, in16);
    let g7 = circuit_mul(in5, in17);
    let g8 = circuit_sub(g6, g7);
    let g9 = circuit_mul(in4, in17);
    let g10 = circuit_mul(in5, in16);
    let g11 = circuit_add(g9, g10);
    let g12 = circuit_mul(in8, in20);
    let g13 = circuit_mul(in9, in21);
    let g14 = circuit_sub(g12, g13);
    let g15 = circuit_mul(in8, in21);
    let g16 = circuit_mul(in9, in20);
    let g17 = circuit_add(g15, g16);
    let g18 = circuit_add(in4, in8);
    let g19 = circuit_add(in5, in9);
    let g20 = circuit_add(in16, in20);
    let g21 = circuit_add(in17, in21);
    let g22 = circuit_mul(g18, g20);
    let g23 = circuit_mul(g19, g21);
    let g24 = circuit_sub(g22, g23);
    let g25 = circuit_mul(g18, g21);
    let g26 = circuit_mul(g19, g20);
    let g27 = circuit_add(g25, g26);
    let g28 = circuit_sub(g24, g8);
    let g29 = circuit_sub(g27, g11);
    let g30 = circuit_sub(g28, g14);
    let g31 = circuit_sub(g29, g17);
    let g32 = circuit_add(in0, in4);
    let g33 = circuit_add(in1, in5);
    let g34 = circuit_add(in12, in16);
    let g35 = circuit_add(in13, in17);
    let g36 = circuit_mul(g32, g34);
    let g37 = circuit_mul(g33, g35);
    let g38 = circuit_sub(g36, g37);
    let g39 = circuit_mul(g32, g35);
    let g40 = circuit_mul(g33, g34);
    let g41 = circuit_add(g39, g40);
    let g42 = circuit_sub(g38, g2);
    let g43 = circuit_sub(g41, g5);
    let g44 = circuit_sub(g42, g8);
    let g45 = circuit_sub(g43, g11);
    let g46 = circuit_add(in0, in8);
    let g47 = circuit_add(in1, in9);
    let g48 = circuit_add(in12, in20);
    let g49 = circuit_add(in13, in21);
    let g50 = circuit_mul(g46, g48);
    let g51 = circuit_mul(g47, g49);
    let g52 = circuit_sub(g50, g51);
    let g53 = circuit_mul(g46, g49);
    let g54 = circuit_mul(g47, g48);
    let g55 = circuit_add(g53, g54);
    let g56 = circuit_sub(g52, g2);
    let g57 = circuit_sub(g55, g5);
    let g58 = circuit_sub(g30, g31);
    let g59 = circuit_add(g30, g31);
    let g60 = circuit_add(g2, g58);
    let g61 = circuit_add(g5, g59);
    let g62 = circuit_sub(g14, g17);
    let g63 = circuit_add(g14, g17);
    let g64 = circuit_add(g44, g62);
    let g65 = circuit_add(g45, g63);
    let g66 = circuit_add(g56, g8);
    let g67 = circuit_add(g57, g11);
    let g68 = circuit_sub(g66, g14);
    let g69 = circuit_sub(g67, g17);
    let g70 = circuit_mul(in2, in14);
    let g71 = circuit_mul(in3, in15);
    let g72 = circuit_sub(g70, g71);
    let g73 = circuit_mul(in2, in15);
    let g74 = circuit_mul(in3, in14);
    let g75 = circuit_add(g73, g74);
    let g76 = circuit_mul(in6, in18);
    let g77 = circuit_mul(in7, in19);
    let g78 = circuit_sub(g76, g77);
    let g79 = circuit_mul(in6, in19);
    let g80 = circuit_mul(in7, in18);
    let g81 = circuit_add(g79, g80);
    let g82 = circuit_mul(in10, in22);
    let g83 = circuit_mul(in11, in23);
    let g84 = circuit_sub(g82, g83);
    let g85 = circuit_mul(in10, in23);
    let g86 = circuit_mul(in11, in22);
    let g87 = circuit_add(g85, g86);
    let g88 = circuit_add(in6, in10);
    let g89 = circuit_add(in7, in11);
    let g90 = circuit_add(in18, in22);
    let g91 = circuit_add(in19, in23);
    let g92 = circuit_mul(g88, g90);
    let g93 = circuit_mul(g89, g91);
    let g94 = circuit_sub(g92, g93);
    let g95 = circuit_mul(g88, g91);
    let g96 = circuit_mul(g89, g90);
    let g97 = circuit_add(g95, g96);
    let g98 = circuit_sub(g94, g78);
    let g99 = circuit_sub(g97, g81);
    let g100 = circuit_sub(g98, g84);
    let g101 = circuit_sub(g99, g87);
    let g102 = circuit_add(in2, in6);
    let g103 = circuit_add(in3, in7);
    let g104 = circuit_add(in14, in18);
    let g105 = circuit_add(in15, in19);
    let g106 = circuit_mul(g102, g104);
    let g107 = circuit_mul(g103, g105);
    let g108 = circuit_sub(g106, g107);
    let g109 = circuit_mul(g102, g105);
    let g110 = circuit_mul(g103, g104);
    let g111 = circuit_add(g109, g110);
    let g112 = circuit_sub(g108, g72);
    let g113 = circuit_sub(g111, g75);
    let g114 = circuit_sub(g112, g78);
    let g115 = circuit_sub(g113, g81);
    let g116 = circuit_add(in2, in10);
    let g117 = circuit_add(in3, in11);
    let g118 = circuit_add(in14, in22);
    let g119 = circuit_add(in15, in23);
    let g120 = circuit_mul(g116, g118);
    let g121 = circuit_mul(g117, g119);
    let g122 = circuit_sub(g120, g121);
    let g123 = circuit_mul(g116, g119);
    let g124 = circuit_mul(g117, g118);
    let g125 = circuit_add(g123, g124);
    let g126 = circuit_sub(g122, g72);
    let g127 = circuit_sub(g125, g75);
    let g128 = circuit_sub(g100, g101);
    let g129 = circuit_add(g100, g101);
    let g130 = circuit_add(g72, g128);
    let g131 = circuit_add(g75, g129);
    let g132 = circuit_sub(g84, g87);
    let g133 = circuit_add(g84, g87);
    let g134 = circuit_add(g114, g132);
    let g135 = circuit_add(g115, g133);
    let g136 = circuit_add(g126, g78);
    let g137 = circuit_add(g127, g81);
    let g138 = circuit_sub(g136, g84);
    let g139 = circuit_sub(g137, g87);
    let g140 = circuit_add(in0, in2);
    let g141 = circuit_add(in1, in3);
    let g142 = circuit_add(in4, in6);
    let g143 = circuit_add(in5, in7);
    let g144 = circuit_add(in8, in10);
    let g145 = circuit_add(in9, in11);
    let g146 = circuit_add(in12, in14);
    let g147 = circuit_add(in13, in15);
    let g148 = circuit_add(in16, in18);
    let g149 = circuit_add(in17, in19);
    let g150 = circuit_add(in20, in22);
    let g151 = circuit_add(in21, in23);
    let g152 = circuit_mul(g140, g146);
    let g153 = circuit_mul(g141, g147);
    let g154 = circuit_sub(g152, g153);
    let g155 = circuit_mul(g140, g147);
    let g156 = circuit_mul(g141, g146);
    let g157 = circuit_add(g155, g156);
    let g158 = circuit_mul(g142, g148);
    let g159 = circuit_mul(g143, g149);
    let g160 = circuit_sub(g158, g159);
    let g161 = circuit_mul(g142, g149);
    let g162 = circuit_mul(g143, g148);
    let g163 = circuit_add(g161, g162);
    let g164 = circuit_mul(g144, g150);
    let g165 = circuit_mul(g145, g151);
    let g166 = circuit_sub(g164, g165);
    let g167 = circuit_mul(g144, g151);
    let g168 = circuit_mul(g145, g150);
    let g169 = circuit_add(g167, g168);
    let g170 = circuit_add(g142, g144);
    let g171 = circuit_add(g143, g145);
    let g172 = circuit_add(g148, g150);
    let g173 = circuit_add(g149, g151);
    let g174 = circuit_mul(g170, g172);
    let g175 = circuit_mul(g171, g173);
    let g176 = circuit_sub(g174, g175);
    let g177 = circuit_mul(g170, g173);
    let g178 = circuit_mul(g171, g172);
    let g179 = circuit_add(g177, g178);
    let g180 = circuit_sub(g176, g160);
    let g181 = circuit_sub(g179, g163);
    let g182 = circuit_sub(g180, g166);
    let g183 = circuit_sub(g181, g169);
    let g184 = circuit_add(g140, g142);
    let g185 = circuit_add(g141, g143);
    let g186 = circuit_add(g146, g148);
    let g187 = circuit_add(g147, g149);
    let g188 = circuit_mul(g184, g186);
    let g189 = circuit_mul(g185, g187);
    let g190 = circuit_sub(g188, g189);
    let g191 = circuit_mul(g184, g187);
    let g192 = circuit_mul(g185, g186);
    let g193 = circuit_add(g191, g192);
    let g194 = circuit_sub(g190, g154);
    let g195 = circuit_sub(g193, g157);
    let g196 = circuit_sub(g194, g160);
    let g197 = circuit_sub(g195, g163);
    let g198 = circuit_add(g140, g144);
    let g199 = circuit_add(g141, g145);
    let g200 = circuit_add(g146, g150);
    let g201 = circuit_add(g147, g151);
    let g202 = circuit_mul(g198, g200);
    let g203 = circuit_mul(g199, g201);
    let g204 = circuit_sub(g202, g203);
    let g205 = circuit_mul(g198, g201);
    let g206 = circuit_mul(g199, g200);
    let g207 = circuit_add(g205, g206);
    let g208 = circuit_sub(g204, g154);
    let g209 = circuit_sub(g207, g157);
    let g210 = circuit_sub(g182, g183);
    let g211 = circuit_add(g182, g183);
    let g212 = circuit_add(g154, g210);
    let g213 = circuit_add(g157, g211);
    let g214 = circuit_sub(g166, g169);
    let g215 = circuit_add(g166, g169);
    let g216 = circuit_add(g196, g214);
    let g217 = circuit_add(g197, g215);
    let g218 = circuit_add(g208, g160);
    let g219 = circuit_add(g209, g163);
    let g220 = circuit_sub(g218, g166);
    let g221 = circuit_sub(g219, g169);
    let g222 = circuit_sub(g138, g139);
    let g223 = circuit_add(g138, g139);
    let g224 = circuit_add(g60, g222);
    let g225 = circuit_add(g61, g223);
    let g226 = circuit_add(g64, g130);
    let g227 = circuit_add(g65, g131);
    let g228 = circuit_add(g68, g134);
    let g229 = circuit_add(g69, g135);
    let g230 = circuit_sub(g212, g60);
    let g231 = circuit_sub(g213, g61);
    let g232 = circuit_sub(g216, g64);
    let g233 = circuit_sub(g217, g65);
    let g234 = circuit_sub(g220, g68);
    let g235 = circuit_sub(g221, g69);
    let g236 = circuit_sub(g230, g130);
    let g237 = circuit_sub(g231, g131);
    let g238 = circuit_sub(g232, g134);
    let g239 = circuit_sub(g233, g135);
    let g240 = circuit_sub(g234, g138);
    let g241 = circuit_sub(g235, g139);
    let outputs = (g224, g225, g236, g237, g226, g227, g238, g239, g228, g229, g240, g241)
        .new_inputs()
        .next(f.c0.a)
        .next(f.c0.b)
        .next(f.c1.a)
        .next(f.c1.b)
        .next(f.c2.a)
        .next(f.c2.b)
        .next(f.c3.a)
        .next(f.c3.b)
        .next(f.c4.a)
        .next(f.c4.b)
        .next(f.c5.a)
        .next(f.c5.b)
        .next(g.c0.a)
        .next(g.c0.b)
        .next(g.c1.a)
        .next(g.c1.b)
        .next(g.c2.a)
        .next(g.c2.b)
        .next(g.c3.a)
        .next(g.c3.b)
        .next(g.c4.a)
        .next(g.c4.b)
        .next(g.c5.a)
        .next(g.c5.b)
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g224);
    let o1 = outputs.get_output(g225);
    let o2 = outputs.get_output(g236);
    let o3 = outputs.get_output(g237);
    let o4 = outputs.get_output(g226);
    let o5 = outputs.get_output(g227);
    let o6 = outputs.get_output(g238);
    let o7 = outputs.get_output(g239);
    let o8 = outputs.get_output(g228);
    let o9 = outputs.get_output(g229);
    let o10 = outputs.get_output(g240);
    let o11 = outputs.get_output(g241);
    BoxTrait::new(F12V { c0: F2 { a: o0, b: o1 }, c1: F2 { a: o2, b: o3 }, c2: F2 { a: o4, b: o5 }, c3: F2 { a: o6, b: o7 }, c4: F2 { a: o8, b: o9 }, c5: F2 { a: o10, b: o11 } })
}
#[inline(never)]
fn frob12(f: F12) -> F12 {
    core::internal::revoke_ap_tracking();
    let f = f.unbox();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let in4 = CircuitElement::<CircuitInput<4>> {};
    let in5 = CircuitElement::<CircuitInput<5>> {};
    let in6 = CircuitElement::<CircuitInput<6>> {};
    let in7 = CircuitElement::<CircuitInput<7>> {};
    let in8 = CircuitElement::<CircuitInput<8>> {};
    let in9 = CircuitElement::<CircuitInput<9>> {};
    let in10 = CircuitElement::<CircuitInput<10>> {};
    let in11 = CircuitElement::<CircuitInput<11>> {};
    let in12 = CircuitElement::<CircuitInput<12>> {};
    let in13 = CircuitElement::<CircuitInput<13>> {};
    let in14 = CircuitElement::<CircuitInput<14>> {};
    let in15 = CircuitElement::<CircuitInput<15>> {};
    let in16 = CircuitElement::<CircuitInput<16>> {};
    let in17 = CircuitElement::<CircuitInput<17>> {};
    let in18 = CircuitElement::<CircuitInput<18>> {};
    let in19 = CircuitElement::<CircuitInput<19>> {};
    let g0 = circuit_sub(in12, in1);
    let g1 = circuit_sub(in12, in3);
    let g2 = circuit_mul(in2, in13);
    let g3 = circuit_mul(g1, in14);
    let g4 = circuit_sub(g2, g3);
    let g5 = circuit_mul(in2, in14);
    let g6 = circuit_mul(g1, in13);
    let g7 = circuit_add(g5, g6);
    let g8 = circuit_sub(in12, in5);
    let g9 = circuit_mul(in4, in12);
    let g10 = circuit_mul(g8, in15);
    let g11 = circuit_sub(g9, g10);
    let g12 = circuit_mul(in4, in15);
    let g13 = circuit_mul(g8, in12);
    let g14 = circuit_add(g12, g13);
    let g15 = circuit_sub(in12, in7);
    let g16 = circuit_mul(in6, in16);
    let g17 = circuit_mul(g15, in16);
    let g18 = circuit_sub(g16, g17);
    let g19 = circuit_mul(in6, in16);
    let g20 = circuit_mul(g15, in16);
    let g21 = circuit_add(g19, g20);
    let g22 = circuit_sub(in12, in9);
    let g23 = circuit_mul(in8, in17);
    let g24 = circuit_mul(g22, in12);
    let g25 = circuit_sub(g23, g24);
    let g26 = circuit_mul(in8, in12);
    let g27 = circuit_mul(g22, in17);
    let g28 = circuit_add(g26, g27);
    let g29 = circuit_sub(in12, in11);
    let g30 = circuit_mul(in10, in18);
    let g31 = circuit_mul(g29, in19);
    let g32 = circuit_sub(g30, g31);
    let g33 = circuit_mul(in10, in19);
    let g34 = circuit_mul(g29, in18);
    let g35 = circuit_add(g33, g34);
    let outputs = (in0, g0, g4, g7, g11, g14, g18, g21, g25, g28, g32, g35)
        .new_inputs()
        .next(f.c0.a)
        .next(f.c0.b)
        .next(f.c1.a)
        .next(f.c1.b)
        .next(f.c2.a)
        .next(f.c2.b)
        .next(f.c3.a)
        .next(f.c3.b)
        .next(f.c4.a)
        .next(f.c4.b)
        .next(f.c5.a)
        .next(f.c5.b)
        .next(u384 { limb0: 0x0, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .next(u384 { limb0: 0x63e7813d8d0775ed92235fb8, limb1: 0x7b2443d784bab9c4f67ea53d, limb2: 0x202c0d1f0fd603fd3cbd5f4f, limb3: 0x1904d3bf02bb0667c231beb4 })
        .next(u384 { limb0: 0x4d6c7ec22cf78a126ddc4af3, limb1: 0xec0c8ec971f63c5f282d5ac1, limb2: 0x231f9fb854a14787b6c7b36f, limb3: 0xfc3e2b36c4e03288e9e902 })
        .next(u384 { limb0: 0x4f49fffd8bfd00000000aaac, limb1: 0x897d29650fb85f9b409427eb, limb2: 0x63d4de85aa0d857d89759ad4, limb3: 0x1a0111ea397fe699ec024086 })
        .next(u384 { limb0: 0x72ec05f4c81084fbede3cc09, limb1: 0x77f76e17009241c5ee67992f, limb2: 0x6bd17ffe48395dabc2d3435e, limb3: 0x6af0e0437ff400b6831e36d })
        .next(u384 { limb0: 0x4f49fffd8bfd00000000aaad, limb1: 0x897d29650fb85f9b409427eb, limb2: 0x63d4de85aa0d857d89759ad4, limb3: 0x1a0111ea397fe699ec024086 })
        .next(u384 { limb0: 0x257f87329b18fae980078116, limb1: 0x8beadf4d8e9c0566c63a3e6e, limb2: 0x48b1e045f39816240c0b8fee, limb3: 0x5b2cfd9013a5fd8df47fa6b })
        .next(u384 { limb0: 0x8bd478cd1ee605167ff82995, limb1: 0xdb45f3536814f0bd5871c190, limb2: 0xfa99cc9170df3560e77982d0, limb3: 0x144e4211384586c16bd3ad4a })
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(in0);
    let o1 = outputs.get_output(g0);
    let o2 = outputs.get_output(g4);
    let o3 = outputs.get_output(g7);
    let o4 = outputs.get_output(g11);
    let o5 = outputs.get_output(g14);
    let o6 = outputs.get_output(g18);
    let o7 = outputs.get_output(g21);
    let o8 = outputs.get_output(g25);
    let o9 = outputs.get_output(g28);
    let o10 = outputs.get_output(g32);
    let o11 = outputs.get_output(g35);
    BoxTrait::new(F12V { c0: F2 { a: o0, b: o1 }, c1: F2 { a: o2, b: o3 }, c2: F2 { a: o4, b: o5 }, c3: F2 { a: o6, b: o7 }, c4: F2 { a: o8, b: o9 }, c5: F2 { a: o10, b: o11 } })
}
#[inline(never)]
fn conj12(f: F12) -> F12 {
    core::internal::revoke_ap_tracking();
    let f = f.unbox();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let in4 = CircuitElement::<CircuitInput<4>> {};
    let in5 = CircuitElement::<CircuitInput<5>> {};
    let in6 = CircuitElement::<CircuitInput<6>> {};
    let in7 = CircuitElement::<CircuitInput<7>> {};
    let in8 = CircuitElement::<CircuitInput<8>> {};
    let in9 = CircuitElement::<CircuitInput<9>> {};
    let in10 = CircuitElement::<CircuitInput<10>> {};
    let in11 = CircuitElement::<CircuitInput<11>> {};
    let in12 = CircuitElement::<CircuitInput<12>> {};
    let g0 = circuit_sub(in12, in2);
    let g1 = circuit_sub(in12, in3);
    let g2 = circuit_sub(in12, in6);
    let g3 = circuit_sub(in12, in7);
    let g4 = circuit_sub(in12, in10);
    let g5 = circuit_sub(in12, in11);
    let outputs = (in0, in1, g0, g1, in4, in5, g2, g3, in8, in9, g4, g5)
        .new_inputs()
        .next(f.c0.a)
        .next(f.c0.b)
        .next(f.c1.a)
        .next(f.c1.b)
        .next(f.c2.a)
        .next(f.c2.b)
        .next(f.c3.a)
        .next(f.c3.b)
        .next(f.c4.a)
        .next(f.c4.b)
        .next(f.c5.a)
        .next(f.c5.b)
        .next(u384 { limb0: 0x0, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(in0);
    let o1 = outputs.get_output(in1);
    let o2 = outputs.get_output(g0);
    let o3 = outputs.get_output(g1);
    let o4 = outputs.get_output(in4);
    let o5 = outputs.get_output(in5);
    let o6 = outputs.get_output(g2);
    let o7 = outputs.get_output(g3);
    let o8 = outputs.get_output(in8);
    let o9 = outputs.get_output(in9);
    let o10 = outputs.get_output(g4);
    let o11 = outputs.get_output(g5);
    BoxTrait::new(F12V { c0: F2 { a: o0, b: o1 }, c1: F2 { a: o2, b: o3 }, c2: F2 { a: o4, b: o5 }, c3: F2 { a: o6, b: o7 }, c4: F2 { a: o8, b: o9 }, c5: F2 { a: o10, b: o11 } })
}
#[inline(never)]
fn easy(f: F12) -> F12 {
    core::internal::revoke_ap_tracking();
    let f = f.unbox();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let in4 = CircuitElement::<CircuitInput<4>> {};
    let in5 = CircuitElement::<CircuitInput<5>> {};
    let in6 = CircuitElement::<CircuitInput<6>> {};
    let in7 = CircuitElement::<CircuitInput<7>> {};
    let in8 = CircuitElement::<CircuitInput<8>> {};
    let in9 = CircuitElement::<CircuitInput<9>> {};
    let in10 = CircuitElement::<CircuitInput<10>> {};
    let in11 = CircuitElement::<CircuitInput<11>> {};
    let in12 = CircuitElement::<CircuitInput<12>> {};
    let in13 = CircuitElement::<CircuitInput<13>> {};
    let in14 = CircuitElement::<CircuitInput<14>> {};
    let in15 = CircuitElement::<CircuitInput<15>> {};
    let in16 = CircuitElement::<CircuitInput<16>> {};
    let in17 = CircuitElement::<CircuitInput<17>> {};
    let in18 = CircuitElement::<CircuitInput<18>> {};
    let in19 = CircuitElement::<CircuitInput<19>> {};
    let g0 = circuit_sub(in12, in2);
    let g1 = circuit_sub(in12, in3);
    let g2 = circuit_sub(in12, in6);
    let g3 = circuit_sub(in12, in7);
    let g4 = circuit_sub(in12, in10);
    let g5 = circuit_sub(in12, in11);
    let g6 = circuit_sub(in12, in2);
    let g7 = circuit_sub(in12, in3);
    let g8 = circuit_sub(in12, in6);
    let g9 = circuit_sub(in12, in7);
    let g10 = circuit_sub(in12, in10);
    let g11 = circuit_sub(in12, in11);
    let g12 = circuit_mul(in0, in0);
    let g13 = circuit_mul(in1, in1);
    let g14 = circuit_sub(g12, g13);
    let g15 = circuit_mul(in0, in1);
    let g16 = circuit_mul(in1, in0);
    let g17 = circuit_add(g15, g16);
    let g18 = circuit_mul(in4, in4);
    let g19 = circuit_mul(in5, in5);
    let g20 = circuit_sub(g18, g19);
    let g21 = circuit_mul(in4, in5);
    let g22 = circuit_mul(in5, in4);
    let g23 = circuit_add(g21, g22);
    let g24 = circuit_mul(in8, in8);
    let g25 = circuit_mul(in9, in9);
    let g26 = circuit_sub(g24, g25);
    let g27 = circuit_mul(in8, in9);
    let g28 = circuit_mul(in9, in8);
    let g29 = circuit_add(g27, g28);
    let g30 = circuit_add(in4, in8);
    let g31 = circuit_add(in5, in9);
    let g32 = circuit_add(in4, in8);
    let g33 = circuit_add(in5, in9);
    let g34 = circuit_mul(g30, g32);
    let g35 = circuit_mul(g31, g33);
    let g36 = circuit_sub(g34, g35);
    let g37 = circuit_mul(g30, g33);
    let g38 = circuit_mul(g31, g32);
    let g39 = circuit_add(g37, g38);
    let g40 = circuit_sub(g36, g20);
    let g41 = circuit_sub(g39, g23);
    let g42 = circuit_sub(g40, g26);
    let g43 = circuit_sub(g41, g29);
    let g44 = circuit_add(in0, in4);
    let g45 = circuit_add(in1, in5);
    let g46 = circuit_add(in0, in4);
    let g47 = circuit_add(in1, in5);
    let g48 = circuit_mul(g44, g46);
    let g49 = circuit_mul(g45, g47);
    let g50 = circuit_sub(g48, g49);
    let g51 = circuit_mul(g44, g47);
    let g52 = circuit_mul(g45, g46);
    let g53 = circuit_add(g51, g52);
    let g54 = circuit_sub(g50, g14);
    let g55 = circuit_sub(g53, g17);
    let g56 = circuit_sub(g54, g20);
    let g57 = circuit_sub(g55, g23);
    let g58 = circuit_add(in0, in8);
    let g59 = circuit_add(in1, in9);
    let g60 = circuit_add(in0, in8);
    let g61 = circuit_add(in1, in9);
    let g62 = circuit_mul(g58, g60);
    let g63 = circuit_mul(g59, g61);
    let g64 = circuit_sub(g62, g63);
    let g65 = circuit_mul(g58, g61);
    let g66 = circuit_mul(g59, g60);
    let g67 = circuit_add(g65, g66);
    let g68 = circuit_sub(g64, g14);
    let g69 = circuit_sub(g67, g17);
    let g70 = circuit_sub(g42, g43);
    let g71 = circuit_add(g42, g43);
    let g72 = circuit_add(g14, g70);
    let g73 = circuit_add(g17, g71);
    let g74 = circuit_sub(g26, g29);
    let g75 = circuit_add(g26, g29);
    let g76 = circuit_add(g56, g74);
    let g77 = circuit_add(g57, g75);
    let g78 = circuit_add(g68, g20);
    let g79 = circuit_add(g69, g23);
    let g80 = circuit_sub(g78, g26);
    let g81 = circuit_sub(g79, g29);
    let g82 = circuit_mul(in2, g6);
    let g83 = circuit_mul(in3, g7);
    let g84 = circuit_sub(g82, g83);
    let g85 = circuit_mul(in2, g7);
    let g86 = circuit_mul(in3, g6);
    let g87 = circuit_add(g85, g86);
    let g88 = circuit_mul(in6, g8);
    let g89 = circuit_mul(in7, g9);
    let g90 = circuit_sub(g88, g89);
    let g91 = circuit_mul(in6, g9);
    let g92 = circuit_mul(in7, g8);
    let g93 = circuit_add(g91, g92);
    let g94 = circuit_mul(in10, g10);
    let g95 = circuit_mul(in11, g11);
    let g96 = circuit_sub(g94, g95);
    let g97 = circuit_mul(in10, g11);
    let g98 = circuit_mul(in11, g10);
    let g99 = circuit_add(g97, g98);
    let g100 = circuit_add(in6, in10);
    let g101 = circuit_add(in7, in11);
    let g102 = circuit_add(g8, g10);
    let g103 = circuit_add(g9, g11);
    let g104 = circuit_mul(g100, g102);
    let g105 = circuit_mul(g101, g103);
    let g106 = circuit_sub(g104, g105);
    let g107 = circuit_mul(g100, g103);
    let g108 = circuit_mul(g101, g102);
    let g109 = circuit_add(g107, g108);
    let g110 = circuit_sub(g106, g90);
    let g111 = circuit_sub(g109, g93);
    let g112 = circuit_sub(g110, g96);
    let g113 = circuit_sub(g111, g99);
    let g114 = circuit_add(in2, in6);
    let g115 = circuit_add(in3, in7);
    let g116 = circuit_add(g6, g8);
    let g117 = circuit_add(g7, g9);
    let g118 = circuit_mul(g114, g116);
    let g119 = circuit_mul(g115, g117);
    let g120 = circuit_sub(g118, g119);
    let g121 = circuit_mul(g114, g117);
    let g122 = circuit_mul(g115, g116);
    let g123 = circuit_add(g121, g122);
    let g124 = circuit_sub(g120, g84);
    let g125 = circuit_sub(g123, g87);
    let g126 = circuit_sub(g124, g90);
    let g127 = circuit_sub(g125, g93);
    let g128 = circuit_add(in2, in10);
    let g129 = circuit_add(in3, in11);
    let g130 = circuit_add(g6, g10);
    let g131 = circuit_add(g7, g11);
    let g132 = circuit_mul(g128, g130);
    let g133 = circuit_mul(g129, g131);
    let g134 = circuit_sub(g132, g133);
    let g135 = circuit_mul(g128, g131);
    let g136 = circuit_mul(g129, g130);
    let g137 = circuit_add(g135, g136);
    let g138 = circuit_sub(g134, g84);
    let g139 = circuit_sub(g137, g87);
    let g140 = circuit_sub(g112, g113);
    let g141 = circuit_add(g112, g113);
    let g142 = circuit_add(g84, g140);
    let g143 = circuit_add(g87, g141);
    let g144 = circuit_sub(g96, g99);
    let g145 = circuit_add(g96, g99);
    let g146 = circuit_add(g126, g144);
    let g147 = circuit_add(g127, g145);
    let g148 = circuit_add(g138, g90);
    let g149 = circuit_add(g139, g93);
    let g150 = circuit_sub(g148, g96);
    let g151 = circuit_sub(g149, g99);
    let g152 = circuit_add(in0, in2);
    let g153 = circuit_add(in1, in3);
    let g154 = circuit_add(in4, in6);
    let g155 = circuit_add(in5, in7);
    let g156 = circuit_add(in8, in10);
    let g157 = circuit_add(in9, in11);
    let g158 = circuit_add(in0, g6);
    let g159 = circuit_add(in1, g7);
    let g160 = circuit_add(in4, g8);
    let g161 = circuit_add(in5, g9);
    let g162 = circuit_add(in8, g10);
    let g163 = circuit_add(in9, g11);
    let g164 = circuit_mul(g152, g158);
    let g165 = circuit_mul(g153, g159);
    let g166 = circuit_sub(g164, g165);
    let g167 = circuit_mul(g152, g159);
    let g168 = circuit_mul(g153, g158);
    let g169 = circuit_add(g167, g168);
    let g170 = circuit_mul(g154, g160);
    let g171 = circuit_mul(g155, g161);
    let g172 = circuit_sub(g170, g171);
    let g173 = circuit_mul(g154, g161);
    let g174 = circuit_mul(g155, g160);
    let g175 = circuit_add(g173, g174);
    let g176 = circuit_mul(g156, g162);
    let g177 = circuit_mul(g157, g163);
    let g178 = circuit_sub(g176, g177);
    let g179 = circuit_mul(g156, g163);
    let g180 = circuit_mul(g157, g162);
    let g181 = circuit_add(g179, g180);
    let g182 = circuit_add(g154, g156);
    let g183 = circuit_add(g155, g157);
    let g184 = circuit_add(g160, g162);
    let g185 = circuit_add(g161, g163);
    let g186 = circuit_mul(g182, g184);
    let g187 = circuit_mul(g183, g185);
    let g188 = circuit_sub(g186, g187);
    let g189 = circuit_mul(g182, g185);
    let g190 = circuit_mul(g183, g184);
    let g191 = circuit_add(g189, g190);
    let g192 = circuit_sub(g188, g172);
    let g193 = circuit_sub(g191, g175);
    let g194 = circuit_sub(g192, g178);
    let g195 = circuit_sub(g193, g181);
    let g196 = circuit_add(g152, g154);
    let g197 = circuit_add(g153, g155);
    let g198 = circuit_add(g158, g160);
    let g199 = circuit_add(g159, g161);
    let g200 = circuit_mul(g196, g198);
    let g201 = circuit_mul(g197, g199);
    let g202 = circuit_sub(g200, g201);
    let g203 = circuit_mul(g196, g199);
    let g204 = circuit_mul(g197, g198);
    let g205 = circuit_add(g203, g204);
    let g206 = circuit_sub(g202, g166);
    let g207 = circuit_sub(g205, g169);
    let g208 = circuit_sub(g206, g172);
    let g209 = circuit_sub(g207, g175);
    let g210 = circuit_add(g152, g156);
    let g211 = circuit_add(g153, g157);
    let g212 = circuit_add(g158, g162);
    let g213 = circuit_add(g159, g163);
    let g214 = circuit_mul(g210, g212);
    let g215 = circuit_mul(g211, g213);
    let g216 = circuit_sub(g214, g215);
    let g217 = circuit_mul(g210, g213);
    let g218 = circuit_mul(g211, g212);
    let g219 = circuit_add(g217, g218);
    let g220 = circuit_sub(g216, g166);
    let g221 = circuit_sub(g219, g169);
    let g222 = circuit_sub(g194, g195);
    let g223 = circuit_add(g194, g195);
    let g224 = circuit_add(g166, g222);
    let g225 = circuit_add(g169, g223);
    let g226 = circuit_sub(g178, g181);
    let g227 = circuit_add(g178, g181);
    let g228 = circuit_add(g208, g226);
    let g229 = circuit_add(g209, g227);
    let g230 = circuit_add(g220, g172);
    let g231 = circuit_add(g221, g175);
    let g232 = circuit_sub(g230, g178);
    let g233 = circuit_sub(g231, g181);
    let g234 = circuit_sub(g150, g151);
    let g235 = circuit_add(g150, g151);
    let g236 = circuit_add(g72, g234);
    let g237 = circuit_add(g73, g235);
    let g238 = circuit_add(g76, g142);
    let g239 = circuit_add(g77, g143);
    let g240 = circuit_add(g80, g146);
    let g241 = circuit_add(g81, g147);
    let g242 = circuit_sub(g224, g72);
    let g243 = circuit_sub(g225, g73);
    let g244 = circuit_sub(g228, g76);
    let g245 = circuit_sub(g229, g77);
    let g246 = circuit_sub(g232, g80);
    let g247 = circuit_sub(g233, g81);
    let g248 = circuit_sub(g242, g142);
    let g249 = circuit_sub(g243, g143);
    let g250 = circuit_sub(g244, g146);
    let g251 = circuit_sub(g245, g147);
    let g252 = circuit_sub(g246, g150);
    let g253 = circuit_sub(g247, g151);
    let g254 = circuit_mul(g236, g236);
    let g255 = circuit_mul(g237, g237);
    let g256 = circuit_sub(g254, g255);
    let g257 = circuit_mul(g236, g237);
    let g258 = circuit_mul(g237, g236);
    let g259 = circuit_add(g257, g258);
    let g260 = circuit_mul(g238, g240);
    let g261 = circuit_mul(g239, g241);
    let g262 = circuit_sub(g260, g261);
    let g263 = circuit_mul(g238, g241);
    let g264 = circuit_mul(g239, g240);
    let g265 = circuit_add(g263, g264);
    let g266 = circuit_sub(g262, g265);
    let g267 = circuit_add(g262, g265);
    let g268 = circuit_sub(g256, g266);
    let g269 = circuit_sub(g259, g267);
    let g270 = circuit_mul(g240, g240);
    let g271 = circuit_mul(g241, g241);
    let g272 = circuit_sub(g270, g271);
    let g273 = circuit_mul(g240, g241);
    let g274 = circuit_mul(g241, g240);
    let g275 = circuit_add(g273, g274);
    let g276 = circuit_sub(g272, g275);
    let g277 = circuit_add(g272, g275);
    let g278 = circuit_mul(g236, g238);
    let g279 = circuit_mul(g237, g239);
    let g280 = circuit_sub(g278, g279);
    let g281 = circuit_mul(g236, g239);
    let g282 = circuit_mul(g237, g238);
    let g283 = circuit_add(g281, g282);
    let g284 = circuit_sub(g276, g280);
    let g285 = circuit_sub(g277, g283);
    let g286 = circuit_mul(g238, g238);
    let g287 = circuit_mul(g239, g239);
    let g288 = circuit_sub(g286, g287);
    let g289 = circuit_mul(g238, g239);
    let g290 = circuit_mul(g239, g238);
    let g291 = circuit_add(g289, g290);
    let g292 = circuit_mul(g236, g240);
    let g293 = circuit_mul(g237, g241);
    let g294 = circuit_sub(g292, g293);
    let g295 = circuit_mul(g236, g241);
    let g296 = circuit_mul(g237, g240);
    let g297 = circuit_add(g295, g296);
    let g298 = circuit_sub(g288, g294);
    let g299 = circuit_sub(g291, g297);
    let g300 = circuit_mul(g236, g268);
    let g301 = circuit_mul(g237, g269);
    let g302 = circuit_sub(g300, g301);
    let g303 = circuit_mul(g236, g269);
    let g304 = circuit_mul(g237, g268);
    let g305 = circuit_add(g303, g304);
    let g306 = circuit_mul(g240, g284);
    let g307 = circuit_mul(g241, g285);
    let g308 = circuit_sub(g306, g307);
    let g309 = circuit_mul(g240, g285);
    let g310 = circuit_mul(g241, g284);
    let g311 = circuit_add(g309, g310);
    let g312 = circuit_mul(g238, g298);
    let g313 = circuit_mul(g239, g299);
    let g314 = circuit_sub(g312, g313);
    let g315 = circuit_mul(g238, g299);
    let g316 = circuit_mul(g239, g298);
    let g317 = circuit_add(g315, g316);
    let g318 = circuit_add(g308, g314);
    let g319 = circuit_add(g311, g317);
    let g320 = circuit_sub(g318, g319);
    let g321 = circuit_add(g318, g319);
    let g322 = circuit_add(g302, g320);
    let g323 = circuit_add(g305, g321);
    let g324 = circuit_mul(g322, g322);
    let g325 = circuit_mul(g323, g323);
    let g326 = circuit_add(g324, g325);
    let g327 = circuit_inverse(g326);
    let g328 = circuit_mul(g322, g327);
    let g329 = circuit_mul(g323, g327);
    let g330 = circuit_sub(in12, g329);
    let g331 = circuit_mul(g268, g328);
    let g332 = circuit_mul(g269, g330);
    let g333 = circuit_sub(g331, g332);
    let g334 = circuit_mul(g268, g330);
    let g335 = circuit_mul(g269, g328);
    let g336 = circuit_add(g334, g335);
    let g337 = circuit_mul(g284, g328);
    let g338 = circuit_mul(g285, g330);
    let g339 = circuit_sub(g337, g338);
    let g340 = circuit_mul(g284, g330);
    let g341 = circuit_mul(g285, g328);
    let g342 = circuit_add(g340, g341);
    let g343 = circuit_mul(g298, g328);
    let g344 = circuit_mul(g299, g330);
    let g345 = circuit_sub(g343, g344);
    let g346 = circuit_mul(g298, g330);
    let g347 = circuit_mul(g299, g328);
    let g348 = circuit_add(g346, g347);
    let g349 = circuit_mul(in0, g333);
    let g350 = circuit_mul(in1, g336);
    let g351 = circuit_sub(g349, g350);
    let g352 = circuit_mul(in0, g336);
    let g353 = circuit_mul(in1, g333);
    let g354 = circuit_add(g352, g353);
    let g355 = circuit_mul(in0, g339);
    let g356 = circuit_mul(in1, g342);
    let g357 = circuit_sub(g355, g356);
    let g358 = circuit_mul(in0, g342);
    let g359 = circuit_mul(in1, g339);
    let g360 = circuit_add(g358, g359);
    let g361 = circuit_mul(in0, g345);
    let g362 = circuit_mul(in1, g348);
    let g363 = circuit_sub(g361, g362);
    let g364 = circuit_mul(in0, g348);
    let g365 = circuit_mul(in1, g345);
    let g366 = circuit_add(g364, g365);
    let g367 = circuit_mul(g6, g333);
    let g368 = circuit_mul(g7, g336);
    let g369 = circuit_sub(g367, g368);
    let g370 = circuit_mul(g6, g336);
    let g371 = circuit_mul(g7, g333);
    let g372 = circuit_add(g370, g371);
    let g373 = circuit_mul(g6, g339);
    let g374 = circuit_mul(g7, g342);
    let g375 = circuit_sub(g373, g374);
    let g376 = circuit_mul(g6, g342);
    let g377 = circuit_mul(g7, g339);
    let g378 = circuit_add(g376, g377);
    let g379 = circuit_mul(g6, g345);
    let g380 = circuit_mul(g7, g348);
    let g381 = circuit_sub(g379, g380);
    let g382 = circuit_mul(g6, g348);
    let g383 = circuit_mul(g7, g345);
    let g384 = circuit_add(g382, g383);
    let g385 = circuit_mul(in4, g333);
    let g386 = circuit_mul(in5, g336);
    let g387 = circuit_sub(g385, g386);
    let g388 = circuit_mul(in4, g336);
    let g389 = circuit_mul(in5, g333);
    let g390 = circuit_add(g388, g389);
    let g391 = circuit_add(g357, g387);
    let g392 = circuit_add(g360, g390);
    let g393 = circuit_mul(in4, g339);
    let g394 = circuit_mul(in5, g342);
    let g395 = circuit_sub(g393, g394);
    let g396 = circuit_mul(in4, g342);
    let g397 = circuit_mul(in5, g339);
    let g398 = circuit_add(g396, g397);
    let g399 = circuit_add(g363, g395);
    let g400 = circuit_add(g366, g398);
    let g401 = circuit_mul(in4, g345);
    let g402 = circuit_mul(in5, g348);
    let g403 = circuit_sub(g401, g402);
    let g404 = circuit_mul(in4, g348);
    let g405 = circuit_mul(in5, g345);
    let g406 = circuit_add(g404, g405);
    let g407 = circuit_mul(g8, g333);
    let g408 = circuit_mul(g9, g336);
    let g409 = circuit_sub(g407, g408);
    let g410 = circuit_mul(g8, g336);
    let g411 = circuit_mul(g9, g333);
    let g412 = circuit_add(g410, g411);
    let g413 = circuit_add(g375, g409);
    let g414 = circuit_add(g378, g412);
    let g415 = circuit_mul(g8, g339);
    let g416 = circuit_mul(g9, g342);
    let g417 = circuit_sub(g415, g416);
    let g418 = circuit_mul(g8, g342);
    let g419 = circuit_mul(g9, g339);
    let g420 = circuit_add(g418, g419);
    let g421 = circuit_add(g381, g417);
    let g422 = circuit_add(g384, g420);
    let g423 = circuit_mul(g8, g345);
    let g424 = circuit_mul(g9, g348);
    let g425 = circuit_sub(g423, g424);
    let g426 = circuit_mul(g8, g348);
    let g427 = circuit_mul(g9, g345);
    let g428 = circuit_add(g426, g427);
    let g429 = circuit_mul(in8, g333);
    let g430 = circuit_mul(in9, g336);
    let g431 = circuit_sub(g429, g430);
    let g432 = circuit_mul(in8, g336);
    let g433 = circuit_mul(in9, g333);
    let g434 = circuit_add(g432, g433);
    let g435 = circuit_add(g399, g431);
    let g436 = circuit_add(g400, g434);
    let g437 = circuit_mul(in8, g339);
    let g438 = circuit_mul(in9, g342);
    let g439 = circuit_sub(g437, g438);
    let g440 = circuit_mul(in8, g342);
    let g441 = circuit_mul(in9, g339);
    let g442 = circuit_add(g440, g441);
    let g443 = circuit_add(g403, g439);
    let g444 = circuit_add(g406, g442);
    let g445 = circuit_mul(in8, g345);
    let g446 = circuit_mul(in9, g348);
    let g447 = circuit_sub(g445, g446);
    let g448 = circuit_mul(in8, g348);
    let g449 = circuit_mul(in9, g345);
    let g450 = circuit_add(g448, g449);
    let g451 = circuit_mul(g10, g333);
    let g452 = circuit_mul(g11, g336);
    let g453 = circuit_sub(g451, g452);
    let g454 = circuit_mul(g10, g336);
    let g455 = circuit_mul(g11, g333);
    let g456 = circuit_add(g454, g455);
    let g457 = circuit_add(g421, g453);
    let g458 = circuit_add(g422, g456);
    let g459 = circuit_mul(g10, g339);
    let g460 = circuit_mul(g11, g342);
    let g461 = circuit_sub(g459, g460);
    let g462 = circuit_mul(g10, g342);
    let g463 = circuit_mul(g11, g339);
    let g464 = circuit_add(g462, g463);
    let g465 = circuit_add(g425, g461);
    let g466 = circuit_add(g428, g464);
    let g467 = circuit_mul(g10, g345);
    let g468 = circuit_mul(g11, g348);
    let g469 = circuit_sub(g467, g468);
    let g470 = circuit_mul(g10, g348);
    let g471 = circuit_mul(g11, g345);
    let g472 = circuit_add(g470, g471);
    let g473 = circuit_sub(g443, g444);
    let g474 = circuit_add(g443, g444);
    let g475 = circuit_add(g351, g473);
    let g476 = circuit_add(g354, g474);
    let g477 = circuit_sub(g465, g466);
    let g478 = circuit_add(g465, g466);
    let g479 = circuit_add(g369, g477);
    let g480 = circuit_add(g372, g478);
    let g481 = circuit_sub(g447, g450);
    let g482 = circuit_add(g447, g450);
    let g483 = circuit_add(g391, g481);
    let g484 = circuit_add(g392, g482);
    let g485 = circuit_sub(g469, g472);
    let g486 = circuit_add(g469, g472);
    let g487 = circuit_add(g413, g485);
    let g488 = circuit_add(g414, g486);
    let g489 = circuit_mul(in0, g475);
    let g490 = circuit_mul(in1, g476);
    let g491 = circuit_sub(g489, g490);
    let g492 = circuit_mul(in0, g476);
    let g493 = circuit_mul(in1, g475);
    let g494 = circuit_add(g492, g493);
    let g495 = circuit_mul(in4, g483);
    let g496 = circuit_mul(in5, g484);
    let g497 = circuit_sub(g495, g496);
    let g498 = circuit_mul(in4, g484);
    let g499 = circuit_mul(in5, g483);
    let g500 = circuit_add(g498, g499);
    let g501 = circuit_mul(in8, g435);
    let g502 = circuit_mul(in9, g436);
    let g503 = circuit_sub(g501, g502);
    let g504 = circuit_mul(in8, g436);
    let g505 = circuit_mul(in9, g435);
    let g506 = circuit_add(g504, g505);
    let g507 = circuit_add(in4, in8);
    let g508 = circuit_add(in5, in9);
    let g509 = circuit_add(g483, g435);
    let g510 = circuit_add(g484, g436);
    let g511 = circuit_mul(g507, g509);
    let g512 = circuit_mul(g508, g510);
    let g513 = circuit_sub(g511, g512);
    let g514 = circuit_mul(g507, g510);
    let g515 = circuit_mul(g508, g509);
    let g516 = circuit_add(g514, g515);
    let g517 = circuit_sub(g513, g497);
    let g518 = circuit_sub(g516, g500);
    let g519 = circuit_sub(g517, g503);
    let g520 = circuit_sub(g518, g506);
    let g521 = circuit_add(in0, in4);
    let g522 = circuit_add(in1, in5);
    let g523 = circuit_add(g475, g483);
    let g524 = circuit_add(g476, g484);
    let g525 = circuit_mul(g521, g523);
    let g526 = circuit_mul(g522, g524);
    let g527 = circuit_sub(g525, g526);
    let g528 = circuit_mul(g521, g524);
    let g529 = circuit_mul(g522, g523);
    let g530 = circuit_add(g528, g529);
    let g531 = circuit_sub(g527, g491);
    let g532 = circuit_sub(g530, g494);
    let g533 = circuit_sub(g531, g497);
    let g534 = circuit_sub(g532, g500);
    let g535 = circuit_add(in0, in8);
    let g536 = circuit_add(in1, in9);
    let g537 = circuit_add(g475, g435);
    let g538 = circuit_add(g476, g436);
    let g539 = circuit_mul(g535, g537);
    let g540 = circuit_mul(g536, g538);
    let g541 = circuit_sub(g539, g540);
    let g542 = circuit_mul(g535, g538);
    let g543 = circuit_mul(g536, g537);
    let g544 = circuit_add(g542, g543);
    let g545 = circuit_sub(g541, g491);
    let g546 = circuit_sub(g544, g494);
    let g547 = circuit_sub(g519, g520);
    let g548 = circuit_add(g519, g520);
    let g549 = circuit_add(g491, g547);
    let g550 = circuit_add(g494, g548);
    let g551 = circuit_sub(g503, g506);
    let g552 = circuit_add(g503, g506);
    let g553 = circuit_add(g533, g551);
    let g554 = circuit_add(g534, g552);
    let g555 = circuit_add(g545, g497);
    let g556 = circuit_add(g546, g500);
    let g557 = circuit_sub(g555, g503);
    let g558 = circuit_sub(g556, g506);
    let g559 = circuit_mul(g0, g479);
    let g560 = circuit_mul(g1, g480);
    let g561 = circuit_sub(g559, g560);
    let g562 = circuit_mul(g0, g480);
    let g563 = circuit_mul(g1, g479);
    let g564 = circuit_add(g562, g563);
    let g565 = circuit_mul(g2, g487);
    let g566 = circuit_mul(g3, g488);
    let g567 = circuit_sub(g565, g566);
    let g568 = circuit_mul(g2, g488);
    let g569 = circuit_mul(g3, g487);
    let g570 = circuit_add(g568, g569);
    let g571 = circuit_mul(g4, g457);
    let g572 = circuit_mul(g5, g458);
    let g573 = circuit_sub(g571, g572);
    let g574 = circuit_mul(g4, g458);
    let g575 = circuit_mul(g5, g457);
    let g576 = circuit_add(g574, g575);
    let g577 = circuit_add(g2, g4);
    let g578 = circuit_add(g3, g5);
    let g579 = circuit_add(g487, g457);
    let g580 = circuit_add(g488, g458);
    let g581 = circuit_mul(g577, g579);
    let g582 = circuit_mul(g578, g580);
    let g583 = circuit_sub(g581, g582);
    let g584 = circuit_mul(g577, g580);
    let g585 = circuit_mul(g578, g579);
    let g586 = circuit_add(g584, g585);
    let g587 = circuit_sub(g583, g567);
    let g588 = circuit_sub(g586, g570);
    let g589 = circuit_sub(g587, g573);
    let g590 = circuit_sub(g588, g576);
    let g591 = circuit_add(g0, g2);
    let g592 = circuit_add(g1, g3);
    let g593 = circuit_add(g479, g487);
    let g594 = circuit_add(g480, g488);
    let g595 = circuit_mul(g591, g593);
    let g596 = circuit_mul(g592, g594);
    let g597 = circuit_sub(g595, g596);
    let g598 = circuit_mul(g591, g594);
    let g599 = circuit_mul(g592, g593);
    let g600 = circuit_add(g598, g599);
    let g601 = circuit_sub(g597, g561);
    let g602 = circuit_sub(g600, g564);
    let g603 = circuit_sub(g601, g567);
    let g604 = circuit_sub(g602, g570);
    let g605 = circuit_add(g0, g4);
    let g606 = circuit_add(g1, g5);
    let g607 = circuit_add(g479, g457);
    let g608 = circuit_add(g480, g458);
    let g609 = circuit_mul(g605, g607);
    let g610 = circuit_mul(g606, g608);
    let g611 = circuit_sub(g609, g610);
    let g612 = circuit_mul(g605, g608);
    let g613 = circuit_mul(g606, g607);
    let g614 = circuit_add(g612, g613);
    let g615 = circuit_sub(g611, g561);
    let g616 = circuit_sub(g614, g564);
    let g617 = circuit_sub(g589, g590);
    let g618 = circuit_add(g589, g590);
    let g619 = circuit_add(g561, g617);
    let g620 = circuit_add(g564, g618);
    let g621 = circuit_sub(g573, g576);
    let g622 = circuit_add(g573, g576);
    let g623 = circuit_add(g603, g621);
    let g624 = circuit_add(g604, g622);
    let g625 = circuit_add(g615, g567);
    let g626 = circuit_add(g616, g570);
    let g627 = circuit_sub(g625, g573);
    let g628 = circuit_sub(g626, g576);
    let g629 = circuit_add(in0, g0);
    let g630 = circuit_add(in1, g1);
    let g631 = circuit_add(in4, g2);
    let g632 = circuit_add(in5, g3);
    let g633 = circuit_add(in8, g4);
    let g634 = circuit_add(in9, g5);
    let g635 = circuit_add(g475, g479);
    let g636 = circuit_add(g476, g480);
    let g637 = circuit_add(g483, g487);
    let g638 = circuit_add(g484, g488);
    let g639 = circuit_add(g435, g457);
    let g640 = circuit_add(g436, g458);
    let g641 = circuit_mul(g629, g635);
    let g642 = circuit_mul(g630, g636);
    let g643 = circuit_sub(g641, g642);
    let g644 = circuit_mul(g629, g636);
    let g645 = circuit_mul(g630, g635);
    let g646 = circuit_add(g644, g645);
    let g647 = circuit_mul(g631, g637);
    let g648 = circuit_mul(g632, g638);
    let g649 = circuit_sub(g647, g648);
    let g650 = circuit_mul(g631, g638);
    let g651 = circuit_mul(g632, g637);
    let g652 = circuit_add(g650, g651);
    let g653 = circuit_mul(g633, g639);
    let g654 = circuit_mul(g634, g640);
    let g655 = circuit_sub(g653, g654);
    let g656 = circuit_mul(g633, g640);
    let g657 = circuit_mul(g634, g639);
    let g658 = circuit_add(g656, g657);
    let g659 = circuit_add(g631, g633);
    let g660 = circuit_add(g632, g634);
    let g661 = circuit_add(g637, g639);
    let g662 = circuit_add(g638, g640);
    let g663 = circuit_mul(g659, g661);
    let g664 = circuit_mul(g660, g662);
    let g665 = circuit_sub(g663, g664);
    let g666 = circuit_mul(g659, g662);
    let g667 = circuit_mul(g660, g661);
    let g668 = circuit_add(g666, g667);
    let g669 = circuit_sub(g665, g649);
    let g670 = circuit_sub(g668, g652);
    let g671 = circuit_sub(g669, g655);
    let g672 = circuit_sub(g670, g658);
    let g673 = circuit_add(g629, g631);
    let g674 = circuit_add(g630, g632);
    let g675 = circuit_add(g635, g637);
    let g676 = circuit_add(g636, g638);
    let g677 = circuit_mul(g673, g675);
    let g678 = circuit_mul(g674, g676);
    let g679 = circuit_sub(g677, g678);
    let g680 = circuit_mul(g673, g676);
    let g681 = circuit_mul(g674, g675);
    let g682 = circuit_add(g680, g681);
    let g683 = circuit_sub(g679, g643);
    let g684 = circuit_sub(g682, g646);
    let g685 = circuit_sub(g683, g649);
    let g686 = circuit_sub(g684, g652);
    let g687 = circuit_add(g629, g633);
    let g688 = circuit_add(g630, g634);
    let g689 = circuit_add(g635, g639);
    let g690 = circuit_add(g636, g640);
    let g691 = circuit_mul(g687, g689);
    let g692 = circuit_mul(g688, g690);
    let g693 = circuit_sub(g691, g692);
    let g694 = circuit_mul(g687, g690);
    let g695 = circuit_mul(g688, g689);
    let g696 = circuit_add(g694, g695);
    let g697 = circuit_sub(g693, g643);
    let g698 = circuit_sub(g696, g646);
    let g699 = circuit_sub(g671, g672);
    let g700 = circuit_add(g671, g672);
    let g701 = circuit_add(g643, g699);
    let g702 = circuit_add(g646, g700);
    let g703 = circuit_sub(g655, g658);
    let g704 = circuit_add(g655, g658);
    let g705 = circuit_add(g685, g703);
    let g706 = circuit_add(g686, g704);
    let g707 = circuit_add(g697, g649);
    let g708 = circuit_add(g698, g652);
    let g709 = circuit_sub(g707, g655);
    let g710 = circuit_sub(g708, g658);
    let g711 = circuit_sub(g627, g628);
    let g712 = circuit_add(g627, g628);
    let g713 = circuit_add(g549, g711);
    let g714 = circuit_add(g550, g712);
    let g715 = circuit_add(g553, g619);
    let g716 = circuit_add(g554, g620);
    let g717 = circuit_add(g557, g623);
    let g718 = circuit_add(g558, g624);
    let g719 = circuit_sub(g701, g549);
    let g720 = circuit_sub(g702, g550);
    let g721 = circuit_sub(g705, g553);
    let g722 = circuit_sub(g706, g554);
    let g723 = circuit_sub(g709, g557);
    let g724 = circuit_sub(g710, g558);
    let g725 = circuit_sub(g719, g619);
    let g726 = circuit_sub(g720, g620);
    let g727 = circuit_sub(g721, g623);
    let g728 = circuit_sub(g722, g624);
    let g729 = circuit_sub(g723, g627);
    let g730 = circuit_sub(g724, g628);
    let g731 = circuit_sub(in12, g714);
    let g732 = circuit_sub(in12, g726);
    let g733 = circuit_mul(g725, in13);
    let g734 = circuit_mul(g732, in14);
    let g735 = circuit_sub(g733, g734);
    let g736 = circuit_mul(g725, in14);
    let g737 = circuit_mul(g732, in13);
    let g738 = circuit_add(g736, g737);
    let g739 = circuit_sub(in12, g716);
    let g740 = circuit_mul(g715, in12);
    let g741 = circuit_mul(g739, in15);
    let g742 = circuit_sub(g740, g741);
    let g743 = circuit_mul(g715, in15);
    let g744 = circuit_mul(g739, in12);
    let g745 = circuit_add(g743, g744);
    let g746 = circuit_sub(in12, g728);
    let g747 = circuit_mul(g727, in16);
    let g748 = circuit_mul(g746, in16);
    let g749 = circuit_sub(g747, g748);
    let g750 = circuit_mul(g727, in16);
    let g751 = circuit_mul(g746, in16);
    let g752 = circuit_add(g750, g751);
    let g753 = circuit_sub(in12, g718);
    let g754 = circuit_mul(g717, in17);
    let g755 = circuit_mul(g753, in12);
    let g756 = circuit_sub(g754, g755);
    let g757 = circuit_mul(g717, in12);
    let g758 = circuit_mul(g753, in17);
    let g759 = circuit_add(g757, g758);
    let g760 = circuit_sub(in12, g730);
    let g761 = circuit_mul(g729, in18);
    let g762 = circuit_mul(g760, in19);
    let g763 = circuit_sub(g761, g762);
    let g764 = circuit_mul(g729, in19);
    let g765 = circuit_mul(g760, in18);
    let g766 = circuit_add(g764, g765);
    let g767 = circuit_sub(in12, g731);
    let g768 = circuit_sub(in12, g738);
    let g769 = circuit_mul(g735, in13);
    let g770 = circuit_mul(g768, in14);
    let g771 = circuit_sub(g769, g770);
    let g772 = circuit_mul(g735, in14);
    let g773 = circuit_mul(g768, in13);
    let g774 = circuit_add(g772, g773);
    let g775 = circuit_sub(in12, g745);
    let g776 = circuit_mul(g742, in12);
    let g777 = circuit_mul(g775, in15);
    let g778 = circuit_sub(g776, g777);
    let g779 = circuit_mul(g742, in15);
    let g780 = circuit_mul(g775, in12);
    let g781 = circuit_add(g779, g780);
    let g782 = circuit_sub(in12, g752);
    let g783 = circuit_mul(g749, in16);
    let g784 = circuit_mul(g782, in16);
    let g785 = circuit_sub(g783, g784);
    let g786 = circuit_mul(g749, in16);
    let g787 = circuit_mul(g782, in16);
    let g788 = circuit_add(g786, g787);
    let g789 = circuit_sub(in12, g759);
    let g790 = circuit_mul(g756, in17);
    let g791 = circuit_mul(g789, in12);
    let g792 = circuit_sub(g790, g791);
    let g793 = circuit_mul(g756, in12);
    let g794 = circuit_mul(g789, in17);
    let g795 = circuit_add(g793, g794);
    let g796 = circuit_sub(in12, g766);
    let g797 = circuit_mul(g763, in18);
    let g798 = circuit_mul(g796, in19);
    let g799 = circuit_sub(g797, g798);
    let g800 = circuit_mul(g763, in19);
    let g801 = circuit_mul(g796, in18);
    let g802 = circuit_add(g800, g801);
    let g803 = circuit_mul(g713, g713);
    let g804 = circuit_mul(g767, g714);
    let g805 = circuit_sub(g803, g804);
    let g806 = circuit_mul(g713, g714);
    let g807 = circuit_mul(g767, g713);
    let g808 = circuit_add(g806, g807);
    let g809 = circuit_mul(g778, g715);
    let g810 = circuit_mul(g781, g716);
    let g811 = circuit_sub(g809, g810);
    let g812 = circuit_mul(g778, g716);
    let g813 = circuit_mul(g781, g715);
    let g814 = circuit_add(g812, g813);
    let g815 = circuit_mul(g792, g717);
    let g816 = circuit_mul(g795, g718);
    let g817 = circuit_sub(g815, g816);
    let g818 = circuit_mul(g792, g718);
    let g819 = circuit_mul(g795, g717);
    let g820 = circuit_add(g818, g819);
    let g821 = circuit_add(g778, g792);
    let g822 = circuit_add(g781, g795);
    let g823 = circuit_add(g715, g717);
    let g824 = circuit_add(g716, g718);
    let g825 = circuit_mul(g821, g823);
    let g826 = circuit_mul(g822, g824);
    let g827 = circuit_sub(g825, g826);
    let g828 = circuit_mul(g821, g824);
    let g829 = circuit_mul(g822, g823);
    let g830 = circuit_add(g828, g829);
    let g831 = circuit_sub(g827, g811);
    let g832 = circuit_sub(g830, g814);
    let g833 = circuit_sub(g831, g817);
    let g834 = circuit_sub(g832, g820);
    let g835 = circuit_add(g713, g778);
    let g836 = circuit_add(g767, g781);
    let g837 = circuit_add(g713, g715);
    let g838 = circuit_add(g714, g716);
    let g839 = circuit_mul(g835, g837);
    let g840 = circuit_mul(g836, g838);
    let g841 = circuit_sub(g839, g840);
    let g842 = circuit_mul(g835, g838);
    let g843 = circuit_mul(g836, g837);
    let g844 = circuit_add(g842, g843);
    let g845 = circuit_sub(g841, g805);
    let g846 = circuit_sub(g844, g808);
    let g847 = circuit_sub(g845, g811);
    let g848 = circuit_sub(g846, g814);
    let g849 = circuit_add(g713, g792);
    let g850 = circuit_add(g767, g795);
    let g851 = circuit_add(g713, g717);
    let g852 = circuit_add(g714, g718);
    let g853 = circuit_mul(g849, g851);
    let g854 = circuit_mul(g850, g852);
    let g855 = circuit_sub(g853, g854);
    let g856 = circuit_mul(g849, g852);
    let g857 = circuit_mul(g850, g851);
    let g858 = circuit_add(g856, g857);
    let g859 = circuit_sub(g855, g805);
    let g860 = circuit_sub(g858, g808);
    let g861 = circuit_sub(g833, g834);
    let g862 = circuit_add(g833, g834);
    let g863 = circuit_add(g805, g861);
    let g864 = circuit_add(g808, g862);
    let g865 = circuit_sub(g817, g820);
    let g866 = circuit_add(g817, g820);
    let g867 = circuit_add(g847, g865);
    let g868 = circuit_add(g848, g866);
    let g869 = circuit_add(g859, g811);
    let g870 = circuit_add(g860, g814);
    let g871 = circuit_sub(g869, g817);
    let g872 = circuit_sub(g870, g820);
    let g873 = circuit_mul(g771, g725);
    let g874 = circuit_mul(g774, g726);
    let g875 = circuit_sub(g873, g874);
    let g876 = circuit_mul(g771, g726);
    let g877 = circuit_mul(g774, g725);
    let g878 = circuit_add(g876, g877);
    let g879 = circuit_mul(g785, g727);
    let g880 = circuit_mul(g788, g728);
    let g881 = circuit_sub(g879, g880);
    let g882 = circuit_mul(g785, g728);
    let g883 = circuit_mul(g788, g727);
    let g884 = circuit_add(g882, g883);
    let g885 = circuit_mul(g799, g729);
    let g886 = circuit_mul(g802, g730);
    let g887 = circuit_sub(g885, g886);
    let g888 = circuit_mul(g799, g730);
    let g889 = circuit_mul(g802, g729);
    let g890 = circuit_add(g888, g889);
    let g891 = circuit_add(g785, g799);
    let g892 = circuit_add(g788, g802);
    let g893 = circuit_add(g727, g729);
    let g894 = circuit_add(g728, g730);
    let g895 = circuit_mul(g891, g893);
    let g896 = circuit_mul(g892, g894);
    let g897 = circuit_sub(g895, g896);
    let g898 = circuit_mul(g891, g894);
    let g899 = circuit_mul(g892, g893);
    let g900 = circuit_add(g898, g899);
    let g901 = circuit_sub(g897, g881);
    let g902 = circuit_sub(g900, g884);
    let g903 = circuit_sub(g901, g887);
    let g904 = circuit_sub(g902, g890);
    let g905 = circuit_add(g771, g785);
    let g906 = circuit_add(g774, g788);
    let g907 = circuit_add(g725, g727);
    let g908 = circuit_add(g726, g728);
    let g909 = circuit_mul(g905, g907);
    let g910 = circuit_mul(g906, g908);
    let g911 = circuit_sub(g909, g910);
    let g912 = circuit_mul(g905, g908);
    let g913 = circuit_mul(g906, g907);
    let g914 = circuit_add(g912, g913);
    let g915 = circuit_sub(g911, g875);
    let g916 = circuit_sub(g914, g878);
    let g917 = circuit_sub(g915, g881);
    let g918 = circuit_sub(g916, g884);
    let g919 = circuit_add(g771, g799);
    let g920 = circuit_add(g774, g802);
    let g921 = circuit_add(g725, g729);
    let g922 = circuit_add(g726, g730);
    let g923 = circuit_mul(g919, g921);
    let g924 = circuit_mul(g920, g922);
    let g925 = circuit_sub(g923, g924);
    let g926 = circuit_mul(g919, g922);
    let g927 = circuit_mul(g920, g921);
    let g928 = circuit_add(g926, g927);
    let g929 = circuit_sub(g925, g875);
    let g930 = circuit_sub(g928, g878);
    let g931 = circuit_sub(g903, g904);
    let g932 = circuit_add(g903, g904);
    let g933 = circuit_add(g875, g931);
    let g934 = circuit_add(g878, g932);
    let g935 = circuit_sub(g887, g890);
    let g936 = circuit_add(g887, g890);
    let g937 = circuit_add(g917, g935);
    let g938 = circuit_add(g918, g936);
    let g939 = circuit_add(g929, g881);
    let g940 = circuit_add(g930, g884);
    let g941 = circuit_sub(g939, g887);
    let g942 = circuit_sub(g940, g890);
    let g943 = circuit_add(g713, g771);
    let g944 = circuit_add(g767, g774);
    let g945 = circuit_add(g778, g785);
    let g946 = circuit_add(g781, g788);
    let g947 = circuit_add(g792, g799);
    let g948 = circuit_add(g795, g802);
    let g949 = circuit_add(g713, g725);
    let g950 = circuit_add(g714, g726);
    let g951 = circuit_add(g715, g727);
    let g952 = circuit_add(g716, g728);
    let g953 = circuit_add(g717, g729);
    let g954 = circuit_add(g718, g730);
    let g955 = circuit_mul(g943, g949);
    let g956 = circuit_mul(g944, g950);
    let g957 = circuit_sub(g955, g956);
    let g958 = circuit_mul(g943, g950);
    let g959 = circuit_mul(g944, g949);
    let g960 = circuit_add(g958, g959);
    let g961 = circuit_mul(g945, g951);
    let g962 = circuit_mul(g946, g952);
    let g963 = circuit_sub(g961, g962);
    let g964 = circuit_mul(g945, g952);
    let g965 = circuit_mul(g946, g951);
    let g966 = circuit_add(g964, g965);
    let g967 = circuit_mul(g947, g953);
    let g968 = circuit_mul(g948, g954);
    let g969 = circuit_sub(g967, g968);
    let g970 = circuit_mul(g947, g954);
    let g971 = circuit_mul(g948, g953);
    let g972 = circuit_add(g970, g971);
    let g973 = circuit_add(g945, g947);
    let g974 = circuit_add(g946, g948);
    let g975 = circuit_add(g951, g953);
    let g976 = circuit_add(g952, g954);
    let g977 = circuit_mul(g973, g975);
    let g978 = circuit_mul(g974, g976);
    let g979 = circuit_sub(g977, g978);
    let g980 = circuit_mul(g973, g976);
    let g981 = circuit_mul(g974, g975);
    let g982 = circuit_add(g980, g981);
    let g983 = circuit_sub(g979, g963);
    let g984 = circuit_sub(g982, g966);
    let g985 = circuit_sub(g983, g969);
    let g986 = circuit_sub(g984, g972);
    let g987 = circuit_add(g943, g945);
    let g988 = circuit_add(g944, g946);
    let g989 = circuit_add(g949, g951);
    let g990 = circuit_add(g950, g952);
    let g991 = circuit_mul(g987, g989);
    let g992 = circuit_mul(g988, g990);
    let g993 = circuit_sub(g991, g992);
    let g994 = circuit_mul(g987, g990);
    let g995 = circuit_mul(g988, g989);
    let g996 = circuit_add(g994, g995);
    let g997 = circuit_sub(g993, g957);
    let g998 = circuit_sub(g996, g960);
    let g999 = circuit_sub(g997, g963);
    let g1000 = circuit_sub(g998, g966);
    let g1001 = circuit_add(g943, g947);
    let g1002 = circuit_add(g944, g948);
    let g1003 = circuit_add(g949, g953);
    let g1004 = circuit_add(g950, g954);
    let g1005 = circuit_mul(g1001, g1003);
    let g1006 = circuit_mul(g1002, g1004);
    let g1007 = circuit_sub(g1005, g1006);
    let g1008 = circuit_mul(g1001, g1004);
    let g1009 = circuit_mul(g1002, g1003);
    let g1010 = circuit_add(g1008, g1009);
    let g1011 = circuit_sub(g1007, g957);
    let g1012 = circuit_sub(g1010, g960);
    let g1013 = circuit_sub(g985, g986);
    let g1014 = circuit_add(g985, g986);
    let g1015 = circuit_add(g957, g1013);
    let g1016 = circuit_add(g960, g1014);
    let g1017 = circuit_sub(g969, g972);
    let g1018 = circuit_add(g969, g972);
    let g1019 = circuit_add(g999, g1017);
    let g1020 = circuit_add(g1000, g1018);
    let g1021 = circuit_add(g1011, g963);
    let g1022 = circuit_add(g1012, g966);
    let g1023 = circuit_sub(g1021, g969);
    let g1024 = circuit_sub(g1022, g972);
    let g1025 = circuit_sub(g941, g942);
    let g1026 = circuit_add(g941, g942);
    let g1027 = circuit_add(g863, g1025);
    let g1028 = circuit_add(g864, g1026);
    let g1029 = circuit_add(g867, g933);
    let g1030 = circuit_add(g868, g934);
    let g1031 = circuit_add(g871, g937);
    let g1032 = circuit_add(g872, g938);
    let g1033 = circuit_sub(g1015, g863);
    let g1034 = circuit_sub(g1016, g864);
    let g1035 = circuit_sub(g1019, g867);
    let g1036 = circuit_sub(g1020, g868);
    let g1037 = circuit_sub(g1023, g871);
    let g1038 = circuit_sub(g1024, g872);
    let g1039 = circuit_sub(g1033, g933);
    let g1040 = circuit_sub(g1034, g934);
    let g1041 = circuit_sub(g1035, g937);
    let g1042 = circuit_sub(g1036, g938);
    let g1043 = circuit_sub(g1037, g941);
    let g1044 = circuit_sub(g1038, g942);
    let outputs = (g1027, g1028, g1039, g1040, g1029, g1030, g1041, g1042, g1031, g1032, g1043, g1044)
        .new_inputs()
        .next(f.c0.a)
        .next(f.c0.b)
        .next(f.c1.a)
        .next(f.c1.b)
        .next(f.c2.a)
        .next(f.c2.b)
        .next(f.c3.a)
        .next(f.c3.b)
        .next(f.c4.a)
        .next(f.c4.b)
        .next(f.c5.a)
        .next(f.c5.b)
        .next(u384 { limb0: 0x0, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .next(u384 { limb0: 0x63e7813d8d0775ed92235fb8, limb1: 0x7b2443d784bab9c4f67ea53d, limb2: 0x202c0d1f0fd603fd3cbd5f4f, limb3: 0x1904d3bf02bb0667c231beb4 })
        .next(u384 { limb0: 0x4d6c7ec22cf78a126ddc4af3, limb1: 0xec0c8ec971f63c5f282d5ac1, limb2: 0x231f9fb854a14787b6c7b36f, limb3: 0xfc3e2b36c4e03288e9e902 })
        .next(u384 { limb0: 0x4f49fffd8bfd00000000aaac, limb1: 0x897d29650fb85f9b409427eb, limb2: 0x63d4de85aa0d857d89759ad4, limb3: 0x1a0111ea397fe699ec024086 })
        .next(u384 { limb0: 0x72ec05f4c81084fbede3cc09, limb1: 0x77f76e17009241c5ee67992f, limb2: 0x6bd17ffe48395dabc2d3435e, limb3: 0x6af0e0437ff400b6831e36d })
        .next(u384 { limb0: 0x4f49fffd8bfd00000000aaad, limb1: 0x897d29650fb85f9b409427eb, limb2: 0x63d4de85aa0d857d89759ad4, limb3: 0x1a0111ea397fe699ec024086 })
        .next(u384 { limb0: 0x257f87329b18fae980078116, limb1: 0x8beadf4d8e9c0566c63a3e6e, limb2: 0x48b1e045f39816240c0b8fee, limb3: 0x5b2cfd9013a5fd8df47fa6b })
        .next(u384 { limb0: 0x8bd478cd1ee605167ff82995, limb1: 0xdb45f3536814f0bd5871c190, limb2: 0xfa99cc9170df3560e77982d0, limb3: 0x144e4211384586c16bd3ad4a })
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g1027);
    let o1 = outputs.get_output(g1028);
    let o2 = outputs.get_output(g1039);
    let o3 = outputs.get_output(g1040);
    let o4 = outputs.get_output(g1029);
    let o5 = outputs.get_output(g1030);
    let o6 = outputs.get_output(g1041);
    let o7 = outputs.get_output(g1042);
    let o8 = outputs.get_output(g1031);
    let o9 = outputs.get_output(g1032);
    let o10 = outputs.get_output(g1043);
    let o11 = outputs.get_output(g1044);
    BoxTrait::new(F12V { c0: F2 { a: o0, b: o1 }, c1: F2 { a: o2, b: o3 }, c2: F2 { a: o4, b: o5 }, c3: F2 { a: o6, b: o7 }, c4: F2 { a: o8, b: o9 }, c5: F2 { a: o10, b: o11 } })
}
#[inline(never)]
fn cyc1(f: F12) -> F12 {
    core::internal::revoke_ap_tracking();
    let f = f.unbox();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let in4 = CircuitElement::<CircuitInput<4>> {};
    let in5 = CircuitElement::<CircuitInput<5>> {};
    let in6 = CircuitElement::<CircuitInput<6>> {};
    let in7 = CircuitElement::<CircuitInput<7>> {};
    let in8 = CircuitElement::<CircuitInput<8>> {};
    let in9 = CircuitElement::<CircuitInput<9>> {};
    let in10 = CircuitElement::<CircuitInput<10>> {};
    let in11 = CircuitElement::<CircuitInput<11>> {};
    let g0 = circuit_mul(in0, in1);
    let g1 = circuit_add(in0, in1);
    let g2 = circuit_sub(in0, in1);
    let g3 = circuit_mul(g1, g2);
    let g4 = circuit_add(g0, g0);
    let g5 = circuit_mul(in6, in7);
    let g6 = circuit_add(in6, in7);
    let g7 = circuit_sub(in6, in7);
    let g8 = circuit_mul(g6, g7);
    let g9 = circuit_add(g5, g5);
    let g10 = circuit_mul(in0, in6);
    let g11 = circuit_mul(in1, in7);
    let g12 = circuit_sub(g10, g11);
    let g13 = circuit_mul(in0, in7);
    let g14 = circuit_mul(in1, in6);
    let g15 = circuit_add(g13, g14);
    let g16 = circuit_sub(g8, g9);
    let g17 = circuit_add(g8, g9);
    let g18 = circuit_add(g3, g16);
    let g19 = circuit_add(g4, g17);
    let g20 = circuit_add(g12, g12);
    let g21 = circuit_add(g15, g15);
    let g22 = circuit_mul(in2, in3);
    let g23 = circuit_add(in2, in3);
    let g24 = circuit_sub(in2, in3);
    let g25 = circuit_mul(g23, g24);
    let g26 = circuit_add(g22, g22);
    let g27 = circuit_mul(in8, in9);
    let g28 = circuit_add(in8, in9);
    let g29 = circuit_sub(in8, in9);
    let g30 = circuit_mul(g28, g29);
    let g31 = circuit_add(g27, g27);
    let g32 = circuit_mul(in2, in8);
    let g33 = circuit_mul(in3, in9);
    let g34 = circuit_sub(g32, g33);
    let g35 = circuit_mul(in2, in9);
    let g36 = circuit_mul(in3, in8);
    let g37 = circuit_add(g35, g36);
    let g38 = circuit_sub(g30, g31);
    let g39 = circuit_add(g30, g31);
    let g40 = circuit_add(g25, g38);
    let g41 = circuit_add(g26, g39);
    let g42 = circuit_add(g34, g34);
    let g43 = circuit_add(g37, g37);
    let g44 = circuit_mul(in4, in5);
    let g45 = circuit_add(in4, in5);
    let g46 = circuit_sub(in4, in5);
    let g47 = circuit_mul(g45, g46);
    let g48 = circuit_add(g44, g44);
    let g49 = circuit_mul(in10, in11);
    let g50 = circuit_add(in10, in11);
    let g51 = circuit_sub(in10, in11);
    let g52 = circuit_mul(g50, g51);
    let g53 = circuit_add(g49, g49);
    let g54 = circuit_mul(in4, in10);
    let g55 = circuit_mul(in5, in11);
    let g56 = circuit_sub(g54, g55);
    let g57 = circuit_mul(in4, in11);
    let g58 = circuit_mul(in5, in10);
    let g59 = circuit_add(g57, g58);
    let g60 = circuit_sub(g52, g53);
    let g61 = circuit_add(g52, g53);
    let g62 = circuit_add(g47, g60);
    let g63 = circuit_add(g48, g61);
    let g64 = circuit_add(g56, g56);
    let g65 = circuit_add(g59, g59);
    let g66 = circuit_sub(g64, g65);
    let g67 = circuit_add(g64, g65);
    let g68 = circuit_sub(g18, in0);
    let g69 = circuit_sub(g19, in1);
    let g70 = circuit_add(g68, g68);
    let g71 = circuit_add(g69, g69);
    let g72 = circuit_add(g70, g18);
    let g73 = circuit_add(g71, g19);
    let g74 = circuit_add(g66, in2);
    let g75 = circuit_add(g67, in3);
    let g76 = circuit_add(g74, g74);
    let g77 = circuit_add(g75, g75);
    let g78 = circuit_add(g76, g66);
    let g79 = circuit_add(g77, g67);
    let g80 = circuit_sub(g40, in4);
    let g81 = circuit_sub(g41, in5);
    let g82 = circuit_add(g80, g80);
    let g83 = circuit_add(g81, g81);
    let g84 = circuit_add(g82, g40);
    let g85 = circuit_add(g83, g41);
    let g86 = circuit_add(g20, in6);
    let g87 = circuit_add(g21, in7);
    let g88 = circuit_add(g86, g86);
    let g89 = circuit_add(g87, g87);
    let g90 = circuit_add(g88, g20);
    let g91 = circuit_add(g89, g21);
    let g92 = circuit_sub(g62, in8);
    let g93 = circuit_sub(g63, in9);
    let g94 = circuit_add(g92, g92);
    let g95 = circuit_add(g93, g93);
    let g96 = circuit_add(g94, g62);
    let g97 = circuit_add(g95, g63);
    let g98 = circuit_add(g42, in10);
    let g99 = circuit_add(g43, in11);
    let g100 = circuit_add(g98, g98);
    let g101 = circuit_add(g99, g99);
    let g102 = circuit_add(g100, g42);
    let g103 = circuit_add(g101, g43);
    let outputs = (g72, g73, g78, g79, g84, g85, g90, g91, g96, g97, g102, g103)
        .new_inputs()
        .next(f.c0.a)
        .next(f.c0.b)
        .next(f.c1.a)
        .next(f.c1.b)
        .next(f.c2.a)
        .next(f.c2.b)
        .next(f.c3.a)
        .next(f.c3.b)
        .next(f.c4.a)
        .next(f.c4.b)
        .next(f.c5.a)
        .next(f.c5.b)
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g72);
    let o1 = outputs.get_output(g73);
    let o2 = outputs.get_output(g78);
    let o3 = outputs.get_output(g79);
    let o4 = outputs.get_output(g84);
    let o5 = outputs.get_output(g85);
    let o6 = outputs.get_output(g90);
    let o7 = outputs.get_output(g91);
    let o8 = outputs.get_output(g96);
    let o9 = outputs.get_output(g97);
    let o10 = outputs.get_output(g102);
    let o11 = outputs.get_output(g103);
    BoxTrait::new(F12V { c0: F2 { a: o0, b: o1 }, c1: F2 { a: o2, b: o3 }, c2: F2 { a: o4, b: o5 }, c3: F2 { a: o6, b: o7 }, c4: F2 { a: o8, b: o9 }, c5: F2 { a: o10, b: o11 } })
}
#[inline(never)]
fn ksq1(g: K4) -> K4 {
    core::internal::revoke_ap_tracking();
    let g = g.unbox();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let in4 = CircuitElement::<CircuitInput<4>> {};
    let in5 = CircuitElement::<CircuitInput<5>> {};
    let in6 = CircuitElement::<CircuitInput<6>> {};
    let in7 = CircuitElement::<CircuitInput<7>> {};
    let g0 = circuit_mul(in0, in1);
    let g1 = circuit_add(in0, in1);
    let g2 = circuit_sub(in0, in1);
    let g3 = circuit_mul(g1, g2);
    let g4 = circuit_add(g0, g0);
    let g5 = circuit_mul(in6, in7);
    let g6 = circuit_add(in6, in7);
    let g7 = circuit_sub(in6, in7);
    let g8 = circuit_mul(g6, g7);
    let g9 = circuit_add(g5, g5);
    let g10 = circuit_mul(in4, in5);
    let g11 = circuit_add(in4, in5);
    let g12 = circuit_sub(in4, in5);
    let g13 = circuit_mul(g11, g12);
    let g14 = circuit_add(g10, g10);
    let g15 = circuit_mul(in2, in3);
    let g16 = circuit_add(in2, in3);
    let g17 = circuit_sub(in2, in3);
    let g18 = circuit_mul(g16, g17);
    let g19 = circuit_add(g15, g15);
    let g20 = circuit_mul(in0, in6);
    let g21 = circuit_mul(in1, in7);
    let g22 = circuit_sub(g20, g21);
    let g23 = circuit_mul(in0, in7);
    let g24 = circuit_mul(in1, in6);
    let g25 = circuit_add(g23, g24);
    let g26 = circuit_add(g22, g22);
    let g27 = circuit_add(g25, g25);
    let g28 = circuit_sub(g26, g27);
    let g29 = circuit_add(g26, g27);
    let g30 = circuit_add(g28, in4);
    let g31 = circuit_add(g29, in5);
    let g32 = circuit_add(g30, g30);
    let g33 = circuit_add(g31, g31);
    let g34 = circuit_add(g32, g28);
    let g35 = circuit_add(g33, g29);
    let g36 = circuit_sub(g8, g9);
    let g37 = circuit_add(g8, g9);
    let g38 = circuit_add(g3, g36);
    let g39 = circuit_add(g4, g37);
    let g40 = circuit_sub(g38, in2);
    let g41 = circuit_sub(g39, in3);
    let g42 = circuit_add(g40, g40);
    let g43 = circuit_add(g41, g41);
    let g44 = circuit_add(g42, g38);
    let g45 = circuit_add(g43, g39);
    let g46 = circuit_sub(g18, g19);
    let g47 = circuit_add(g18, g19);
    let g48 = circuit_add(g13, g46);
    let g49 = circuit_add(g14, g47);
    let g50 = circuit_sub(g48, in0);
    let g51 = circuit_sub(g49, in1);
    let g52 = circuit_add(g50, g50);
    let g53 = circuit_add(g51, g51);
    let g54 = circuit_add(g52, g48);
    let g55 = circuit_add(g53, g49);
    let g56 = circuit_mul(in2, in4);
    let g57 = circuit_mul(in3, in5);
    let g58 = circuit_sub(g56, g57);
    let g59 = circuit_mul(in2, in5);
    let g60 = circuit_mul(in3, in4);
    let g61 = circuit_add(g59, g60);
    let g62 = circuit_add(g58, g58);
    let g63 = circuit_add(g61, g61);
    let g64 = circuit_add(g62, in6);
    let g65 = circuit_add(g63, in7);
    let g66 = circuit_add(g64, g64);
    let g67 = circuit_add(g65, g65);
    let g68 = circuit_add(g66, g62);
    let g69 = circuit_add(g67, g63);
    let outputs = (g54, g55, g44, g45, g34, g35, g68, g69)
        .new_inputs()
        .next(g.g1.a)
        .next(g.g1.b)
        .next(g.g2.a)
        .next(g.g2.b)
        .next(g.g3.a)
        .next(g.g3.b)
        .next(g.g5.a)
        .next(g.g5.b)
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g54);
    let o1 = outputs.get_output(g55);
    let o2 = outputs.get_output(g44);
    let o3 = outputs.get_output(g45);
    let o4 = outputs.get_output(g34);
    let o5 = outputs.get_output(g35);
    let o6 = outputs.get_output(g68);
    let o7 = outputs.get_output(g69);
    BoxTrait::new(K4V { g1: F2 { a: o0, b: o1 }, g2: F2 { a: o2, b: o3 }, g3: F2 { a: o4, b: o5 }, g5: F2 { a: o6, b: o7 } })
}
#[inline(never)]
fn ksq4(g: K4) -> K4 {
    core::internal::revoke_ap_tracking();
    let g = g.unbox();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let in4 = CircuitElement::<CircuitInput<4>> {};
    let in5 = CircuitElement::<CircuitInput<5>> {};
    let in6 = CircuitElement::<CircuitInput<6>> {};
    let in7 = CircuitElement::<CircuitInput<7>> {};
    let g0 = circuit_mul(in0, in1);
    let g1 = circuit_add(in0, in1);
    let g2 = circuit_sub(in0, in1);
    let g3 = circuit_mul(g1, g2);
    let g4 = circuit_add(g0, g0);
    let g5 = circuit_mul(in6, in7);
    let g6 = circuit_add(in6, in7);
    let g7 = circuit_sub(in6, in7);
    let g8 = circuit_mul(g6, g7);
    let g9 = circuit_add(g5, g5);
    let g10 = circuit_mul(in4, in5);
    let g11 = circuit_add(in4, in5);
    let g12 = circuit_sub(in4, in5);
    let g13 = circuit_mul(g11, g12);
    let g14 = circuit_add(g10, g10);
    let g15 = circuit_mul(in2, in3);
    let g16 = circuit_add(in2, in3);
    let g17 = circuit_sub(in2, in3);
    let g18 = circuit_mul(g16, g17);
    let g19 = circuit_add(g15, g15);
    let g20 = circuit_mul(in0, in6);
    let g21 = circuit_mul(in1, in7);
    let g22 = circuit_sub(g20, g21);
    let g23 = circuit_mul(in0, in7);
    let g24 = circuit_mul(in1, in6);
    let g25 = circuit_add(g23, g24);
    let g26 = circuit_add(g22, g22);
    let g27 = circuit_add(g25, g25);
    let g28 = circuit_sub(g26, g27);
    let g29 = circuit_add(g26, g27);
    let g30 = circuit_add(g28, in4);
    let g31 = circuit_add(g29, in5);
    let g32 = circuit_add(g30, g30);
    let g33 = circuit_add(g31, g31);
    let g34 = circuit_add(g32, g28);
    let g35 = circuit_add(g33, g29);
    let g36 = circuit_sub(g8, g9);
    let g37 = circuit_add(g8, g9);
    let g38 = circuit_add(g3, g36);
    let g39 = circuit_add(g4, g37);
    let g40 = circuit_sub(g38, in2);
    let g41 = circuit_sub(g39, in3);
    let g42 = circuit_add(g40, g40);
    let g43 = circuit_add(g41, g41);
    let g44 = circuit_add(g42, g38);
    let g45 = circuit_add(g43, g39);
    let g46 = circuit_sub(g18, g19);
    let g47 = circuit_add(g18, g19);
    let g48 = circuit_add(g13, g46);
    let g49 = circuit_add(g14, g47);
    let g50 = circuit_sub(g48, in0);
    let g51 = circuit_sub(g49, in1);
    let g52 = circuit_add(g50, g50);
    let g53 = circuit_add(g51, g51);
    let g54 = circuit_add(g52, g48);
    let g55 = circuit_add(g53, g49);
    let g56 = circuit_mul(in2, in4);
    let g57 = circuit_mul(in3, in5);
    let g58 = circuit_sub(g56, g57);
    let g59 = circuit_mul(in2, in5);
    let g60 = circuit_mul(in3, in4);
    let g61 = circuit_add(g59, g60);
    let g62 = circuit_add(g58, g58);
    let g63 = circuit_add(g61, g61);
    let g64 = circuit_add(g62, in6);
    let g65 = circuit_add(g63, in7);
    let g66 = circuit_add(g64, g64);
    let g67 = circuit_add(g65, g65);
    let g68 = circuit_add(g66, g62);
    let g69 = circuit_add(g67, g63);
    let g70 = circuit_mul(g54, g55);
    let g71 = circuit_add(g54, g55);
    let g72 = circuit_sub(g54, g55);
    let g73 = circuit_mul(g71, g72);
    let g74 = circuit_add(g70, g70);
    let g75 = circuit_mul(g68, g69);
    let g76 = circuit_add(g68, g69);
    let g77 = circuit_sub(g68, g69);
    let g78 = circuit_mul(g76, g77);
    let g79 = circuit_add(g75, g75);
    let g80 = circuit_mul(g34, g35);
    let g81 = circuit_add(g34, g35);
    let g82 = circuit_sub(g34, g35);
    let g83 = circuit_mul(g81, g82);
    let g84 = circuit_add(g80, g80);
    let g85 = circuit_mul(g44, g45);
    let g86 = circuit_add(g44, g45);
    let g87 = circuit_sub(g44, g45);
    let g88 = circuit_mul(g86, g87);
    let g89 = circuit_add(g85, g85);
    let g90 = circuit_mul(g54, g68);
    let g91 = circuit_mul(g55, g69);
    let g92 = circuit_sub(g90, g91);
    let g93 = circuit_mul(g54, g69);
    let g94 = circuit_mul(g55, g68);
    let g95 = circuit_add(g93, g94);
    let g96 = circuit_add(g92, g92);
    let g97 = circuit_add(g95, g95);
    let g98 = circuit_sub(g96, g97);
    let g99 = circuit_add(g96, g97);
    let g100 = circuit_add(g98, g34);
    let g101 = circuit_add(g99, g35);
    let g102 = circuit_add(g100, g100);
    let g103 = circuit_add(g101, g101);
    let g104 = circuit_add(g102, g98);
    let g105 = circuit_add(g103, g99);
    let g106 = circuit_sub(g78, g79);
    let g107 = circuit_add(g78, g79);
    let g108 = circuit_add(g73, g106);
    let g109 = circuit_add(g74, g107);
    let g110 = circuit_sub(g108, g44);
    let g111 = circuit_sub(g109, g45);
    let g112 = circuit_add(g110, g110);
    let g113 = circuit_add(g111, g111);
    let g114 = circuit_add(g112, g108);
    let g115 = circuit_add(g113, g109);
    let g116 = circuit_sub(g88, g89);
    let g117 = circuit_add(g88, g89);
    let g118 = circuit_add(g83, g116);
    let g119 = circuit_add(g84, g117);
    let g120 = circuit_sub(g118, g54);
    let g121 = circuit_sub(g119, g55);
    let g122 = circuit_add(g120, g120);
    let g123 = circuit_add(g121, g121);
    let g124 = circuit_add(g122, g118);
    let g125 = circuit_add(g123, g119);
    let g126 = circuit_mul(g44, g34);
    let g127 = circuit_mul(g45, g35);
    let g128 = circuit_sub(g126, g127);
    let g129 = circuit_mul(g44, g35);
    let g130 = circuit_mul(g45, g34);
    let g131 = circuit_add(g129, g130);
    let g132 = circuit_add(g128, g128);
    let g133 = circuit_add(g131, g131);
    let g134 = circuit_add(g132, g68);
    let g135 = circuit_add(g133, g69);
    let g136 = circuit_add(g134, g134);
    let g137 = circuit_add(g135, g135);
    let g138 = circuit_add(g136, g132);
    let g139 = circuit_add(g137, g133);
    let g140 = circuit_mul(g124, g125);
    let g141 = circuit_add(g124, g125);
    let g142 = circuit_sub(g124, g125);
    let g143 = circuit_mul(g141, g142);
    let g144 = circuit_add(g140, g140);
    let g145 = circuit_mul(g138, g139);
    let g146 = circuit_add(g138, g139);
    let g147 = circuit_sub(g138, g139);
    let g148 = circuit_mul(g146, g147);
    let g149 = circuit_add(g145, g145);
    let g150 = circuit_mul(g104, g105);
    let g151 = circuit_add(g104, g105);
    let g152 = circuit_sub(g104, g105);
    let g153 = circuit_mul(g151, g152);
    let g154 = circuit_add(g150, g150);
    let g155 = circuit_mul(g114, g115);
    let g156 = circuit_add(g114, g115);
    let g157 = circuit_sub(g114, g115);
    let g158 = circuit_mul(g156, g157);
    let g159 = circuit_add(g155, g155);
    let g160 = circuit_mul(g124, g138);
    let g161 = circuit_mul(g125, g139);
    let g162 = circuit_sub(g160, g161);
    let g163 = circuit_mul(g124, g139);
    let g164 = circuit_mul(g125, g138);
    let g165 = circuit_add(g163, g164);
    let g166 = circuit_add(g162, g162);
    let g167 = circuit_add(g165, g165);
    let g168 = circuit_sub(g166, g167);
    let g169 = circuit_add(g166, g167);
    let g170 = circuit_add(g168, g104);
    let g171 = circuit_add(g169, g105);
    let g172 = circuit_add(g170, g170);
    let g173 = circuit_add(g171, g171);
    let g174 = circuit_add(g172, g168);
    let g175 = circuit_add(g173, g169);
    let g176 = circuit_sub(g148, g149);
    let g177 = circuit_add(g148, g149);
    let g178 = circuit_add(g143, g176);
    let g179 = circuit_add(g144, g177);
    let g180 = circuit_sub(g178, g114);
    let g181 = circuit_sub(g179, g115);
    let g182 = circuit_add(g180, g180);
    let g183 = circuit_add(g181, g181);
    let g184 = circuit_add(g182, g178);
    let g185 = circuit_add(g183, g179);
    let g186 = circuit_sub(g158, g159);
    let g187 = circuit_add(g158, g159);
    let g188 = circuit_add(g153, g186);
    let g189 = circuit_add(g154, g187);
    let g190 = circuit_sub(g188, g124);
    let g191 = circuit_sub(g189, g125);
    let g192 = circuit_add(g190, g190);
    let g193 = circuit_add(g191, g191);
    let g194 = circuit_add(g192, g188);
    let g195 = circuit_add(g193, g189);
    let g196 = circuit_mul(g114, g104);
    let g197 = circuit_mul(g115, g105);
    let g198 = circuit_sub(g196, g197);
    let g199 = circuit_mul(g114, g105);
    let g200 = circuit_mul(g115, g104);
    let g201 = circuit_add(g199, g200);
    let g202 = circuit_add(g198, g198);
    let g203 = circuit_add(g201, g201);
    let g204 = circuit_add(g202, g138);
    let g205 = circuit_add(g203, g139);
    let g206 = circuit_add(g204, g204);
    let g207 = circuit_add(g205, g205);
    let g208 = circuit_add(g206, g202);
    let g209 = circuit_add(g207, g203);
    let g210 = circuit_mul(g194, g195);
    let g211 = circuit_add(g194, g195);
    let g212 = circuit_sub(g194, g195);
    let g213 = circuit_mul(g211, g212);
    let g214 = circuit_add(g210, g210);
    let g215 = circuit_mul(g208, g209);
    let g216 = circuit_add(g208, g209);
    let g217 = circuit_sub(g208, g209);
    let g218 = circuit_mul(g216, g217);
    let g219 = circuit_add(g215, g215);
    let g220 = circuit_mul(g174, g175);
    let g221 = circuit_add(g174, g175);
    let g222 = circuit_sub(g174, g175);
    let g223 = circuit_mul(g221, g222);
    let g224 = circuit_add(g220, g220);
    let g225 = circuit_mul(g184, g185);
    let g226 = circuit_add(g184, g185);
    let g227 = circuit_sub(g184, g185);
    let g228 = circuit_mul(g226, g227);
    let g229 = circuit_add(g225, g225);
    let g230 = circuit_mul(g194, g208);
    let g231 = circuit_mul(g195, g209);
    let g232 = circuit_sub(g230, g231);
    let g233 = circuit_mul(g194, g209);
    let g234 = circuit_mul(g195, g208);
    let g235 = circuit_add(g233, g234);
    let g236 = circuit_add(g232, g232);
    let g237 = circuit_add(g235, g235);
    let g238 = circuit_sub(g236, g237);
    let g239 = circuit_add(g236, g237);
    let g240 = circuit_add(g238, g174);
    let g241 = circuit_add(g239, g175);
    let g242 = circuit_add(g240, g240);
    let g243 = circuit_add(g241, g241);
    let g244 = circuit_add(g242, g238);
    let g245 = circuit_add(g243, g239);
    let g246 = circuit_sub(g218, g219);
    let g247 = circuit_add(g218, g219);
    let g248 = circuit_add(g213, g246);
    let g249 = circuit_add(g214, g247);
    let g250 = circuit_sub(g248, g184);
    let g251 = circuit_sub(g249, g185);
    let g252 = circuit_add(g250, g250);
    let g253 = circuit_add(g251, g251);
    let g254 = circuit_add(g252, g248);
    let g255 = circuit_add(g253, g249);
    let g256 = circuit_sub(g228, g229);
    let g257 = circuit_add(g228, g229);
    let g258 = circuit_add(g223, g256);
    let g259 = circuit_add(g224, g257);
    let g260 = circuit_sub(g258, g194);
    let g261 = circuit_sub(g259, g195);
    let g262 = circuit_add(g260, g260);
    let g263 = circuit_add(g261, g261);
    let g264 = circuit_add(g262, g258);
    let g265 = circuit_add(g263, g259);
    let g266 = circuit_mul(g184, g174);
    let g267 = circuit_mul(g185, g175);
    let g268 = circuit_sub(g266, g267);
    let g269 = circuit_mul(g184, g175);
    let g270 = circuit_mul(g185, g174);
    let g271 = circuit_add(g269, g270);
    let g272 = circuit_add(g268, g268);
    let g273 = circuit_add(g271, g271);
    let g274 = circuit_add(g272, g208);
    let g275 = circuit_add(g273, g209);
    let g276 = circuit_add(g274, g274);
    let g277 = circuit_add(g275, g275);
    let g278 = circuit_add(g276, g272);
    let g279 = circuit_add(g277, g273);
    let outputs = (g264, g265, g254, g255, g244, g245, g278, g279)
        .new_inputs()
        .next(g.g1.a)
        .next(g.g1.b)
        .next(g.g2.a)
        .next(g.g2.b)
        .next(g.g3.a)
        .next(g.g3.b)
        .next(g.g5.a)
        .next(g.g5.b)
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g264);
    let o1 = outputs.get_output(g265);
    let o2 = outputs.get_output(g254);
    let o3 = outputs.get_output(g255);
    let o4 = outputs.get_output(g244);
    let o5 = outputs.get_output(g245);
    let o6 = outputs.get_output(g278);
    let o7 = outputs.get_output(g279);
    BoxTrait::new(K4V { g1: F2 { a: o0, b: o1 }, g2: F2 { a: o2, b: o3 }, g3: F2 { a: o4, b: o5 }, g5: F2 { a: o6, b: o7 } })
}
#[inline(never)]
fn kdec(g: K4) -> Option<F12> {
    core::internal::revoke_ap_tracking();
    let g = g.unbox();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let in4 = CircuitElement::<CircuitInput<4>> {};
    let in5 = CircuitElement::<CircuitInput<5>> {};
    let in6 = CircuitElement::<CircuitInput<6>> {};
    let in7 = CircuitElement::<CircuitInput<7>> {};
    let in8 = CircuitElement::<CircuitInput<8>> {};
    let in9 = CircuitElement::<CircuitInput<9>> {};
    let g0 = circuit_mul(in0, in1);
    let g1 = circuit_add(in0, in1);
    let g2 = circuit_sub(in0, in1);
    let g3 = circuit_mul(g1, g2);
    let g4 = circuit_add(g0, g0);
    let g5 = circuit_mul(in6, in7);
    let g6 = circuit_add(in6, in7);
    let g7 = circuit_sub(in6, in7);
    let g8 = circuit_mul(g6, g7);
    let g9 = circuit_add(g5, g5);
    let g10 = circuit_sub(g8, g9);
    let g11 = circuit_add(g8, g9);
    let g12 = circuit_sub(g3, in2);
    let g13 = circuit_sub(g4, in3);
    let g14 = circuit_add(g12, g12);
    let g15 = circuit_add(g13, g13);
    let g16 = circuit_add(g14, g3);
    let g17 = circuit_add(g15, g4);
    let g18 = circuit_add(g10, g16);
    let g19 = circuit_add(g11, g17);
    let g20 = circuit_add(in4, in4);
    let g21 = circuit_add(in5, in5);
    let g22 = circuit_add(g20, g20);
    let g23 = circuit_add(g21, g21);
    let g24 = circuit_mul(g22, g22);
    let g25 = circuit_mul(g23, g23);
    let g26 = circuit_add(g24, g25);
    let g27 = circuit_inverse(g26);
    let g28 = circuit_mul(g22, g27);
    let g29 = circuit_mul(g23, g27);
    let g30 = circuit_sub(in8, g29);
    let g31 = circuit_mul(g18, g28);
    let g32 = circuit_mul(g19, g30);
    let g33 = circuit_sub(g31, g32);
    let g34 = circuit_mul(g18, g30);
    let g35 = circuit_mul(g19, g28);
    let g36 = circuit_add(g34, g35);
    let g37 = circuit_mul(in2, in0);
    let g38 = circuit_mul(in3, in1);
    let g39 = circuit_sub(g37, g38);
    let g40 = circuit_mul(in2, in1);
    let g41 = circuit_mul(in3, in0);
    let g42 = circuit_add(g40, g41);
    let g43 = circuit_mul(g33, g36);
    let g44 = circuit_add(g33, g36);
    let g45 = circuit_sub(g33, g36);
    let g46 = circuit_mul(g44, g45);
    let g47 = circuit_add(g43, g43);
    let g48 = circuit_sub(g46, g39);
    let g49 = circuit_sub(g47, g42);
    let g50 = circuit_add(g48, g48);
    let g51 = circuit_add(g49, g49);
    let g52 = circuit_sub(g50, g39);
    let g53 = circuit_sub(g51, g42);
    let g54 = circuit_mul(in4, in6);
    let g55 = circuit_mul(in5, in7);
    let g56 = circuit_sub(g54, g55);
    let g57 = circuit_mul(in4, in7);
    let g58 = circuit_mul(in5, in6);
    let g59 = circuit_add(g57, g58);
    let g60 = circuit_add(g52, g56);
    let g61 = circuit_add(g53, g59);
    let g62 = circuit_sub(g60, g61);
    let g63 = circuit_add(g60, g61);
    let g64 = circuit_add(g62, in9);
    let outputs = (g64, g63, in4, in5, in0, in1, g33, g36, in2, in3, in6, in7)
        .new_inputs()
        .next(g.g1.a)
        .next(g.g1.b)
        .next(g.g2.a)
        .next(g.g2.b)
        .next(g.g3.a)
        .next(g.g3.b)
        .next(g.g5.a)
        .next(g.g5.b)
        .next(u384 { limb0: 0x0, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .next(u384 { limb0: 0x1, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .done()
        .eval(modulus());
    let outputs = match outputs {
        Result::Ok(o) => o,
        Result::Err(_) => { return None; },
    };
    let o0 = outputs.get_output(g64);
    let o1 = outputs.get_output(g63);
    let o2 = outputs.get_output(in4);
    let o3 = outputs.get_output(in5);
    let o4 = outputs.get_output(in0);
    let o5 = outputs.get_output(in1);
    let o6 = outputs.get_output(g33);
    let o7 = outputs.get_output(g36);
    let o8 = outputs.get_output(in2);
    let o9 = outputs.get_output(in3);
    let o10 = outputs.get_output(in6);
    let o11 = outputs.get_output(in7);
    Some(BoxTrait::new(F12V { c0: F2 { a: o0, b: o1 }, c1: F2 { a: o2, b: o3 }, c2: F2 { a: o4, b: o5 }, c3: F2 { a: o6, b: o7 }, c4: F2 { a: o8, b: o9 }, c5: F2 { a: o10, b: o11 } }))
}
#[inline(never)]
fn miller_dbl_sq(f: F12, t: G2, p: G1) -> (F12, G2) {
    core::internal::revoke_ap_tracking();
    let f = f.unbox();
    let t = t.unbox();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let in4 = CircuitElement::<CircuitInput<4>> {};
    let in5 = CircuitElement::<CircuitInput<5>> {};
    let in6 = CircuitElement::<CircuitInput<6>> {};
    let in7 = CircuitElement::<CircuitInput<7>> {};
    let in8 = CircuitElement::<CircuitInput<8>> {};
    let in9 = CircuitElement::<CircuitInput<9>> {};
    let in10 = CircuitElement::<CircuitInput<10>> {};
    let in11 = CircuitElement::<CircuitInput<11>> {};
    let in12 = CircuitElement::<CircuitInput<12>> {};
    let in13 = CircuitElement::<CircuitInput<13>> {};
    let in14 = CircuitElement::<CircuitInput<14>> {};
    let in15 = CircuitElement::<CircuitInput<15>> {};
    let in16 = CircuitElement::<CircuitInput<16>> {};
    let in17 = CircuitElement::<CircuitInput<17>> {};
    let in18 = CircuitElement::<CircuitInput<18>> {};
    let in19 = CircuitElement::<CircuitInput<19>> {};
    let g0 = circuit_mul(in0, in2);
    let g1 = circuit_mul(in1, in3);
    let g2 = circuit_sub(g0, g1);
    let g3 = circuit_mul(in0, in3);
    let g4 = circuit_mul(in1, in2);
    let g5 = circuit_add(g3, g4);
    let g6 = circuit_mul(in4, in6);
    let g7 = circuit_mul(in5, in7);
    let g8 = circuit_sub(g6, g7);
    let g9 = circuit_mul(in4, in7);
    let g10 = circuit_mul(in5, in6);
    let g11 = circuit_add(g9, g10);
    let g12 = circuit_mul(in8, in10);
    let g13 = circuit_mul(in9, in11);
    let g14 = circuit_sub(g12, g13);
    let g15 = circuit_mul(in8, in11);
    let g16 = circuit_mul(in9, in10);
    let g17 = circuit_add(g15, g16);
    let g18 = circuit_add(in4, in8);
    let g19 = circuit_add(in5, in9);
    let g20 = circuit_add(in6, in10);
    let g21 = circuit_add(in7, in11);
    let g22 = circuit_mul(g18, g20);
    let g23 = circuit_mul(g19, g21);
    let g24 = circuit_sub(g22, g23);
    let g25 = circuit_mul(g18, g21);
    let g26 = circuit_mul(g19, g20);
    let g27 = circuit_add(g25, g26);
    let g28 = circuit_sub(g24, g8);
    let g29 = circuit_sub(g27, g11);
    let g30 = circuit_sub(g28, g14);
    let g31 = circuit_sub(g29, g17);
    let g32 = circuit_add(in0, in4);
    let g33 = circuit_add(in1, in5);
    let g34 = circuit_add(in2, in6);
    let g35 = circuit_add(in3, in7);
    let g36 = circuit_mul(g32, g34);
    let g37 = circuit_mul(g33, g35);
    let g38 = circuit_sub(g36, g37);
    let g39 = circuit_mul(g32, g35);
    let g40 = circuit_mul(g33, g34);
    let g41 = circuit_add(g39, g40);
    let g42 = circuit_sub(g38, g2);
    let g43 = circuit_sub(g41, g5);
    let g44 = circuit_sub(g42, g8);
    let g45 = circuit_sub(g43, g11);
    let g46 = circuit_add(in0, in8);
    let g47 = circuit_add(in1, in9);
    let g48 = circuit_add(in2, in10);
    let g49 = circuit_add(in3, in11);
    let g50 = circuit_mul(g46, g48);
    let g51 = circuit_mul(g47, g49);
    let g52 = circuit_sub(g50, g51);
    let g53 = circuit_mul(g46, g49);
    let g54 = circuit_mul(g47, g48);
    let g55 = circuit_add(g53, g54);
    let g56 = circuit_sub(g52, g2);
    let g57 = circuit_sub(g55, g5);
    let g58 = circuit_sub(g30, g31);
    let g59 = circuit_add(g30, g31);
    let g60 = circuit_add(g2, g58);
    let g61 = circuit_add(g5, g59);
    let g62 = circuit_sub(g14, g17);
    let g63 = circuit_add(g14, g17);
    let g64 = circuit_add(g44, g62);
    let g65 = circuit_add(g45, g63);
    let g66 = circuit_add(g56, g8);
    let g67 = circuit_add(g57, g11);
    let g68 = circuit_sub(g66, g14);
    let g69 = circuit_sub(g67, g17);
    let g70 = circuit_add(in0, in2);
    let g71 = circuit_add(in1, in3);
    let g72 = circuit_add(in4, in6);
    let g73 = circuit_add(in5, in7);
    let g74 = circuit_add(in8, in10);
    let g75 = circuit_add(in9, in11);
    let g76 = circuit_sub(in10, in11);
    let g77 = circuit_add(in10, in11);
    let g78 = circuit_add(in0, g76);
    let g79 = circuit_add(in1, g77);
    let g80 = circuit_add(in4, in2);
    let g81 = circuit_add(in5, in3);
    let g82 = circuit_add(in8, in6);
    let g83 = circuit_add(in9, in7);
    let g84 = circuit_mul(g70, g78);
    let g85 = circuit_mul(g71, g79);
    let g86 = circuit_sub(g84, g85);
    let g87 = circuit_mul(g70, g79);
    let g88 = circuit_mul(g71, g78);
    let g89 = circuit_add(g87, g88);
    let g90 = circuit_mul(g72, g80);
    let g91 = circuit_mul(g73, g81);
    let g92 = circuit_sub(g90, g91);
    let g93 = circuit_mul(g72, g81);
    let g94 = circuit_mul(g73, g80);
    let g95 = circuit_add(g93, g94);
    let g96 = circuit_mul(g74, g82);
    let g97 = circuit_mul(g75, g83);
    let g98 = circuit_sub(g96, g97);
    let g99 = circuit_mul(g74, g83);
    let g100 = circuit_mul(g75, g82);
    let g101 = circuit_add(g99, g100);
    let g102 = circuit_add(g72, g74);
    let g103 = circuit_add(g73, g75);
    let g104 = circuit_add(g80, g82);
    let g105 = circuit_add(g81, g83);
    let g106 = circuit_mul(g102, g104);
    let g107 = circuit_mul(g103, g105);
    let g108 = circuit_sub(g106, g107);
    let g109 = circuit_mul(g102, g105);
    let g110 = circuit_mul(g103, g104);
    let g111 = circuit_add(g109, g110);
    let g112 = circuit_sub(g108, g92);
    let g113 = circuit_sub(g111, g95);
    let g114 = circuit_sub(g112, g98);
    let g115 = circuit_sub(g113, g101);
    let g116 = circuit_add(g70, g72);
    let g117 = circuit_add(g71, g73);
    let g118 = circuit_add(g78, g80);
    let g119 = circuit_add(g79, g81);
    let g120 = circuit_mul(g116, g118);
    let g121 = circuit_mul(g117, g119);
    let g122 = circuit_sub(g120, g121);
    let g123 = circuit_mul(g116, g119);
    let g124 = circuit_mul(g117, g118);
    let g125 = circuit_add(g123, g124);
    let g126 = circuit_sub(g122, g86);
    let g127 = circuit_sub(g125, g89);
    let g128 = circuit_sub(g126, g92);
    let g129 = circuit_sub(g127, g95);
    let g130 = circuit_add(g70, g74);
    let g131 = circuit_add(g71, g75);
    let g132 = circuit_add(g78, g82);
    let g133 = circuit_add(g79, g83);
    let g134 = circuit_mul(g130, g132);
    let g135 = circuit_mul(g131, g133);
    let g136 = circuit_sub(g134, g135);
    let g137 = circuit_mul(g130, g133);
    let g138 = circuit_mul(g131, g132);
    let g139 = circuit_add(g137, g138);
    let g140 = circuit_sub(g136, g86);
    let g141 = circuit_sub(g139, g89);
    let g142 = circuit_sub(g114, g115);
    let g143 = circuit_add(g114, g115);
    let g144 = circuit_add(g86, g142);
    let g145 = circuit_add(g89, g143);
    let g146 = circuit_sub(g98, g101);
    let g147 = circuit_add(g98, g101);
    let g148 = circuit_add(g128, g146);
    let g149 = circuit_add(g129, g147);
    let g150 = circuit_add(g140, g92);
    let g151 = circuit_add(g141, g95);
    let g152 = circuit_sub(g150, g98);
    let g153 = circuit_sub(g151, g101);
    let g154 = circuit_sub(g144, g60);
    let g155 = circuit_sub(g145, g61);
    let g156 = circuit_sub(g148, g64);
    let g157 = circuit_sub(g149, g65);
    let g158 = circuit_sub(g152, g68);
    let g159 = circuit_sub(g153, g69);
    let g160 = circuit_sub(g68, g69);
    let g161 = circuit_add(g68, g69);
    let g162 = circuit_sub(g154, g160);
    let g163 = circuit_sub(g155, g161);
    let g164 = circuit_sub(g156, g60);
    let g165 = circuit_sub(g157, g61);
    let g166 = circuit_sub(g158, g64);
    let g167 = circuit_sub(g159, g65);
    let g168 = circuit_add(g60, g60);
    let g169 = circuit_add(g61, g61);
    let g170 = circuit_add(g64, g64);
    let g171 = circuit_add(g65, g65);
    let g172 = circuit_add(g68, g68);
    let g173 = circuit_add(g69, g69);
    let g174 = circuit_mul(in12, in13);
    let g175 = circuit_add(in12, in13);
    let g176 = circuit_sub(in12, in13);
    let g177 = circuit_mul(g175, g176);
    let g178 = circuit_add(g174, g174);
    let g179 = circuit_mul(g177, in18);
    let g180 = circuit_mul(g178, in18);
    let g181 = circuit_add(in14, in14);
    let g182 = circuit_add(in15, in15);
    let g183 = circuit_mul(g181, g181);
    let g184 = circuit_mul(g182, g182);
    let g185 = circuit_add(g183, g184);
    let g186 = circuit_inverse(g185);
    let g187 = circuit_mul(g181, g186);
    let g188 = circuit_mul(g182, g186);
    let g189 = circuit_sub(in19, g188);
    let g190 = circuit_mul(g179, g187);
    let g191 = circuit_mul(g180, g189);
    let g192 = circuit_sub(g190, g191);
    let g193 = circuit_mul(g179, g189);
    let g194 = circuit_mul(g180, g187);
    let g195 = circuit_add(g193, g194);
    let g196 = circuit_mul(g192, g195);
    let g197 = circuit_add(g192, g195);
    let g198 = circuit_sub(g192, g195);
    let g199 = circuit_mul(g197, g198);
    let g200 = circuit_add(g196, g196);
    let g201 = circuit_sub(g199, in12);
    let g202 = circuit_sub(g200, in13);
    let g203 = circuit_sub(g201, in12);
    let g204 = circuit_sub(g202, in13);
    let g205 = circuit_sub(in12, g203);
    let g206 = circuit_sub(in13, g204);
    let g207 = circuit_mul(g192, g205);
    let g208 = circuit_mul(g195, g206);
    let g209 = circuit_sub(g207, g208);
    let g210 = circuit_mul(g192, g206);
    let g211 = circuit_mul(g195, g205);
    let g212 = circuit_add(g210, g211);
    let g213 = circuit_sub(g209, in14);
    let g214 = circuit_sub(g212, in15);
    let g215 = circuit_mul(g192, in12);
    let g216 = circuit_mul(g195, in13);
    let g217 = circuit_sub(g215, g216);
    let g218 = circuit_mul(g192, in13);
    let g219 = circuit_mul(g195, in12);
    let g220 = circuit_add(g218, g219);
    let g221 = circuit_sub(g217, in14);
    let g222 = circuit_sub(g220, in15);
    let g223 = circuit_mul(g221, in16);
    let g224 = circuit_mul(g222, in16);
    let g225 = circuit_mul(g192, in17);
    let g226 = circuit_mul(g195, in17);
    let g227 = circuit_mul(g162, g223);
    let g228 = circuit_mul(g163, g224);
    let g229 = circuit_sub(g227, g228);
    let g230 = circuit_mul(g162, g224);
    let g231 = circuit_mul(g163, g223);
    let g232 = circuit_add(g230, g231);
    let g233 = circuit_mul(g168, g223);
    let g234 = circuit_mul(g169, g224);
    let g235 = circuit_sub(g233, g234);
    let g236 = circuit_mul(g168, g224);
    let g237 = circuit_mul(g169, g223);
    let g238 = circuit_add(g236, g237);
    let g239 = circuit_mul(g164, g223);
    let g240 = circuit_mul(g165, g224);
    let g241 = circuit_sub(g239, g240);
    let g242 = circuit_mul(g164, g224);
    let g243 = circuit_mul(g165, g223);
    let g244 = circuit_add(g242, g243);
    let g245 = circuit_mul(g170, g223);
    let g246 = circuit_mul(g171, g224);
    let g247 = circuit_sub(g245, g246);
    let g248 = circuit_mul(g170, g224);
    let g249 = circuit_mul(g171, g223);
    let g250 = circuit_add(g248, g249);
    let g251 = circuit_mul(g166, g223);
    let g252 = circuit_mul(g167, g224);
    let g253 = circuit_sub(g251, g252);
    let g254 = circuit_mul(g166, g224);
    let g255 = circuit_mul(g167, g223);
    let g256 = circuit_add(g254, g255);
    let g257 = circuit_mul(g172, g223);
    let g258 = circuit_mul(g173, g224);
    let g259 = circuit_sub(g257, g258);
    let g260 = circuit_mul(g172, g224);
    let g261 = circuit_mul(g173, g223);
    let g262 = circuit_add(g260, g261);
    let g263 = circuit_mul(g162, g225);
    let g264 = circuit_mul(g163, g226);
    let g265 = circuit_sub(g263, g264);
    let g266 = circuit_mul(g162, g226);
    let g267 = circuit_mul(g163, g225);
    let g268 = circuit_add(g266, g267);
    let g269 = circuit_add(g241, g265);
    let g270 = circuit_add(g244, g268);
    let g271 = circuit_mul(g168, g225);
    let g272 = circuit_mul(g169, g226);
    let g273 = circuit_sub(g271, g272);
    let g274 = circuit_mul(g168, g226);
    let g275 = circuit_mul(g169, g225);
    let g276 = circuit_add(g274, g275);
    let g277 = circuit_add(g247, g273);
    let g278 = circuit_add(g250, g276);
    let g279 = circuit_mul(g164, g225);
    let g280 = circuit_mul(g165, g226);
    let g281 = circuit_sub(g279, g280);
    let g282 = circuit_mul(g164, g226);
    let g283 = circuit_mul(g165, g225);
    let g284 = circuit_add(g282, g283);
    let g285 = circuit_add(g253, g281);
    let g286 = circuit_add(g256, g284);
    let g287 = circuit_mul(g170, g225);
    let g288 = circuit_mul(g171, g226);
    let g289 = circuit_sub(g287, g288);
    let g290 = circuit_mul(g170, g226);
    let g291 = circuit_mul(g171, g225);
    let g292 = circuit_add(g290, g291);
    let g293 = circuit_add(g259, g289);
    let g294 = circuit_add(g262, g292);
    let g295 = circuit_mul(g166, g225);
    let g296 = circuit_mul(g167, g226);
    let g297 = circuit_sub(g295, g296);
    let g298 = circuit_mul(g166, g226);
    let g299 = circuit_mul(g167, g225);
    let g300 = circuit_add(g298, g299);
    let g301 = circuit_mul(g172, g225);
    let g302 = circuit_mul(g173, g226);
    let g303 = circuit_sub(g301, g302);
    let g304 = circuit_mul(g172, g226);
    let g305 = circuit_mul(g173, g225);
    let g306 = circuit_add(g304, g305);
    let g307 = circuit_add(g277, g162);
    let g308 = circuit_add(g278, g163);
    let g309 = circuit_add(g285, g168);
    let g310 = circuit_add(g286, g169);
    let g311 = circuit_add(g293, g164);
    let g312 = circuit_add(g294, g165);
    let g313 = circuit_add(g297, g170);
    let g314 = circuit_add(g300, g171);
    let g315 = circuit_add(g303, g166);
    let g316 = circuit_add(g306, g167);
    let g317 = circuit_sub(g313, g314);
    let g318 = circuit_add(g313, g314);
    let g319 = circuit_add(g229, g317);
    let g320 = circuit_add(g232, g318);
    let g321 = circuit_sub(g315, g316);
    let g322 = circuit_add(g315, g316);
    let g323 = circuit_add(g235, g321);
    let g324 = circuit_add(g238, g322);
    let g325 = circuit_sub(g172, g173);
    let g326 = circuit_add(g172, g173);
    let g327 = circuit_add(g269, g325);
    let g328 = circuit_add(g270, g326);
    let outputs = (g319, g320, g323, g324, g327, g328, g307, g308, g309, g310, g311, g312, g203, g204, g213, g214)
        .new_inputs()
        .next(f.c0.a)
        .next(f.c0.b)
        .next(f.c1.a)
        .next(f.c1.b)
        .next(f.c2.a)
        .next(f.c2.b)
        .next(f.c3.a)
        .next(f.c3.b)
        .next(f.c4.a)
        .next(f.c4.b)
        .next(f.c5.a)
        .next(f.c5.b)
        .next(t.x.a)
        .next(t.x.b)
        .next(t.y.a)
        .next(t.y.b)
        .next(p.x)
        .next(p.y)
        .next(u384 { limb0: 0x3, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .next(u384 { limb0: 0x0, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g319);
    let o1 = outputs.get_output(g320);
    let o2 = outputs.get_output(g323);
    let o3 = outputs.get_output(g324);
    let o4 = outputs.get_output(g327);
    let o5 = outputs.get_output(g328);
    let o6 = outputs.get_output(g307);
    let o7 = outputs.get_output(g308);
    let o8 = outputs.get_output(g309);
    let o9 = outputs.get_output(g310);
    let o10 = outputs.get_output(g311);
    let o11 = outputs.get_output(g312);
    let o12 = outputs.get_output(g203);
    let o13 = outputs.get_output(g204);
    let o14 = outputs.get_output(g213);
    let o15 = outputs.get_output(g214);
    (BoxTrait::new(F12V { c0: F2 { a: o0, b: o1 }, c1: F2 { a: o2, b: o3 }, c2: F2 { a: o4, b: o5 }, c3: F2 { a: o6, b: o7 }, c4: F2 { a: o8, b: o9 }, c5: F2 { a: o10, b: o11 } }), mk_g2(F2 { a: o12, b: o13 }, F2 { a: o14, b: o15 }))
}
#[inline(never)]
fn miller_dbl(f: F12, t: G2, p: G1) -> (F12, G2) {
    core::internal::revoke_ap_tracking();
    let f = f.unbox();
    let t = t.unbox();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let in4 = CircuitElement::<CircuitInput<4>> {};
    let in5 = CircuitElement::<CircuitInput<5>> {};
    let in6 = CircuitElement::<CircuitInput<6>> {};
    let in7 = CircuitElement::<CircuitInput<7>> {};
    let in8 = CircuitElement::<CircuitInput<8>> {};
    let in9 = CircuitElement::<CircuitInput<9>> {};
    let in10 = CircuitElement::<CircuitInput<10>> {};
    let in11 = CircuitElement::<CircuitInput<11>> {};
    let in12 = CircuitElement::<CircuitInput<12>> {};
    let in13 = CircuitElement::<CircuitInput<13>> {};
    let in14 = CircuitElement::<CircuitInput<14>> {};
    let in15 = CircuitElement::<CircuitInput<15>> {};
    let in16 = CircuitElement::<CircuitInput<16>> {};
    let in17 = CircuitElement::<CircuitInput<17>> {};
    let in18 = CircuitElement::<CircuitInput<18>> {};
    let in19 = CircuitElement::<CircuitInput<19>> {};
    let g0 = circuit_mul(in12, in13);
    let g1 = circuit_add(in12, in13);
    let g2 = circuit_sub(in12, in13);
    let g3 = circuit_mul(g1, g2);
    let g4 = circuit_add(g0, g0);
    let g5 = circuit_mul(g3, in18);
    let g6 = circuit_mul(g4, in18);
    let g7 = circuit_add(in14, in14);
    let g8 = circuit_add(in15, in15);
    let g9 = circuit_mul(g7, g7);
    let g10 = circuit_mul(g8, g8);
    let g11 = circuit_add(g9, g10);
    let g12 = circuit_inverse(g11);
    let g13 = circuit_mul(g7, g12);
    let g14 = circuit_mul(g8, g12);
    let g15 = circuit_sub(in19, g14);
    let g16 = circuit_mul(g5, g13);
    let g17 = circuit_mul(g6, g15);
    let g18 = circuit_sub(g16, g17);
    let g19 = circuit_mul(g5, g15);
    let g20 = circuit_mul(g6, g13);
    let g21 = circuit_add(g19, g20);
    let g22 = circuit_mul(g18, g21);
    let g23 = circuit_add(g18, g21);
    let g24 = circuit_sub(g18, g21);
    let g25 = circuit_mul(g23, g24);
    let g26 = circuit_add(g22, g22);
    let g27 = circuit_sub(g25, in12);
    let g28 = circuit_sub(g26, in13);
    let g29 = circuit_sub(g27, in12);
    let g30 = circuit_sub(g28, in13);
    let g31 = circuit_sub(in12, g29);
    let g32 = circuit_sub(in13, g30);
    let g33 = circuit_mul(g18, g31);
    let g34 = circuit_mul(g21, g32);
    let g35 = circuit_sub(g33, g34);
    let g36 = circuit_mul(g18, g32);
    let g37 = circuit_mul(g21, g31);
    let g38 = circuit_add(g36, g37);
    let g39 = circuit_sub(g35, in14);
    let g40 = circuit_sub(g38, in15);
    let g41 = circuit_mul(g18, in12);
    let g42 = circuit_mul(g21, in13);
    let g43 = circuit_sub(g41, g42);
    let g44 = circuit_mul(g18, in13);
    let g45 = circuit_mul(g21, in12);
    let g46 = circuit_add(g44, g45);
    let g47 = circuit_sub(g43, in14);
    let g48 = circuit_sub(g46, in15);
    let g49 = circuit_mul(g47, in16);
    let g50 = circuit_mul(g48, in16);
    let g51 = circuit_mul(g18, in17);
    let g52 = circuit_mul(g21, in17);
    let g53 = circuit_mul(in0, g49);
    let g54 = circuit_mul(in1, g50);
    let g55 = circuit_sub(g53, g54);
    let g56 = circuit_mul(in0, g50);
    let g57 = circuit_mul(in1, g49);
    let g58 = circuit_add(g56, g57);
    let g59 = circuit_mul(in2, g49);
    let g60 = circuit_mul(in3, g50);
    let g61 = circuit_sub(g59, g60);
    let g62 = circuit_mul(in2, g50);
    let g63 = circuit_mul(in3, g49);
    let g64 = circuit_add(g62, g63);
    let g65 = circuit_mul(in4, g49);
    let g66 = circuit_mul(in5, g50);
    let g67 = circuit_sub(g65, g66);
    let g68 = circuit_mul(in4, g50);
    let g69 = circuit_mul(in5, g49);
    let g70 = circuit_add(g68, g69);
    let g71 = circuit_mul(in6, g49);
    let g72 = circuit_mul(in7, g50);
    let g73 = circuit_sub(g71, g72);
    let g74 = circuit_mul(in6, g50);
    let g75 = circuit_mul(in7, g49);
    let g76 = circuit_add(g74, g75);
    let g77 = circuit_mul(in8, g49);
    let g78 = circuit_mul(in9, g50);
    let g79 = circuit_sub(g77, g78);
    let g80 = circuit_mul(in8, g50);
    let g81 = circuit_mul(in9, g49);
    let g82 = circuit_add(g80, g81);
    let g83 = circuit_mul(in10, g49);
    let g84 = circuit_mul(in11, g50);
    let g85 = circuit_sub(g83, g84);
    let g86 = circuit_mul(in10, g50);
    let g87 = circuit_mul(in11, g49);
    let g88 = circuit_add(g86, g87);
    let g89 = circuit_mul(in0, g51);
    let g90 = circuit_mul(in1, g52);
    let g91 = circuit_sub(g89, g90);
    let g92 = circuit_mul(in0, g52);
    let g93 = circuit_mul(in1, g51);
    let g94 = circuit_add(g92, g93);
    let g95 = circuit_add(g67, g91);
    let g96 = circuit_add(g70, g94);
    let g97 = circuit_mul(in2, g51);
    let g98 = circuit_mul(in3, g52);
    let g99 = circuit_sub(g97, g98);
    let g100 = circuit_mul(in2, g52);
    let g101 = circuit_mul(in3, g51);
    let g102 = circuit_add(g100, g101);
    let g103 = circuit_add(g73, g99);
    let g104 = circuit_add(g76, g102);
    let g105 = circuit_mul(in4, g51);
    let g106 = circuit_mul(in5, g52);
    let g107 = circuit_sub(g105, g106);
    let g108 = circuit_mul(in4, g52);
    let g109 = circuit_mul(in5, g51);
    let g110 = circuit_add(g108, g109);
    let g111 = circuit_add(g79, g107);
    let g112 = circuit_add(g82, g110);
    let g113 = circuit_mul(in6, g51);
    let g114 = circuit_mul(in7, g52);
    let g115 = circuit_sub(g113, g114);
    let g116 = circuit_mul(in6, g52);
    let g117 = circuit_mul(in7, g51);
    let g118 = circuit_add(g116, g117);
    let g119 = circuit_add(g85, g115);
    let g120 = circuit_add(g88, g118);
    let g121 = circuit_mul(in8, g51);
    let g122 = circuit_mul(in9, g52);
    let g123 = circuit_sub(g121, g122);
    let g124 = circuit_mul(in8, g52);
    let g125 = circuit_mul(in9, g51);
    let g126 = circuit_add(g124, g125);
    let g127 = circuit_mul(in10, g51);
    let g128 = circuit_mul(in11, g52);
    let g129 = circuit_sub(g127, g128);
    let g130 = circuit_mul(in10, g52);
    let g131 = circuit_mul(in11, g51);
    let g132 = circuit_add(g130, g131);
    let g133 = circuit_add(g103, in0);
    let g134 = circuit_add(g104, in1);
    let g135 = circuit_add(g111, in2);
    let g136 = circuit_add(g112, in3);
    let g137 = circuit_add(g119, in4);
    let g138 = circuit_add(g120, in5);
    let g139 = circuit_add(g123, in6);
    let g140 = circuit_add(g126, in7);
    let g141 = circuit_add(g129, in8);
    let g142 = circuit_add(g132, in9);
    let g143 = circuit_sub(g139, g140);
    let g144 = circuit_add(g139, g140);
    let g145 = circuit_add(g55, g143);
    let g146 = circuit_add(g58, g144);
    let g147 = circuit_sub(g141, g142);
    let g148 = circuit_add(g141, g142);
    let g149 = circuit_add(g61, g147);
    let g150 = circuit_add(g64, g148);
    let g151 = circuit_sub(in10, in11);
    let g152 = circuit_add(in10, in11);
    let g153 = circuit_add(g95, g151);
    let g154 = circuit_add(g96, g152);
    let outputs = (g145, g146, g149, g150, g153, g154, g133, g134, g135, g136, g137, g138, g29, g30, g39, g40)
        .new_inputs()
        .next(f.c0.a)
        .next(f.c0.b)
        .next(f.c1.a)
        .next(f.c1.b)
        .next(f.c2.a)
        .next(f.c2.b)
        .next(f.c3.a)
        .next(f.c3.b)
        .next(f.c4.a)
        .next(f.c4.b)
        .next(f.c5.a)
        .next(f.c5.b)
        .next(t.x.a)
        .next(t.x.b)
        .next(t.y.a)
        .next(t.y.b)
        .next(p.x)
        .next(p.y)
        .next(u384 { limb0: 0x3, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .next(u384 { limb0: 0x0, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g145);
    let o1 = outputs.get_output(g146);
    let o2 = outputs.get_output(g149);
    let o3 = outputs.get_output(g150);
    let o4 = outputs.get_output(g153);
    let o5 = outputs.get_output(g154);
    let o6 = outputs.get_output(g133);
    let o7 = outputs.get_output(g134);
    let o8 = outputs.get_output(g135);
    let o9 = outputs.get_output(g136);
    let o10 = outputs.get_output(g137);
    let o11 = outputs.get_output(g138);
    let o12 = outputs.get_output(g29);
    let o13 = outputs.get_output(g30);
    let o14 = outputs.get_output(g39);
    let o15 = outputs.get_output(g40);
    (BoxTrait::new(F12V { c0: F2 { a: o0, b: o1 }, c1: F2 { a: o2, b: o3 }, c2: F2 { a: o4, b: o5 }, c3: F2 { a: o6, b: o7 }, c4: F2 { a: o8, b: o9 }, c5: F2 { a: o10, b: o11 } }), mk_g2(F2 { a: o12, b: o13 }, F2 { a: o14, b: o15 }))
}
#[inline(never)]
fn miller_add(f: F12, t: G2, q: G2, p: G1) -> (F12, G2) {
    core::internal::revoke_ap_tracking();
    let f = f.unbox();
    let t = t.unbox();
    let q = q.unbox();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let in4 = CircuitElement::<CircuitInput<4>> {};
    let in5 = CircuitElement::<CircuitInput<5>> {};
    let in6 = CircuitElement::<CircuitInput<6>> {};
    let in7 = CircuitElement::<CircuitInput<7>> {};
    let in8 = CircuitElement::<CircuitInput<8>> {};
    let in9 = CircuitElement::<CircuitInput<9>> {};
    let in10 = CircuitElement::<CircuitInput<10>> {};
    let in11 = CircuitElement::<CircuitInput<11>> {};
    let in12 = CircuitElement::<CircuitInput<12>> {};
    let in13 = CircuitElement::<CircuitInput<13>> {};
    let in14 = CircuitElement::<CircuitInput<14>> {};
    let in15 = CircuitElement::<CircuitInput<15>> {};
    let in16 = CircuitElement::<CircuitInput<16>> {};
    let in17 = CircuitElement::<CircuitInput<17>> {};
    let in18 = CircuitElement::<CircuitInput<18>> {};
    let in19 = CircuitElement::<CircuitInput<19>> {};
    let in20 = CircuitElement::<CircuitInput<20>> {};
    let in21 = CircuitElement::<CircuitInput<21>> {};
    let in22 = CircuitElement::<CircuitInput<22>> {};
    let g0 = circuit_sub(in18, in14);
    let g1 = circuit_sub(in19, in15);
    let g2 = circuit_sub(in16, in12);
    let g3 = circuit_sub(in17, in13);
    let g4 = circuit_mul(g2, g2);
    let g5 = circuit_mul(g3, g3);
    let g6 = circuit_add(g4, g5);
    let g7 = circuit_inverse(g6);
    let g8 = circuit_mul(g2, g7);
    let g9 = circuit_mul(g3, g7);
    let g10 = circuit_sub(in22, g9);
    let g11 = circuit_mul(g0, g8);
    let g12 = circuit_mul(g1, g10);
    let g13 = circuit_sub(g11, g12);
    let g14 = circuit_mul(g0, g10);
    let g15 = circuit_mul(g1, g8);
    let g16 = circuit_add(g14, g15);
    let g17 = circuit_mul(g13, g16);
    let g18 = circuit_add(g13, g16);
    let g19 = circuit_sub(g13, g16);
    let g20 = circuit_mul(g18, g19);
    let g21 = circuit_add(g17, g17);
    let g22 = circuit_sub(g20, in12);
    let g23 = circuit_sub(g21, in13);
    let g24 = circuit_sub(g22, in16);
    let g25 = circuit_sub(g23, in17);
    let g26 = circuit_sub(in12, g24);
    let g27 = circuit_sub(in13, g25);
    let g28 = circuit_mul(g13, g26);
    let g29 = circuit_mul(g16, g27);
    let g30 = circuit_sub(g28, g29);
    let g31 = circuit_mul(g13, g27);
    let g32 = circuit_mul(g16, g26);
    let g33 = circuit_add(g31, g32);
    let g34 = circuit_sub(g30, in14);
    let g35 = circuit_sub(g33, in15);
    let g36 = circuit_mul(g13, in12);
    let g37 = circuit_mul(g16, in13);
    let g38 = circuit_sub(g36, g37);
    let g39 = circuit_mul(g13, in13);
    let g40 = circuit_mul(g16, in12);
    let g41 = circuit_add(g39, g40);
    let g42 = circuit_sub(g38, in14);
    let g43 = circuit_sub(g41, in15);
    let g44 = circuit_mul(g42, in20);
    let g45 = circuit_mul(g43, in20);
    let g46 = circuit_mul(g13, in21);
    let g47 = circuit_mul(g16, in21);
    let g48 = circuit_mul(in0, g44);
    let g49 = circuit_mul(in1, g45);
    let g50 = circuit_sub(g48, g49);
    let g51 = circuit_mul(in0, g45);
    let g52 = circuit_mul(in1, g44);
    let g53 = circuit_add(g51, g52);
    let g54 = circuit_mul(in2, g44);
    let g55 = circuit_mul(in3, g45);
    let g56 = circuit_sub(g54, g55);
    let g57 = circuit_mul(in2, g45);
    let g58 = circuit_mul(in3, g44);
    let g59 = circuit_add(g57, g58);
    let g60 = circuit_mul(in4, g44);
    let g61 = circuit_mul(in5, g45);
    let g62 = circuit_sub(g60, g61);
    let g63 = circuit_mul(in4, g45);
    let g64 = circuit_mul(in5, g44);
    let g65 = circuit_add(g63, g64);
    let g66 = circuit_mul(in6, g44);
    let g67 = circuit_mul(in7, g45);
    let g68 = circuit_sub(g66, g67);
    let g69 = circuit_mul(in6, g45);
    let g70 = circuit_mul(in7, g44);
    let g71 = circuit_add(g69, g70);
    let g72 = circuit_mul(in8, g44);
    let g73 = circuit_mul(in9, g45);
    let g74 = circuit_sub(g72, g73);
    let g75 = circuit_mul(in8, g45);
    let g76 = circuit_mul(in9, g44);
    let g77 = circuit_add(g75, g76);
    let g78 = circuit_mul(in10, g44);
    let g79 = circuit_mul(in11, g45);
    let g80 = circuit_sub(g78, g79);
    let g81 = circuit_mul(in10, g45);
    let g82 = circuit_mul(in11, g44);
    let g83 = circuit_add(g81, g82);
    let g84 = circuit_mul(in0, g46);
    let g85 = circuit_mul(in1, g47);
    let g86 = circuit_sub(g84, g85);
    let g87 = circuit_mul(in0, g47);
    let g88 = circuit_mul(in1, g46);
    let g89 = circuit_add(g87, g88);
    let g90 = circuit_add(g62, g86);
    let g91 = circuit_add(g65, g89);
    let g92 = circuit_mul(in2, g46);
    let g93 = circuit_mul(in3, g47);
    let g94 = circuit_sub(g92, g93);
    let g95 = circuit_mul(in2, g47);
    let g96 = circuit_mul(in3, g46);
    let g97 = circuit_add(g95, g96);
    let g98 = circuit_add(g68, g94);
    let g99 = circuit_add(g71, g97);
    let g100 = circuit_mul(in4, g46);
    let g101 = circuit_mul(in5, g47);
    let g102 = circuit_sub(g100, g101);
    let g103 = circuit_mul(in4, g47);
    let g104 = circuit_mul(in5, g46);
    let g105 = circuit_add(g103, g104);
    let g106 = circuit_add(g74, g102);
    let g107 = circuit_add(g77, g105);
    let g108 = circuit_mul(in6, g46);
    let g109 = circuit_mul(in7, g47);
    let g110 = circuit_sub(g108, g109);
    let g111 = circuit_mul(in6, g47);
    let g112 = circuit_mul(in7, g46);
    let g113 = circuit_add(g111, g112);
    let g114 = circuit_add(g80, g110);
    let g115 = circuit_add(g83, g113);
    let g116 = circuit_mul(in8, g46);
    let g117 = circuit_mul(in9, g47);
    let g118 = circuit_sub(g116, g117);
    let g119 = circuit_mul(in8, g47);
    let g120 = circuit_mul(in9, g46);
    let g121 = circuit_add(g119, g120);
    let g122 = circuit_mul(in10, g46);
    let g123 = circuit_mul(in11, g47);
    let g124 = circuit_sub(g122, g123);
    let g125 = circuit_mul(in10, g47);
    let g126 = circuit_mul(in11, g46);
    let g127 = circuit_add(g125, g126);
    let g128 = circuit_add(g98, in0);
    let g129 = circuit_add(g99, in1);
    let g130 = circuit_add(g106, in2);
    let g131 = circuit_add(g107, in3);
    let g132 = circuit_add(g114, in4);
    let g133 = circuit_add(g115, in5);
    let g134 = circuit_add(g118, in6);
    let g135 = circuit_add(g121, in7);
    let g136 = circuit_add(g124, in8);
    let g137 = circuit_add(g127, in9);
    let g138 = circuit_sub(g134, g135);
    let g139 = circuit_add(g134, g135);
    let g140 = circuit_add(g50, g138);
    let g141 = circuit_add(g53, g139);
    let g142 = circuit_sub(g136, g137);
    let g143 = circuit_add(g136, g137);
    let g144 = circuit_add(g56, g142);
    let g145 = circuit_add(g59, g143);
    let g146 = circuit_sub(in10, in11);
    let g147 = circuit_add(in10, in11);
    let g148 = circuit_add(g90, g146);
    let g149 = circuit_add(g91, g147);
    let outputs = (g140, g141, g144, g145, g148, g149, g128, g129, g130, g131, g132, g133, g24, g25, g34, g35)
        .new_inputs()
        .next(f.c0.a)
        .next(f.c0.b)
        .next(f.c1.a)
        .next(f.c1.b)
        .next(f.c2.a)
        .next(f.c2.b)
        .next(f.c3.a)
        .next(f.c3.b)
        .next(f.c4.a)
        .next(f.c4.b)
        .next(f.c5.a)
        .next(f.c5.b)
        .next(t.x.a)
        .next(t.x.b)
        .next(t.y.a)
        .next(t.y.b)
        .next(q.x.a)
        .next(q.x.b)
        .next(q.y.a)
        .next(q.y.b)
        .next(p.x)
        .next(p.y)
        .next(u384 { limb0: 0x0, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g140);
    let o1 = outputs.get_output(g141);
    let o2 = outputs.get_output(g144);
    let o3 = outputs.get_output(g145);
    let o4 = outputs.get_output(g148);
    let o5 = outputs.get_output(g149);
    let o6 = outputs.get_output(g128);
    let o7 = outputs.get_output(g129);
    let o8 = outputs.get_output(g130);
    let o9 = outputs.get_output(g131);
    let o10 = outputs.get_output(g132);
    let o11 = outputs.get_output(g133);
    let o12 = outputs.get_output(g24);
    let o13 = outputs.get_output(g25);
    let o14 = outputs.get_output(g34);
    let o15 = outputs.get_output(g35);
    (BoxTrait::new(F12V { c0: F2 { a: o0, b: o1 }, c1: F2 { a: o2, b: o3 }, c2: F2 { a: o4, b: o5 }, c3: F2 { a: o6, b: o7 }, c4: F2 { a: o8, b: o9 }, c5: F2 { a: o10, b: o11 } }), mk_g2(F2 { a: o12, b: o13 }, F2 { a: o14, b: o15 }))
}
#[inline(never)]
fn miller_prep(p: G1) -> G1 {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let g0 = circuit_inverse(in1);
    let g1 = circuit_mul(in0, g0);
    let g2 = circuit_sub(in2, g1);
    let outputs = (g0, g2)
        .new_inputs()
        .next(p.x)
        .next(p.y)
        .next(u384 { limb0: 0x0, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g0);
    let o1 = outputs.get_output(g2);
    G1 { x: o0, y: o1 }
}
#[inline(never)]
fn g2_d0a(t: G2, q: G2) -> Option<G2> {
    core::internal::revoke_ap_tracking();
    let t = t.unbox();
    let q = q.unbox();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let in4 = CircuitElement::<CircuitInput<4>> {};
    let in5 = CircuitElement::<CircuitInput<5>> {};
    let in6 = CircuitElement::<CircuitInput<6>> {};
    let in7 = CircuitElement::<CircuitInput<7>> {};
    let in8 = CircuitElement::<CircuitInput<8>> {};
    let g0 = circuit_sub(in6, in2);
    let g1 = circuit_sub(in7, in3);
    let g2 = circuit_sub(in4, in0);
    let g3 = circuit_sub(in5, in1);
    let g4 = circuit_mul(g2, g2);
    let g5 = circuit_mul(g3, g3);
    let g6 = circuit_add(g4, g5);
    let g7 = circuit_inverse(g6);
    let g8 = circuit_mul(g2, g7);
    let g9 = circuit_mul(g3, g7);
    let g10 = circuit_sub(in8, g9);
    let g11 = circuit_mul(g0, g8);
    let g12 = circuit_mul(g1, g10);
    let g13 = circuit_sub(g11, g12);
    let g14 = circuit_mul(g0, g10);
    let g15 = circuit_mul(g1, g8);
    let g16 = circuit_add(g14, g15);
    let g17 = circuit_mul(g13, g16);
    let g18 = circuit_add(g13, g16);
    let g19 = circuit_sub(g13, g16);
    let g20 = circuit_mul(g18, g19);
    let g21 = circuit_add(g17, g17);
    let g22 = circuit_sub(g20, in0);
    let g23 = circuit_sub(g21, in1);
    let g24 = circuit_sub(g22, in4);
    let g25 = circuit_sub(g23, in5);
    let g26 = circuit_sub(in0, g24);
    let g27 = circuit_sub(in1, g25);
    let g28 = circuit_mul(g13, g26);
    let g29 = circuit_mul(g16, g27);
    let g30 = circuit_sub(g28, g29);
    let g31 = circuit_mul(g13, g27);
    let g32 = circuit_mul(g16, g26);
    let g33 = circuit_add(g31, g32);
    let g34 = circuit_sub(g30, in2);
    let g35 = circuit_sub(g33, in3);
    let outputs = (g24, g25, g34, g35)
        .new_inputs()
        .next(t.x.a)
        .next(t.x.b)
        .next(t.y.a)
        .next(t.y.b)
        .next(q.x.a)
        .next(q.x.b)
        .next(q.y.a)
        .next(q.y.b)
        .next(u384 { limb0: 0x0, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .done()
        .eval(modulus());
    let outputs = match outputs {
        Result::Ok(o) => o,
        Result::Err(_) => { return None; },
    };
    let o0 = outputs.get_output(g24);
    let o1 = outputs.get_output(g25);
    let o2 = outputs.get_output(g34);
    let o3 = outputs.get_output(g35);
    Some(mk_g2(F2 { a: o0, b: o1 }, F2 { a: o2, b: o3 }))
}
#[inline(never)]
fn g2_d1(t: G2) -> Option<G2> {
    core::internal::revoke_ap_tracking();
    let t = t.unbox();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let in4 = CircuitElement::<CircuitInput<4>> {};
    let in5 = CircuitElement::<CircuitInput<5>> {};
    let g0 = circuit_mul(in0, in1);
    let g1 = circuit_add(in0, in1);
    let g2 = circuit_sub(in0, in1);
    let g3 = circuit_mul(g1, g2);
    let g4 = circuit_add(g0, g0);
    let g5 = circuit_mul(g3, in4);
    let g6 = circuit_mul(g4, in4);
    let g7 = circuit_add(in2, in2);
    let g8 = circuit_add(in3, in3);
    let g9 = circuit_mul(g7, g7);
    let g10 = circuit_mul(g8, g8);
    let g11 = circuit_add(g9, g10);
    let g12 = circuit_inverse(g11);
    let g13 = circuit_mul(g7, g12);
    let g14 = circuit_mul(g8, g12);
    let g15 = circuit_sub(in5, g14);
    let g16 = circuit_mul(g5, g13);
    let g17 = circuit_mul(g6, g15);
    let g18 = circuit_sub(g16, g17);
    let g19 = circuit_mul(g5, g15);
    let g20 = circuit_mul(g6, g13);
    let g21 = circuit_add(g19, g20);
    let g22 = circuit_mul(g18, g21);
    let g23 = circuit_add(g18, g21);
    let g24 = circuit_sub(g18, g21);
    let g25 = circuit_mul(g23, g24);
    let g26 = circuit_add(g22, g22);
    let g27 = circuit_sub(g25, in0);
    let g28 = circuit_sub(g26, in1);
    let g29 = circuit_sub(g27, in0);
    let g30 = circuit_sub(g28, in1);
    let g31 = circuit_sub(in0, g29);
    let g32 = circuit_sub(in1, g30);
    let g33 = circuit_mul(g18, g31);
    let g34 = circuit_mul(g21, g32);
    let g35 = circuit_sub(g33, g34);
    let g36 = circuit_mul(g18, g32);
    let g37 = circuit_mul(g21, g31);
    let g38 = circuit_add(g36, g37);
    let g39 = circuit_sub(g35, in2);
    let g40 = circuit_sub(g38, in3);
    let outputs = (g29, g30, g39, g40)
        .new_inputs()
        .next(t.x.a)
        .next(t.x.b)
        .next(t.y.a)
        .next(t.y.b)
        .next(u384 { limb0: 0x3, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .next(u384 { limb0: 0x0, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .done()
        .eval(modulus());
    let outputs = match outputs {
        Result::Ok(o) => o,
        Result::Err(_) => { return None; },
    };
    let o0 = outputs.get_output(g29);
    let o1 = outputs.get_output(g30);
    let o2 = outputs.get_output(g39);
    let o3 = outputs.get_output(g40);
    Some(mk_g2(F2 { a: o0, b: o1 }, F2 { a: o2, b: o3 }))
}
#[inline(never)]
fn g2_d1a(t: G2, q: G2) -> Option<G2> {
    core::internal::revoke_ap_tracking();
    let t = t.unbox();
    let q = q.unbox();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let in4 = CircuitElement::<CircuitInput<4>> {};
    let in5 = CircuitElement::<CircuitInput<5>> {};
    let in6 = CircuitElement::<CircuitInput<6>> {};
    let in7 = CircuitElement::<CircuitInput<7>> {};
    let in8 = CircuitElement::<CircuitInput<8>> {};
    let in9 = CircuitElement::<CircuitInput<9>> {};
    let g0 = circuit_mul(in0, in1);
    let g1 = circuit_add(in0, in1);
    let g2 = circuit_sub(in0, in1);
    let g3 = circuit_mul(g1, g2);
    let g4 = circuit_add(g0, g0);
    let g5 = circuit_mul(g3, in8);
    let g6 = circuit_mul(g4, in8);
    let g7 = circuit_add(in2, in2);
    let g8 = circuit_add(in3, in3);
    let g9 = circuit_mul(g7, g7);
    let g10 = circuit_mul(g8, g8);
    let g11 = circuit_add(g9, g10);
    let g12 = circuit_inverse(g11);
    let g13 = circuit_mul(g7, g12);
    let g14 = circuit_mul(g8, g12);
    let g15 = circuit_sub(in9, g14);
    let g16 = circuit_mul(g5, g13);
    let g17 = circuit_mul(g6, g15);
    let g18 = circuit_sub(g16, g17);
    let g19 = circuit_mul(g5, g15);
    let g20 = circuit_mul(g6, g13);
    let g21 = circuit_add(g19, g20);
    let g22 = circuit_mul(g18, g21);
    let g23 = circuit_add(g18, g21);
    let g24 = circuit_sub(g18, g21);
    let g25 = circuit_mul(g23, g24);
    let g26 = circuit_add(g22, g22);
    let g27 = circuit_sub(g25, in0);
    let g28 = circuit_sub(g26, in1);
    let g29 = circuit_sub(g27, in0);
    let g30 = circuit_sub(g28, in1);
    let g31 = circuit_sub(in0, g29);
    let g32 = circuit_sub(in1, g30);
    let g33 = circuit_mul(g18, g31);
    let g34 = circuit_mul(g21, g32);
    let g35 = circuit_sub(g33, g34);
    let g36 = circuit_mul(g18, g32);
    let g37 = circuit_mul(g21, g31);
    let g38 = circuit_add(g36, g37);
    let g39 = circuit_sub(g35, in2);
    let g40 = circuit_sub(g38, in3);
    let g41 = circuit_sub(in6, g39);
    let g42 = circuit_sub(in7, g40);
    let g43 = circuit_sub(in4, g29);
    let g44 = circuit_sub(in5, g30);
    let g45 = circuit_mul(g43, g43);
    let g46 = circuit_mul(g44, g44);
    let g47 = circuit_add(g45, g46);
    let g48 = circuit_inverse(g47);
    let g49 = circuit_mul(g43, g48);
    let g50 = circuit_mul(g44, g48);
    let g51 = circuit_sub(in9, g50);
    let g52 = circuit_mul(g41, g49);
    let g53 = circuit_mul(g42, g51);
    let g54 = circuit_sub(g52, g53);
    let g55 = circuit_mul(g41, g51);
    let g56 = circuit_mul(g42, g49);
    let g57 = circuit_add(g55, g56);
    let g58 = circuit_mul(g54, g57);
    let g59 = circuit_add(g54, g57);
    let g60 = circuit_sub(g54, g57);
    let g61 = circuit_mul(g59, g60);
    let g62 = circuit_add(g58, g58);
    let g63 = circuit_sub(g61, g29);
    let g64 = circuit_sub(g62, g30);
    let g65 = circuit_sub(g63, in4);
    let g66 = circuit_sub(g64, in5);
    let g67 = circuit_sub(g29, g65);
    let g68 = circuit_sub(g30, g66);
    let g69 = circuit_mul(g54, g67);
    let g70 = circuit_mul(g57, g68);
    let g71 = circuit_sub(g69, g70);
    let g72 = circuit_mul(g54, g68);
    let g73 = circuit_mul(g57, g67);
    let g74 = circuit_add(g72, g73);
    let g75 = circuit_sub(g71, g39);
    let g76 = circuit_sub(g74, g40);
    let outputs = (g65, g66, g75, g76)
        .new_inputs()
        .next(t.x.a)
        .next(t.x.b)
        .next(t.y.a)
        .next(t.y.b)
        .next(q.x.a)
        .next(q.x.b)
        .next(q.y.a)
        .next(q.y.b)
        .next(u384 { limb0: 0x3, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .next(u384 { limb0: 0x0, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .done()
        .eval(modulus());
    let outputs = match outputs {
        Result::Ok(o) => o,
        Result::Err(_) => { return None; },
    };
    let o0 = outputs.get_output(g65);
    let o1 = outputs.get_output(g66);
    let o2 = outputs.get_output(g75);
    let o3 = outputs.get_output(g76);
    Some(mk_g2(F2 { a: o0, b: o1 }, F2 { a: o2, b: o3 }))
}
#[inline(never)]
fn g2_d4(t: G2) -> Option<G2> {
    core::internal::revoke_ap_tracking();
    let t = t.unbox();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let in4 = CircuitElement::<CircuitInput<4>> {};
    let in5 = CircuitElement::<CircuitInput<5>> {};
    let g0 = circuit_mul(in0, in1);
    let g1 = circuit_add(in0, in1);
    let g2 = circuit_sub(in0, in1);
    let g3 = circuit_mul(g1, g2);
    let g4 = circuit_add(g0, g0);
    let g5 = circuit_mul(g3, in4);
    let g6 = circuit_mul(g4, in4);
    let g7 = circuit_add(in2, in2);
    let g8 = circuit_add(in3, in3);
    let g9 = circuit_mul(g7, g7);
    let g10 = circuit_mul(g8, g8);
    let g11 = circuit_add(g9, g10);
    let g12 = circuit_inverse(g11);
    let g13 = circuit_mul(g7, g12);
    let g14 = circuit_mul(g8, g12);
    let g15 = circuit_sub(in5, g14);
    let g16 = circuit_mul(g5, g13);
    let g17 = circuit_mul(g6, g15);
    let g18 = circuit_sub(g16, g17);
    let g19 = circuit_mul(g5, g15);
    let g20 = circuit_mul(g6, g13);
    let g21 = circuit_add(g19, g20);
    let g22 = circuit_mul(g18, g21);
    let g23 = circuit_add(g18, g21);
    let g24 = circuit_sub(g18, g21);
    let g25 = circuit_mul(g23, g24);
    let g26 = circuit_add(g22, g22);
    let g27 = circuit_sub(g25, in0);
    let g28 = circuit_sub(g26, in1);
    let g29 = circuit_sub(g27, in0);
    let g30 = circuit_sub(g28, in1);
    let g31 = circuit_sub(in0, g29);
    let g32 = circuit_sub(in1, g30);
    let g33 = circuit_mul(g18, g31);
    let g34 = circuit_mul(g21, g32);
    let g35 = circuit_sub(g33, g34);
    let g36 = circuit_mul(g18, g32);
    let g37 = circuit_mul(g21, g31);
    let g38 = circuit_add(g36, g37);
    let g39 = circuit_sub(g35, in2);
    let g40 = circuit_sub(g38, in3);
    let g41 = circuit_mul(g29, g30);
    let g42 = circuit_add(g29, g30);
    let g43 = circuit_sub(g29, g30);
    let g44 = circuit_mul(g42, g43);
    let g45 = circuit_add(g41, g41);
    let g46 = circuit_mul(g44, in4);
    let g47 = circuit_mul(g45, in4);
    let g48 = circuit_add(g39, g39);
    let g49 = circuit_add(g40, g40);
    let g50 = circuit_mul(g48, g48);
    let g51 = circuit_mul(g49, g49);
    let g52 = circuit_add(g50, g51);
    let g53 = circuit_inverse(g52);
    let g54 = circuit_mul(g48, g53);
    let g55 = circuit_mul(g49, g53);
    let g56 = circuit_sub(in5, g55);
    let g57 = circuit_mul(g46, g54);
    let g58 = circuit_mul(g47, g56);
    let g59 = circuit_sub(g57, g58);
    let g60 = circuit_mul(g46, g56);
    let g61 = circuit_mul(g47, g54);
    let g62 = circuit_add(g60, g61);
    let g63 = circuit_mul(g59, g62);
    let g64 = circuit_add(g59, g62);
    let g65 = circuit_sub(g59, g62);
    let g66 = circuit_mul(g64, g65);
    let g67 = circuit_add(g63, g63);
    let g68 = circuit_sub(g66, g29);
    let g69 = circuit_sub(g67, g30);
    let g70 = circuit_sub(g68, g29);
    let g71 = circuit_sub(g69, g30);
    let g72 = circuit_sub(g29, g70);
    let g73 = circuit_sub(g30, g71);
    let g74 = circuit_mul(g59, g72);
    let g75 = circuit_mul(g62, g73);
    let g76 = circuit_sub(g74, g75);
    let g77 = circuit_mul(g59, g73);
    let g78 = circuit_mul(g62, g72);
    let g79 = circuit_add(g77, g78);
    let g80 = circuit_sub(g76, g39);
    let g81 = circuit_sub(g79, g40);
    let g82 = circuit_mul(g70, g71);
    let g83 = circuit_add(g70, g71);
    let g84 = circuit_sub(g70, g71);
    let g85 = circuit_mul(g83, g84);
    let g86 = circuit_add(g82, g82);
    let g87 = circuit_mul(g85, in4);
    let g88 = circuit_mul(g86, in4);
    let g89 = circuit_add(g80, g80);
    let g90 = circuit_add(g81, g81);
    let g91 = circuit_mul(g89, g89);
    let g92 = circuit_mul(g90, g90);
    let g93 = circuit_add(g91, g92);
    let g94 = circuit_inverse(g93);
    let g95 = circuit_mul(g89, g94);
    let g96 = circuit_mul(g90, g94);
    let g97 = circuit_sub(in5, g96);
    let g98 = circuit_mul(g87, g95);
    let g99 = circuit_mul(g88, g97);
    let g100 = circuit_sub(g98, g99);
    let g101 = circuit_mul(g87, g97);
    let g102 = circuit_mul(g88, g95);
    let g103 = circuit_add(g101, g102);
    let g104 = circuit_mul(g100, g103);
    let g105 = circuit_add(g100, g103);
    let g106 = circuit_sub(g100, g103);
    let g107 = circuit_mul(g105, g106);
    let g108 = circuit_add(g104, g104);
    let g109 = circuit_sub(g107, g70);
    let g110 = circuit_sub(g108, g71);
    let g111 = circuit_sub(g109, g70);
    let g112 = circuit_sub(g110, g71);
    let g113 = circuit_sub(g70, g111);
    let g114 = circuit_sub(g71, g112);
    let g115 = circuit_mul(g100, g113);
    let g116 = circuit_mul(g103, g114);
    let g117 = circuit_sub(g115, g116);
    let g118 = circuit_mul(g100, g114);
    let g119 = circuit_mul(g103, g113);
    let g120 = circuit_add(g118, g119);
    let g121 = circuit_sub(g117, g80);
    let g122 = circuit_sub(g120, g81);
    let g123 = circuit_mul(g111, g112);
    let g124 = circuit_add(g111, g112);
    let g125 = circuit_sub(g111, g112);
    let g126 = circuit_mul(g124, g125);
    let g127 = circuit_add(g123, g123);
    let g128 = circuit_mul(g126, in4);
    let g129 = circuit_mul(g127, in4);
    let g130 = circuit_add(g121, g121);
    let g131 = circuit_add(g122, g122);
    let g132 = circuit_mul(g130, g130);
    let g133 = circuit_mul(g131, g131);
    let g134 = circuit_add(g132, g133);
    let g135 = circuit_inverse(g134);
    let g136 = circuit_mul(g130, g135);
    let g137 = circuit_mul(g131, g135);
    let g138 = circuit_sub(in5, g137);
    let g139 = circuit_mul(g128, g136);
    let g140 = circuit_mul(g129, g138);
    let g141 = circuit_sub(g139, g140);
    let g142 = circuit_mul(g128, g138);
    let g143 = circuit_mul(g129, g136);
    let g144 = circuit_add(g142, g143);
    let g145 = circuit_mul(g141, g144);
    let g146 = circuit_add(g141, g144);
    let g147 = circuit_sub(g141, g144);
    let g148 = circuit_mul(g146, g147);
    let g149 = circuit_add(g145, g145);
    let g150 = circuit_sub(g148, g111);
    let g151 = circuit_sub(g149, g112);
    let g152 = circuit_sub(g150, g111);
    let g153 = circuit_sub(g151, g112);
    let g154 = circuit_sub(g111, g152);
    let g155 = circuit_sub(g112, g153);
    let g156 = circuit_mul(g141, g154);
    let g157 = circuit_mul(g144, g155);
    let g158 = circuit_sub(g156, g157);
    let g159 = circuit_mul(g141, g155);
    let g160 = circuit_mul(g144, g154);
    let g161 = circuit_add(g159, g160);
    let g162 = circuit_sub(g158, g121);
    let g163 = circuit_sub(g161, g122);
    let outputs = (g152, g153, g162, g163)
        .new_inputs()
        .next(t.x.a)
        .next(t.x.b)
        .next(t.y.a)
        .next(t.y.b)
        .next(u384 { limb0: 0x3, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .next(u384 { limb0: 0x0, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .done()
        .eval(modulus());
    let outputs = match outputs {
        Result::Ok(o) => o,
        Result::Err(_) => { return None; },
    };
    let o0 = outputs.get_output(g152);
    let o1 = outputs.get_output(g153);
    let o2 = outputs.get_output(g162);
    let o3 = outputs.get_output(g163);
    Some(mk_g2(F2 { a: o0, b: o1 }, F2 { a: o2, b: o3 }))
}
#[inline(never)]
fn g2_d4a(t: G2, q: G2) -> Option<G2> {
    core::internal::revoke_ap_tracking();
    let t = t.unbox();
    let q = q.unbox();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let in4 = CircuitElement::<CircuitInput<4>> {};
    let in5 = CircuitElement::<CircuitInput<5>> {};
    let in6 = CircuitElement::<CircuitInput<6>> {};
    let in7 = CircuitElement::<CircuitInput<7>> {};
    let in8 = CircuitElement::<CircuitInput<8>> {};
    let in9 = CircuitElement::<CircuitInput<9>> {};
    let g0 = circuit_mul(in0, in1);
    let g1 = circuit_add(in0, in1);
    let g2 = circuit_sub(in0, in1);
    let g3 = circuit_mul(g1, g2);
    let g4 = circuit_add(g0, g0);
    let g5 = circuit_mul(g3, in8);
    let g6 = circuit_mul(g4, in8);
    let g7 = circuit_add(in2, in2);
    let g8 = circuit_add(in3, in3);
    let g9 = circuit_mul(g7, g7);
    let g10 = circuit_mul(g8, g8);
    let g11 = circuit_add(g9, g10);
    let g12 = circuit_inverse(g11);
    let g13 = circuit_mul(g7, g12);
    let g14 = circuit_mul(g8, g12);
    let g15 = circuit_sub(in9, g14);
    let g16 = circuit_mul(g5, g13);
    let g17 = circuit_mul(g6, g15);
    let g18 = circuit_sub(g16, g17);
    let g19 = circuit_mul(g5, g15);
    let g20 = circuit_mul(g6, g13);
    let g21 = circuit_add(g19, g20);
    let g22 = circuit_mul(g18, g21);
    let g23 = circuit_add(g18, g21);
    let g24 = circuit_sub(g18, g21);
    let g25 = circuit_mul(g23, g24);
    let g26 = circuit_add(g22, g22);
    let g27 = circuit_sub(g25, in0);
    let g28 = circuit_sub(g26, in1);
    let g29 = circuit_sub(g27, in0);
    let g30 = circuit_sub(g28, in1);
    let g31 = circuit_sub(in0, g29);
    let g32 = circuit_sub(in1, g30);
    let g33 = circuit_mul(g18, g31);
    let g34 = circuit_mul(g21, g32);
    let g35 = circuit_sub(g33, g34);
    let g36 = circuit_mul(g18, g32);
    let g37 = circuit_mul(g21, g31);
    let g38 = circuit_add(g36, g37);
    let g39 = circuit_sub(g35, in2);
    let g40 = circuit_sub(g38, in3);
    let g41 = circuit_mul(g29, g30);
    let g42 = circuit_add(g29, g30);
    let g43 = circuit_sub(g29, g30);
    let g44 = circuit_mul(g42, g43);
    let g45 = circuit_add(g41, g41);
    let g46 = circuit_mul(g44, in8);
    let g47 = circuit_mul(g45, in8);
    let g48 = circuit_add(g39, g39);
    let g49 = circuit_add(g40, g40);
    let g50 = circuit_mul(g48, g48);
    let g51 = circuit_mul(g49, g49);
    let g52 = circuit_add(g50, g51);
    let g53 = circuit_inverse(g52);
    let g54 = circuit_mul(g48, g53);
    let g55 = circuit_mul(g49, g53);
    let g56 = circuit_sub(in9, g55);
    let g57 = circuit_mul(g46, g54);
    let g58 = circuit_mul(g47, g56);
    let g59 = circuit_sub(g57, g58);
    let g60 = circuit_mul(g46, g56);
    let g61 = circuit_mul(g47, g54);
    let g62 = circuit_add(g60, g61);
    let g63 = circuit_mul(g59, g62);
    let g64 = circuit_add(g59, g62);
    let g65 = circuit_sub(g59, g62);
    let g66 = circuit_mul(g64, g65);
    let g67 = circuit_add(g63, g63);
    let g68 = circuit_sub(g66, g29);
    let g69 = circuit_sub(g67, g30);
    let g70 = circuit_sub(g68, g29);
    let g71 = circuit_sub(g69, g30);
    let g72 = circuit_sub(g29, g70);
    let g73 = circuit_sub(g30, g71);
    let g74 = circuit_mul(g59, g72);
    let g75 = circuit_mul(g62, g73);
    let g76 = circuit_sub(g74, g75);
    let g77 = circuit_mul(g59, g73);
    let g78 = circuit_mul(g62, g72);
    let g79 = circuit_add(g77, g78);
    let g80 = circuit_sub(g76, g39);
    let g81 = circuit_sub(g79, g40);
    let g82 = circuit_mul(g70, g71);
    let g83 = circuit_add(g70, g71);
    let g84 = circuit_sub(g70, g71);
    let g85 = circuit_mul(g83, g84);
    let g86 = circuit_add(g82, g82);
    let g87 = circuit_mul(g85, in8);
    let g88 = circuit_mul(g86, in8);
    let g89 = circuit_add(g80, g80);
    let g90 = circuit_add(g81, g81);
    let g91 = circuit_mul(g89, g89);
    let g92 = circuit_mul(g90, g90);
    let g93 = circuit_add(g91, g92);
    let g94 = circuit_inverse(g93);
    let g95 = circuit_mul(g89, g94);
    let g96 = circuit_mul(g90, g94);
    let g97 = circuit_sub(in9, g96);
    let g98 = circuit_mul(g87, g95);
    let g99 = circuit_mul(g88, g97);
    let g100 = circuit_sub(g98, g99);
    let g101 = circuit_mul(g87, g97);
    let g102 = circuit_mul(g88, g95);
    let g103 = circuit_add(g101, g102);
    let g104 = circuit_mul(g100, g103);
    let g105 = circuit_add(g100, g103);
    let g106 = circuit_sub(g100, g103);
    let g107 = circuit_mul(g105, g106);
    let g108 = circuit_add(g104, g104);
    let g109 = circuit_sub(g107, g70);
    let g110 = circuit_sub(g108, g71);
    let g111 = circuit_sub(g109, g70);
    let g112 = circuit_sub(g110, g71);
    let g113 = circuit_sub(g70, g111);
    let g114 = circuit_sub(g71, g112);
    let g115 = circuit_mul(g100, g113);
    let g116 = circuit_mul(g103, g114);
    let g117 = circuit_sub(g115, g116);
    let g118 = circuit_mul(g100, g114);
    let g119 = circuit_mul(g103, g113);
    let g120 = circuit_add(g118, g119);
    let g121 = circuit_sub(g117, g80);
    let g122 = circuit_sub(g120, g81);
    let g123 = circuit_mul(g111, g112);
    let g124 = circuit_add(g111, g112);
    let g125 = circuit_sub(g111, g112);
    let g126 = circuit_mul(g124, g125);
    let g127 = circuit_add(g123, g123);
    let g128 = circuit_mul(g126, in8);
    let g129 = circuit_mul(g127, in8);
    let g130 = circuit_add(g121, g121);
    let g131 = circuit_add(g122, g122);
    let g132 = circuit_mul(g130, g130);
    let g133 = circuit_mul(g131, g131);
    let g134 = circuit_add(g132, g133);
    let g135 = circuit_inverse(g134);
    let g136 = circuit_mul(g130, g135);
    let g137 = circuit_mul(g131, g135);
    let g138 = circuit_sub(in9, g137);
    let g139 = circuit_mul(g128, g136);
    let g140 = circuit_mul(g129, g138);
    let g141 = circuit_sub(g139, g140);
    let g142 = circuit_mul(g128, g138);
    let g143 = circuit_mul(g129, g136);
    let g144 = circuit_add(g142, g143);
    let g145 = circuit_mul(g141, g144);
    let g146 = circuit_add(g141, g144);
    let g147 = circuit_sub(g141, g144);
    let g148 = circuit_mul(g146, g147);
    let g149 = circuit_add(g145, g145);
    let g150 = circuit_sub(g148, g111);
    let g151 = circuit_sub(g149, g112);
    let g152 = circuit_sub(g150, g111);
    let g153 = circuit_sub(g151, g112);
    let g154 = circuit_sub(g111, g152);
    let g155 = circuit_sub(g112, g153);
    let g156 = circuit_mul(g141, g154);
    let g157 = circuit_mul(g144, g155);
    let g158 = circuit_sub(g156, g157);
    let g159 = circuit_mul(g141, g155);
    let g160 = circuit_mul(g144, g154);
    let g161 = circuit_add(g159, g160);
    let g162 = circuit_sub(g158, g121);
    let g163 = circuit_sub(g161, g122);
    let g164 = circuit_sub(in6, g162);
    let g165 = circuit_sub(in7, g163);
    let g166 = circuit_sub(in4, g152);
    let g167 = circuit_sub(in5, g153);
    let g168 = circuit_mul(g166, g166);
    let g169 = circuit_mul(g167, g167);
    let g170 = circuit_add(g168, g169);
    let g171 = circuit_inverse(g170);
    let g172 = circuit_mul(g166, g171);
    let g173 = circuit_mul(g167, g171);
    let g174 = circuit_sub(in9, g173);
    let g175 = circuit_mul(g164, g172);
    let g176 = circuit_mul(g165, g174);
    let g177 = circuit_sub(g175, g176);
    let g178 = circuit_mul(g164, g174);
    let g179 = circuit_mul(g165, g172);
    let g180 = circuit_add(g178, g179);
    let g181 = circuit_mul(g177, g180);
    let g182 = circuit_add(g177, g180);
    let g183 = circuit_sub(g177, g180);
    let g184 = circuit_mul(g182, g183);
    let g185 = circuit_add(g181, g181);
    let g186 = circuit_sub(g184, g152);
    let g187 = circuit_sub(g185, g153);
    let g188 = circuit_sub(g186, in4);
    let g189 = circuit_sub(g187, in5);
    let g190 = circuit_sub(g152, g188);
    let g191 = circuit_sub(g153, g189);
    let g192 = circuit_mul(g177, g190);
    let g193 = circuit_mul(g180, g191);
    let g194 = circuit_sub(g192, g193);
    let g195 = circuit_mul(g177, g191);
    let g196 = circuit_mul(g180, g190);
    let g197 = circuit_add(g195, g196);
    let g198 = circuit_sub(g194, g162);
    let g199 = circuit_sub(g197, g163);
    let outputs = (g188, g189, g198, g199)
        .new_inputs()
        .next(t.x.a)
        .next(t.x.b)
        .next(t.y.a)
        .next(t.y.b)
        .next(q.x.a)
        .next(q.x.b)
        .next(q.y.a)
        .next(q.y.b)
        .next(u384 { limb0: 0x3, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .next(u384 { limb0: 0x0, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .done()
        .eval(modulus());
    let outputs = match outputs {
        Result::Ok(o) => o,
        Result::Err(_) => { return None; },
    };
    let o0 = outputs.get_output(g188);
    let o1 = outputs.get_output(g189);
    let o2 = outputs.get_output(g198);
    let o3 = outputs.get_output(g199);
    Some(mk_g2(F2 { a: o0, b: o1 }, F2 { a: o2, b: o3 }))
}
#[inline(never)]
fn g1_d0a(t: G1, q: G1) -> Option<G1> {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let g0 = circuit_sub(in3, in1);
    let g1 = circuit_sub(in2, in0);
    let g2 = circuit_inverse(g1);
    let g3 = circuit_mul(g0, g2);
    let g4 = circuit_mul(g3, g3);
    let g5 = circuit_sub(g4, in0);
    let g6 = circuit_sub(g5, in2);
    let g7 = circuit_sub(in0, g6);
    let g8 = circuit_mul(g3, g7);
    let g9 = circuit_sub(g8, in1);
    let outputs = (g6, g9)
        .new_inputs()
        .next(t.x)
        .next(t.y)
        .next(q.x)
        .next(q.y)
        .done()
        .eval(modulus());
    let outputs = match outputs {
        Result::Ok(o) => o,
        Result::Err(_) => { return None; },
    };
    let o0 = outputs.get_output(g6);
    let o1 = outputs.get_output(g9);
    Some(G1 { x: o0, y: o1 })
}
#[inline(never)]
fn g1_d1(t: G1) -> Option<G1> {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let g0 = circuit_mul(in0, in0);
    let g1 = circuit_mul(in2, g0);
    let g2 = circuit_add(in1, in1);
    let g3 = circuit_inverse(g2);
    let g4 = circuit_mul(g1, g3);
    let g5 = circuit_mul(g4, g4);
    let g6 = circuit_sub(g5, in0);
    let g7 = circuit_sub(g6, in0);
    let g8 = circuit_sub(in0, g7);
    let g9 = circuit_mul(g4, g8);
    let g10 = circuit_sub(g9, in1);
    let outputs = (g7, g10)
        .new_inputs()
        .next(t.x)
        .next(t.y)
        .next(u384 { limb0: 0x3, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .done()
        .eval(modulus());
    let outputs = match outputs {
        Result::Ok(o) => o,
        Result::Err(_) => { return None; },
    };
    let o0 = outputs.get_output(g7);
    let o1 = outputs.get_output(g10);
    Some(G1 { x: o0, y: o1 })
}
#[inline(never)]
fn g1_d1a(t: G1, q: G1) -> Option<G1> {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let in4 = CircuitElement::<CircuitInput<4>> {};
    let g0 = circuit_mul(in0, in0);
    let g1 = circuit_mul(in4, g0);
    let g2 = circuit_add(in1, in1);
    let g3 = circuit_inverse(g2);
    let g4 = circuit_mul(g1, g3);
    let g5 = circuit_mul(g4, g4);
    let g6 = circuit_sub(g5, in0);
    let g7 = circuit_sub(g6, in0);
    let g8 = circuit_sub(in0, g7);
    let g9 = circuit_mul(g4, g8);
    let g10 = circuit_sub(g9, in1);
    let g11 = circuit_sub(in3, g10);
    let g12 = circuit_sub(in2, g7);
    let g13 = circuit_inverse(g12);
    let g14 = circuit_mul(g11, g13);
    let g15 = circuit_mul(g14, g14);
    let g16 = circuit_sub(g15, g7);
    let g17 = circuit_sub(g16, in2);
    let g18 = circuit_sub(g7, g17);
    let g19 = circuit_mul(g14, g18);
    let g20 = circuit_sub(g19, g10);
    let outputs = (g17, g20)
        .new_inputs()
        .next(t.x)
        .next(t.y)
        .next(q.x)
        .next(q.y)
        .next(u384 { limb0: 0x3, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .done()
        .eval(modulus());
    let outputs = match outputs {
        Result::Ok(o) => o,
        Result::Err(_) => { return None; },
    };
    let o0 = outputs.get_output(g17);
    let o1 = outputs.get_output(g20);
    Some(G1 { x: o0, y: o1 })
}
#[inline(never)]
fn g1_d4(t: G1) -> Option<G1> {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let g0 = circuit_mul(in0, in0);
    let g1 = circuit_mul(in2, g0);
    let g2 = circuit_add(in1, in1);
    let g3 = circuit_inverse(g2);
    let g4 = circuit_mul(g1, g3);
    let g5 = circuit_mul(g4, g4);
    let g6 = circuit_sub(g5, in0);
    let g7 = circuit_sub(g6, in0);
    let g8 = circuit_sub(in0, g7);
    let g9 = circuit_mul(g4, g8);
    let g10 = circuit_sub(g9, in1);
    let g11 = circuit_mul(g7, g7);
    let g12 = circuit_mul(in2, g11);
    let g13 = circuit_add(g10, g10);
    let g14 = circuit_inverse(g13);
    let g15 = circuit_mul(g12, g14);
    let g16 = circuit_mul(g15, g15);
    let g17 = circuit_sub(g16, g7);
    let g18 = circuit_sub(g17, g7);
    let g19 = circuit_sub(g7, g18);
    let g20 = circuit_mul(g15, g19);
    let g21 = circuit_sub(g20, g10);
    let g22 = circuit_mul(g18, g18);
    let g23 = circuit_mul(in2, g22);
    let g24 = circuit_add(g21, g21);
    let g25 = circuit_inverse(g24);
    let g26 = circuit_mul(g23, g25);
    let g27 = circuit_mul(g26, g26);
    let g28 = circuit_sub(g27, g18);
    let g29 = circuit_sub(g28, g18);
    let g30 = circuit_sub(g18, g29);
    let g31 = circuit_mul(g26, g30);
    let g32 = circuit_sub(g31, g21);
    let g33 = circuit_mul(g29, g29);
    let g34 = circuit_mul(in2, g33);
    let g35 = circuit_add(g32, g32);
    let g36 = circuit_inverse(g35);
    let g37 = circuit_mul(g34, g36);
    let g38 = circuit_mul(g37, g37);
    let g39 = circuit_sub(g38, g29);
    let g40 = circuit_sub(g39, g29);
    let g41 = circuit_sub(g29, g40);
    let g42 = circuit_mul(g37, g41);
    let g43 = circuit_sub(g42, g32);
    let outputs = (g40, g43)
        .new_inputs()
        .next(t.x)
        .next(t.y)
        .next(u384 { limb0: 0x3, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .done()
        .eval(modulus());
    let outputs = match outputs {
        Result::Ok(o) => o,
        Result::Err(_) => { return None; },
    };
    let o0 = outputs.get_output(g40);
    let o1 = outputs.get_output(g43);
    Some(G1 { x: o0, y: o1 })
}
#[inline(never)]
fn g1_d4a(t: G1, q: G1) -> Option<G1> {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let in4 = CircuitElement::<CircuitInput<4>> {};
    let g0 = circuit_mul(in0, in0);
    let g1 = circuit_mul(in4, g0);
    let g2 = circuit_add(in1, in1);
    let g3 = circuit_inverse(g2);
    let g4 = circuit_mul(g1, g3);
    let g5 = circuit_mul(g4, g4);
    let g6 = circuit_sub(g5, in0);
    let g7 = circuit_sub(g6, in0);
    let g8 = circuit_sub(in0, g7);
    let g9 = circuit_mul(g4, g8);
    let g10 = circuit_sub(g9, in1);
    let g11 = circuit_mul(g7, g7);
    let g12 = circuit_mul(in4, g11);
    let g13 = circuit_add(g10, g10);
    let g14 = circuit_inverse(g13);
    let g15 = circuit_mul(g12, g14);
    let g16 = circuit_mul(g15, g15);
    let g17 = circuit_sub(g16, g7);
    let g18 = circuit_sub(g17, g7);
    let g19 = circuit_sub(g7, g18);
    let g20 = circuit_mul(g15, g19);
    let g21 = circuit_sub(g20, g10);
    let g22 = circuit_mul(g18, g18);
    let g23 = circuit_mul(in4, g22);
    let g24 = circuit_add(g21, g21);
    let g25 = circuit_inverse(g24);
    let g26 = circuit_mul(g23, g25);
    let g27 = circuit_mul(g26, g26);
    let g28 = circuit_sub(g27, g18);
    let g29 = circuit_sub(g28, g18);
    let g30 = circuit_sub(g18, g29);
    let g31 = circuit_mul(g26, g30);
    let g32 = circuit_sub(g31, g21);
    let g33 = circuit_mul(g29, g29);
    let g34 = circuit_mul(in4, g33);
    let g35 = circuit_add(g32, g32);
    let g36 = circuit_inverse(g35);
    let g37 = circuit_mul(g34, g36);
    let g38 = circuit_mul(g37, g37);
    let g39 = circuit_sub(g38, g29);
    let g40 = circuit_sub(g39, g29);
    let g41 = circuit_sub(g29, g40);
    let g42 = circuit_mul(g37, g41);
    let g43 = circuit_sub(g42, g32);
    let g44 = circuit_sub(in3, g43);
    let g45 = circuit_sub(in2, g40);
    let g46 = circuit_inverse(g45);
    let g47 = circuit_mul(g44, g46);
    let g48 = circuit_mul(g47, g47);
    let g49 = circuit_sub(g48, g40);
    let g50 = circuit_sub(g49, in2);
    let g51 = circuit_sub(g40, g50);
    let g52 = circuit_mul(g47, g51);
    let g53 = circuit_sub(g52, g43);
    let outputs = (g50, g53)
        .new_inputs()
        .next(t.x)
        .next(t.y)
        .next(q.x)
        .next(q.y)
        .next(u384 { limb0: 0x3, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .done()
        .eval(modulus());
    let outputs = match outputs {
        Result::Ok(o) => o,
        Result::Err(_) => { return None; },
    };
    let o0 = outputs.get_output(g50);
    let o1 = outputs.get_output(g53);
    Some(G1 { x: o0, y: o1 })
}
#[inline(never)]
fn g1_endo(p: G1, t: G1) -> (u384, u384) {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let in4 = CircuitElement::<CircuitInput<4>> {};
    let g0 = circuit_mul(in4, in0);
    let g1 = circuit_sub(g0, in2);
    let g2 = circuit_add(in1, in3);
    let outputs = (g1, g2)
        .new_inputs()
        .next(p.x)
        .next(p.y)
        .next(t.x)
        .next(t.y)
        .next(u384 { limb0: 0x620a00022e01fffffffefffe, limb1: 0xddb3a93be6f89688de17d813, limb2: 0xdf76ce51ba69c6076a0f77ea, limb3: 0x5f19672f })
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g1);
    let o1 = outputs.get_output(g2);
    (o0, o1)
}
#[inline(never)]
fn g2_endo(q: G2, t: G2) -> (F2, F2) {
    core::internal::revoke_ap_tracking();
    let q = q.unbox();
    let t = t.unbox();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let in4 = CircuitElement::<CircuitInput<4>> {};
    let in5 = CircuitElement::<CircuitInput<5>> {};
    let in6 = CircuitElement::<CircuitInput<6>> {};
    let in7 = CircuitElement::<CircuitInput<7>> {};
    let in8 = CircuitElement::<CircuitInput<8>> {};
    let in9 = CircuitElement::<CircuitInput<9>> {};
    let in10 = CircuitElement::<CircuitInput<10>> {};
    let in11 = CircuitElement::<CircuitInput<11>> {};
    let g0 = circuit_sub(in8, in1);
    let g1 = circuit_mul(in0, in8);
    let g2 = circuit_mul(g0, in9);
    let g3 = circuit_sub(g1, g2);
    let g4 = circuit_mul(in0, in9);
    let g5 = circuit_mul(g0, in8);
    let g6 = circuit_add(g4, g5);
    let g7 = circuit_sub(in8, in3);
    let g8 = circuit_mul(in2, in10);
    let g9 = circuit_mul(g7, in11);
    let g10 = circuit_sub(g8, g9);
    let g11 = circuit_mul(in2, in11);
    let g12 = circuit_mul(g7, in10);
    let g13 = circuit_add(g11, g12);
    let g14 = circuit_sub(g3, in4);
    let g15 = circuit_sub(g6, in5);
    let g16 = circuit_add(g10, in6);
    let g17 = circuit_add(g13, in7);
    let outputs = (g14, g15, g16, g17)
        .new_inputs()
        .next(q.x.a)
        .next(q.x.b)
        .next(q.y.a)
        .next(q.y.b)
        .next(t.x.a)
        .next(t.x.b)
        .next(t.y.a)
        .next(t.y.b)
        .next(u384 { limb0: 0x0, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .next(u384 { limb0: 0x4f49fffd8bfd00000000aaad, limb1: 0x897d29650fb85f9b409427eb, limb2: 0x63d4de85aa0d857d89759ad4, limb3: 0x1a0111ea397fe699ec024086 })
        .next(u384 { limb0: 0x3e67fa0af1ee7b04121bdea2, limb1: 0xef396489f61eb45e304466cf, limb2: 0xd77a2cd91c3dedd930b1cf60, limb3: 0x135203e60180a68ee2e9c448 })
        .next(u384 { limb0: 0x72ec05f4c81084fbede3cc09, limb1: 0x77f76e17009241c5ee67992f, limb2: 0x6bd17ffe48395dabc2d3435e, limb3: 0x6af0e0437ff400b6831e36d })
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g14);
    let o1 = outputs.get_output(g15);
    let o2 = outputs.get_output(g16);
    let o3 = outputs.get_output(g17);
    (F2 { a: o0, b: o1 }, F2 { a: o2, b: o3 })
}
#[inline(never)]
fn g2_psis(q: G2) -> (G2, G2, G2) {
    core::internal::revoke_ap_tracking();
    let q = q.unbox();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let in4 = CircuitElement::<CircuitInput<4>> {};
    let in5 = CircuitElement::<CircuitInput<5>> {};
    let in6 = CircuitElement::<CircuitInput<6>> {};
    let in7 = CircuitElement::<CircuitInput<7>> {};
    let g0 = circuit_sub(in4, in1);
    let g1 = circuit_mul(in0, in4);
    let g2 = circuit_mul(g0, in5);
    let g3 = circuit_sub(g1, g2);
    let g4 = circuit_mul(in0, in5);
    let g5 = circuit_mul(g0, in4);
    let g6 = circuit_add(g4, g5);
    let g7 = circuit_sub(in4, in3);
    let g8 = circuit_mul(in2, in6);
    let g9 = circuit_mul(g7, in7);
    let g10 = circuit_sub(g8, g9);
    let g11 = circuit_mul(in2, in7);
    let g12 = circuit_mul(g7, in6);
    let g13 = circuit_add(g11, g12);
    let g14 = circuit_sub(in4, g6);
    let g15 = circuit_mul(g3, in4);
    let g16 = circuit_mul(g14, in5);
    let g17 = circuit_sub(g15, g16);
    let g18 = circuit_mul(g3, in5);
    let g19 = circuit_mul(g14, in4);
    let g20 = circuit_add(g18, g19);
    let g21 = circuit_sub(in4, g13);
    let g22 = circuit_mul(g10, in6);
    let g23 = circuit_mul(g21, in7);
    let g24 = circuit_sub(g22, g23);
    let g25 = circuit_mul(g10, in7);
    let g26 = circuit_mul(g21, in6);
    let g27 = circuit_add(g25, g26);
    let g28 = circuit_sub(in4, g20);
    let g29 = circuit_mul(g17, in4);
    let g30 = circuit_mul(g28, in5);
    let g31 = circuit_sub(g29, g30);
    let g32 = circuit_mul(g17, in5);
    let g33 = circuit_mul(g28, in4);
    let g34 = circuit_add(g32, g33);
    let g35 = circuit_sub(in4, g27);
    let g36 = circuit_mul(g24, in6);
    let g37 = circuit_mul(g35, in7);
    let g38 = circuit_sub(g36, g37);
    let g39 = circuit_mul(g24, in7);
    let g40 = circuit_mul(g35, in6);
    let g41 = circuit_add(g39, g40);
    let g42 = circuit_sub(in4, g10);
    let g43 = circuit_sub(in4, g13);
    let g44 = circuit_sub(in4, g38);
    let g45 = circuit_sub(in4, g41);
    let outputs = (g3, g6, g42, g43, g17, g20, g24, g27, g31, g34, g44, g45)
        .new_inputs()
        .next(q.x.a)
        .next(q.x.b)
        .next(q.y.a)
        .next(q.y.b)
        .next(u384 { limb0: 0x0, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .next(u384 { limb0: 0x4f49fffd8bfd00000000aaad, limb1: 0x897d29650fb85f9b409427eb, limb2: 0x63d4de85aa0d857d89759ad4, limb3: 0x1a0111ea397fe699ec024086 })
        .next(u384 { limb0: 0x3e67fa0af1ee7b04121bdea2, limb1: 0xef396489f61eb45e304466cf, limb2: 0xd77a2cd91c3dedd930b1cf60, limb3: 0x135203e60180a68ee2e9c448 })
        .next(u384 { limb0: 0x72ec05f4c81084fbede3cc09, limb1: 0x77f76e17009241c5ee67992f, limb2: 0x6bd17ffe48395dabc2d3435e, limb3: 0x6af0e0437ff400b6831e36d })
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g3);
    let o1 = outputs.get_output(g6);
    let o2 = outputs.get_output(g42);
    let o3 = outputs.get_output(g43);
    let o4 = outputs.get_output(g17);
    let o5 = outputs.get_output(g20);
    let o6 = outputs.get_output(g24);
    let o7 = outputs.get_output(g27);
    let o8 = outputs.get_output(g31);
    let o9 = outputs.get_output(g34);
    let o10 = outputs.get_output(g44);
    let o11 = outputs.get_output(g45);
    (mk_g2(F2 { a: o0, b: o1 }, F2 { a: o2, b: o3 }), mk_g2(F2 { a: o4, b: o5 }, F2 { a: o6, b: o7 }), mk_g2(F2 { a: o8, b: o9 }, F2 { a: o10, b: o11 }))
}
#[inline(never)]
fn g1_curve(p: G1) -> u384 {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let g0 = circuit_mul(in1, in1);
    let g1 = circuit_mul(in0, in0);
    let g2 = circuit_mul(g1, in0);
    let g3 = circuit_sub(g0, g2);
    let g4 = circuit_sub(g3, in2);
    let outputs = (g4,)
        .new_inputs()
        .next(p.x)
        .next(p.y)
        .next(u384 { limb0: 0x4, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g4);
    o0
}
#[inline(never)]
fn g2_curve(q: G2) -> F2 {
    core::internal::revoke_ap_tracking();
    let q = q.unbox();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let in4 = CircuitElement::<CircuitInput<4>> {};
    let g0 = circuit_mul(in2, in3);
    let g1 = circuit_add(in2, in3);
    let g2 = circuit_sub(in2, in3);
    let g3 = circuit_mul(g1, g2);
    let g4 = circuit_add(g0, g0);
    let g5 = circuit_mul(in0, in1);
    let g6 = circuit_add(in0, in1);
    let g7 = circuit_sub(in0, in1);
    let g8 = circuit_mul(g6, g7);
    let g9 = circuit_add(g5, g5);
    let g10 = circuit_mul(g8, in0);
    let g11 = circuit_mul(g9, in1);
    let g12 = circuit_sub(g10, g11);
    let g13 = circuit_mul(g8, in1);
    let g14 = circuit_mul(g9, in0);
    let g15 = circuit_add(g13, g14);
    let g16 = circuit_sub(g3, g12);
    let g17 = circuit_sub(g4, g15);
    let g18 = circuit_sub(g16, in4);
    let g19 = circuit_sub(g17, in4);
    let outputs = (g18, g19)
        .new_inputs()
        .next(q.x.a)
        .next(q.x.b)
        .next(q.y.a)
        .next(q.y.b)
        .next(u384 { limb0: 0x4, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g18);
    let o1 = outputs.get_output(g19);
    F2 { a: o0, b: o1 }
}
#[inline(never)]
fn g1_rhs(x: u384) -> u384 {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let g0 = circuit_mul(in0, in0);
    let g1 = circuit_mul(g0, in0);
    let g2 = circuit_add(g1, in1);
    let outputs = (g2,)
        .new_inputs()
        .next(x)
        .next(u384 { limb0: 0x4, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g2);
    o0
}
#[inline(never)]
fn fp_neg(v: u384) -> u384 {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let g0 = circuit_sub(in1, in0);
    let outputs = (g0,)
        .new_inputs()
        .next(v)
        .next(u384 { limb0: 0x0, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g0);
    o0
}
#[inline(never)]
fn f2_neg(v: F2) -> F2 {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let g0 = circuit_sub(in2, in0);
    let g1 = circuit_sub(in2, in1);
    let outputs = (g0, g1)
        .new_inputs()
        .next(v.a)
        .next(v.b)
        .next(u384 { limb0: 0x0, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g0);
    let o1 = outputs.get_output(g1);
    F2 { a: o0, b: o1 }
}
#[inline(never)]
fn swu1_den(u: u384) -> u384 {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let g0 = circuit_mul(in0, in0);
    let g1 = circuit_mul(in1, g0);
    let g2 = circuit_mul(g1, g1);
    let g3 = circuit_add(g2, g1);
    let outputs = (g3,)
        .new_inputs()
        .next(u)
        .next(u384 { limb0: 0xb, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g3);
    o0
}
#[inline(never)]
fn swu1_x1(d: u384) -> u384 {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let in4 = CircuitElement::<CircuitInput<4>> {};
    let g0 = circuit_inverse(in2);
    let g1 = circuit_mul(in1, g0);
    let g2 = circuit_sub(in3, g1);
    let g3 = circuit_inverse(in0);
    let g4 = circuit_add(in4, g3);
    let g5 = circuit_mul(g2, g4);
    let outputs = (g5,)
        .new_inputs()
        .next(d)
        .next(u384 { limb0: 0x316ceaa5d1cc48e98e172be0, limb1: 0xa0b9c14fcef35ef55a23215a, limb2: 0x753eee3b2016c1f0f24f4070, limb3: 0x12e2908d11688030018b12e8 })
        .next(u384 { limb0: 0xa0e0f97f5cf428082d584c1d, limb1: 0xd8e8981aefd881ac98936f8d, limb2: 0xc96d4982b0ea985383ee66a8, limb3: 0x144698a3b8e9433d693a02 })
        .next(u384 { limb0: 0x0, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .next(u384 { limb0: 0x1, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g5);
    o0
}
#[inline(never)]
fn swu1_g(x1: u384, u: u384) -> (u384, u384, u384) {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let in4 = CircuitElement::<CircuitInput<4>> {};
    let g0 = circuit_mul(in1, in1);
    let g1 = circuit_mul(in2, g0);
    let g2 = circuit_mul(g1, in0);
    let g3 = circuit_mul(in0, in0);
    let g4 = circuit_add(g3, in3);
    let g5 = circuit_mul(g4, in0);
    let g6 = circuit_add(g5, in4);
    let g7 = circuit_mul(g2, g2);
    let g8 = circuit_add(g7, in3);
    let g9 = circuit_mul(g8, g2);
    let g10 = circuit_add(g9, in4);
    let outputs = (g6, g2, g10)
        .new_inputs()
        .next(x1)
        .next(u)
        .next(u384 { limb0: 0xb, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .next(u384 { limb0: 0xa0e0f97f5cf428082d584c1d, limb1: 0xd8e8981aefd881ac98936f8d, limb2: 0xc96d4982b0ea985383ee66a8, limb3: 0x144698a3b8e9433d693a02 })
        .next(u384 { limb0: 0x316ceaa5d1cc48e98e172be0, limb1: 0xa0b9c14fcef35ef55a23215a, limb2: 0x753eee3b2016c1f0f24f4070, limb3: 0x12e2908d11688030018b12e8 })
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g6);
    let o1 = outputs.get_output(g2);
    let o2 = outputs.get_output(g10);
    (o0, o1, o2)
}
#[inline(never)]
fn iso1_den(x: u384) -> (u384, u384) {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let in4 = CircuitElement::<CircuitInput<4>> {};
    let in5 = CircuitElement::<CircuitInput<5>> {};
    let in6 = CircuitElement::<CircuitInput<6>> {};
    let in7 = CircuitElement::<CircuitInput<7>> {};
    let in8 = CircuitElement::<CircuitInput<8>> {};
    let in9 = CircuitElement::<CircuitInput<9>> {};
    let in10 = CircuitElement::<CircuitInput<10>> {};
    let in11 = CircuitElement::<CircuitInput<11>> {};
    let in12 = CircuitElement::<CircuitInput<12>> {};
    let in13 = CircuitElement::<CircuitInput<13>> {};
    let in14 = CircuitElement::<CircuitInput<14>> {};
    let in15 = CircuitElement::<CircuitInput<15>> {};
    let in16 = CircuitElement::<CircuitInput<16>> {};
    let in17 = CircuitElement::<CircuitInput<17>> {};
    let in18 = CircuitElement::<CircuitInput<18>> {};
    let in19 = CircuitElement::<CircuitInput<19>> {};
    let in20 = CircuitElement::<CircuitInput<20>> {};
    let in21 = CircuitElement::<CircuitInput<21>> {};
    let in22 = CircuitElement::<CircuitInput<22>> {};
    let in23 = CircuitElement::<CircuitInput<23>> {};
    let in24 = CircuitElement::<CircuitInput<24>> {};
    let in25 = CircuitElement::<CircuitInput<25>> {};
    let in26 = CircuitElement::<CircuitInput<26>> {};
    let g0 = circuit_mul(in1, in0);
    let g1 = circuit_add(g0, in2);
    let g2 = circuit_mul(g1, in0);
    let g3 = circuit_add(g2, in3);
    let g4 = circuit_mul(g3, in0);
    let g5 = circuit_add(g4, in4);
    let g6 = circuit_mul(g5, in0);
    let g7 = circuit_add(g6, in5);
    let g8 = circuit_mul(g7, in0);
    let g9 = circuit_add(g8, in6);
    let g10 = circuit_mul(g9, in0);
    let g11 = circuit_add(g10, in7);
    let g12 = circuit_mul(g11, in0);
    let g13 = circuit_add(g12, in8);
    let g14 = circuit_mul(g13, in0);
    let g15 = circuit_add(g14, in9);
    let g16 = circuit_mul(g15, in0);
    let g17 = circuit_add(g16, in10);
    let g18 = circuit_mul(g17, in0);
    let g19 = circuit_add(g18, in11);
    let g20 = circuit_mul(in1, in0);
    let g21 = circuit_add(g20, in12);
    let g22 = circuit_mul(g21, in0);
    let g23 = circuit_add(g22, in13);
    let g24 = circuit_mul(g23, in0);
    let g25 = circuit_add(g24, in14);
    let g26 = circuit_mul(g25, in0);
    let g27 = circuit_add(g26, in15);
    let g28 = circuit_mul(g27, in0);
    let g29 = circuit_add(g28, in16);
    let g30 = circuit_mul(g29, in0);
    let g31 = circuit_add(g30, in17);
    let g32 = circuit_mul(g31, in0);
    let g33 = circuit_add(g32, in18);
    let g34 = circuit_mul(g33, in0);
    let g35 = circuit_add(g34, in19);
    let g36 = circuit_mul(g35, in0);
    let g37 = circuit_add(g36, in20);
    let g38 = circuit_mul(g37, in0);
    let g39 = circuit_add(g38, in21);
    let g40 = circuit_mul(g39, in0);
    let g41 = circuit_add(g40, in22);
    let g42 = circuit_mul(g41, in0);
    let g43 = circuit_add(g42, in23);
    let g44 = circuit_mul(g43, in0);
    let g45 = circuit_add(g44, in24);
    let g46 = circuit_mul(g45, in0);
    let g47 = circuit_add(g46, in25);
    let g48 = circuit_mul(g47, in0);
    let g49 = circuit_add(g48, in26);
    let outputs = (g19, g49)
        .new_inputs()
        .next(x)
        .next(u384 { limb0: 0x1, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .next(u384 { limb0: 0x4b7865002d6384d168ecdd0a, limb1: 0x76df533978f31c1593174e4b, limb2: 0xb3a56680f682b4ee96f7d037, limb3: 0x95fc13ab9e92ad4476d6e3e })
        .next(u384 { limb0: 0xabba43704776ec3a79a1d641, limb1: 0x74100da67f39883503826692, limb2: 0xafc7a3cce07f8d1d7161366b, limb3: 0xa10ecf6ada54f825e920b3d })
        .next(u384 { limb0: 0x9d11e2d311f7d99bbdcc5a5e, limb1: 0x1996e1cdf9822c580fa5b948, limb2: 0x74cf01996e7f63c21bca68a8, limb3: 0x14a7ac2a9d64a8b230b3f5b0 })
        .next(u384 { limb0: 0x8f0de06cec2574496ee84a3a, limb1: 0x4e2e073062aede9cea73b353, limb2: 0xe0596721570f5799af53a189, limb3: 0x772caacf16936190f3e0c63 })
        .next(u384 { limb0: 0xc4228f11c02df9a29f6304a5, limb1: 0xa43bcef24b8982f7400d24b, limb2: 0x506c6e9395735e9ce9cad4d, limb3: 0xe7355f8e4e667b955390f7f })
        .next(u384 { limb0: 0x1f35781d539d395b3532a21e, limb1: 0x8d6b44e833b306da9bd29ba8, limb2: 0x43e7a07dffdfc759a12062bb, limb3: 0x13a8e162022914a80a6f1d5f })
        .next(u384 { limb0: 0x3eecf5c4130de8938dc62cd8, limb1: 0x54cca8abc28d6fd04976d524, limb2: 0x7c40eb545b08243f16b16551, limb3: 0x3425581a58ae2fec83aafef })
        .next(u384 { limb0: 0x7c94fedcfcc239ba5cb83e19, limb1: 0xfca64e00b11aceacd6a3d096, limb2: 0xbff2991f6f89416f5a718cd1, limb3: 0xb2962fe57a3225e8137e629 })
        .next(u384 { limb0: 0x6cb026e9e5c8276ec82b3bff, limb1: 0x126c2588c48bf5713daa884, limb2: 0x98e536367041e8ca0cf0800c, limb3: 0x12561a5deb559c4348b47112 })
        .next(u384 { limb0: 0xbe343df8993cf9fa40d21b1c, limb1: 0x9c9588617fc8ac62b558d681, limb2: 0x4bd3fa6f01d5ef4ba35b48ba, limb3: 0x8ca8d548cff19ae18b2e62f })
        .next(u384 { limb0: 0xf13497804415473a1d634b8f, limb1: 0x324efcd6356caa205ca2f570, limb2: 0xd7819c171c40f65e273b853, limb3: 0xe0fa1d816ddc03e6b24255e })
        .next(u384 { limb0: 0x8714cc80d1fadc1326ed06f7, limb1: 0xcb748df27942480e420517bd, limb2: 0x53cd76f2bf565b94e72927c1, limb3: 0x2660400eb2e4f3b628bdd0d })
        .next(u384 { limb0: 0xe3b90ac11e99b138573345cc, limb1: 0x7d5ceef9a00d9b8693000763, limb2: 0xb45f1496543346d98adf0226, limb3: 0xad6b9514c767fe3c3613144 })
        .next(u384 { limb0: 0x6f7ebbea9684b529e2561092, limb1: 0x8c0f9a88cea7913516f96898, limb2: 0x48c50c477f94ff8aefce42d2, limb3: 0xaccbb67481d033ff5852c1e })
        .next(u384 { limb0: 0x4f83060400f8b49cba8f6aa8, limb1: 0xe591b36e636a5c871a5c29f, limb2: 0x1ad2911d9c6dd039bb61a629, limb3: 0x4d2f259eea405bd48f010a0 })
        .next(u384 { limb0: 0xd529b35e346ef48bb8913f55, limb1: 0x5308592e7ea7d4fbc7385ea3, limb2: 0xd94a84903216f763e13d87bb, limb3: 0x167a55cda70a6e1cea820597 })
        .next(u384 { limb0: 0xbb9248836b233d9d55535d4a, limb1: 0xabc5750c4bf39b4852cfe2f7, limb2: 0xd1d74cc4f9fb0ce4c6af5920, limb3: 0x1866c8ed336c61231a1be54f })
        .next(u384 { limb0: 0x801dee460ee415a15812ed9, limb1: 0xfeb34fd206357132b920f5b0, limb2: 0xbba6ff6ee5a4375efa1f4fd7, limb3: 0x16a3ef08be3ea7ea03bcddfa })
        .next(u384 { limb0: 0xa58b1fb93d1a1399126a775c, limb1: 0x5dd365bc400a0051d5fa9c01, limb2: 0xace9824b5eecfdfa8d0cf8ef, limb3: 0x166007c08a99db2fc3ba8734 })
        .next(u384 { limb0: 0xdfa9cce202c6477faaf9b7ac, limb1: 0xc5ecd87b6f0f5a6449f38db9, limb2: 0xac783182b70152c65550d881, limb3: 0x8d9e5297186db2d9fb266ea })
        .next(u384 { limb0: 0xfd2ededda39142311a5001d, limb1: 0x542eda0fc9dec916a20b15dc, limb2: 0xf8228ddcc6d19c9f0f69bbb0, limb3: 0xbe0e079545f43e4b00cc912 })
        .next(u384 { limb0: 0xc28297ada8d26d98445f5416, limb1: 0x123da489e726af41727364f2, limb2: 0x89edb4d1d115c5dbddbcd30e, limb3: 0x16b7d288798e5395f20d23bf })
        .next(u384 { limb0: 0x36f96f891e2538b53dbf67f2, limb1: 0xc35a5dd279cd2eca6757cd6, limb2: 0x6e8eb15778c4855551ae7f31, limb3: 0x58df3306640da276faaae7d })
        .next(u384 { limb0: 0x63529e3532f6102c2e49a03d, limb1: 0xa4a10356f453e01f78a42607, limb2: 0x43c348b885c84ff731c4d59c, limb3: 0x1962d75c2381201e1a0cbd6c })
        .next(u384 { limb0: 0xf60c206d01479253b03663c1, limb1: 0xeec3232b5be72e7a07f3688e, limb2: 0xfad0eae9601a6de578980be6, limb3: 0x16112c4c3a9c98b252181140 })
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g19);
    let o1 = outputs.get_output(g49);
    (o0, o1)
}
#[inline(never)]
fn iso1(p: G1) -> G1 {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let in4 = CircuitElement::<CircuitInput<4>> {};
    let in5 = CircuitElement::<CircuitInput<5>> {};
    let in6 = CircuitElement::<CircuitInput<6>> {};
    let in7 = CircuitElement::<CircuitInput<7>> {};
    let in8 = CircuitElement::<CircuitInput<8>> {};
    let in9 = CircuitElement::<CircuitInput<9>> {};
    let in10 = CircuitElement::<CircuitInput<10>> {};
    let in11 = CircuitElement::<CircuitInput<11>> {};
    let in12 = CircuitElement::<CircuitInput<12>> {};
    let in13 = CircuitElement::<CircuitInput<13>> {};
    let in14 = CircuitElement::<CircuitInput<14>> {};
    let in15 = CircuitElement::<CircuitInput<15>> {};
    let in16 = CircuitElement::<CircuitInput<16>> {};
    let in17 = CircuitElement::<CircuitInput<17>> {};
    let in18 = CircuitElement::<CircuitInput<18>> {};
    let in19 = CircuitElement::<CircuitInput<19>> {};
    let in20 = CircuitElement::<CircuitInput<20>> {};
    let in21 = CircuitElement::<CircuitInput<21>> {};
    let in22 = CircuitElement::<CircuitInput<22>> {};
    let in23 = CircuitElement::<CircuitInput<23>> {};
    let in24 = CircuitElement::<CircuitInput<24>> {};
    let in25 = CircuitElement::<CircuitInput<25>> {};
    let in26 = CircuitElement::<CircuitInput<26>> {};
    let in27 = CircuitElement::<CircuitInput<27>> {};
    let in28 = CircuitElement::<CircuitInput<28>> {};
    let in29 = CircuitElement::<CircuitInput<29>> {};
    let in30 = CircuitElement::<CircuitInput<30>> {};
    let in31 = CircuitElement::<CircuitInput<31>> {};
    let in32 = CircuitElement::<CircuitInput<32>> {};
    let in33 = CircuitElement::<CircuitInput<33>> {};
    let in34 = CircuitElement::<CircuitInput<34>> {};
    let in35 = CircuitElement::<CircuitInput<35>> {};
    let in36 = CircuitElement::<CircuitInput<36>> {};
    let in37 = CircuitElement::<CircuitInput<37>> {};
    let in38 = CircuitElement::<CircuitInput<38>> {};
    let in39 = CircuitElement::<CircuitInput<39>> {};
    let in40 = CircuitElement::<CircuitInput<40>> {};
    let in41 = CircuitElement::<CircuitInput<41>> {};
    let in42 = CircuitElement::<CircuitInput<42>> {};
    let in43 = CircuitElement::<CircuitInput<43>> {};
    let in44 = CircuitElement::<CircuitInput<44>> {};
    let in45 = CircuitElement::<CircuitInput<45>> {};
    let in46 = CircuitElement::<CircuitInput<46>> {};
    let in47 = CircuitElement::<CircuitInput<47>> {};
    let in48 = CircuitElement::<CircuitInput<48>> {};
    let in49 = CircuitElement::<CircuitInput<49>> {};
    let in50 = CircuitElement::<CircuitInput<50>> {};
    let in51 = CircuitElement::<CircuitInput<51>> {};
    let in52 = CircuitElement::<CircuitInput<52>> {};
    let in53 = CircuitElement::<CircuitInput<53>> {};
    let in54 = CircuitElement::<CircuitInput<54>> {};
    let in55 = CircuitElement::<CircuitInput<55>> {};
    let g0 = circuit_mul(in2, in0);
    let g1 = circuit_add(g0, in3);
    let g2 = circuit_mul(g1, in0);
    let g3 = circuit_add(g2, in4);
    let g4 = circuit_mul(g3, in0);
    let g5 = circuit_add(g4, in5);
    let g6 = circuit_mul(g5, in0);
    let g7 = circuit_add(g6, in6);
    let g8 = circuit_mul(g7, in0);
    let g9 = circuit_add(g8, in7);
    let g10 = circuit_mul(g9, in0);
    let g11 = circuit_add(g10, in8);
    let g12 = circuit_mul(g11, in0);
    let g13 = circuit_add(g12, in9);
    let g14 = circuit_mul(g13, in0);
    let g15 = circuit_add(g14, in10);
    let g16 = circuit_mul(g15, in0);
    let g17 = circuit_add(g16, in11);
    let g18 = circuit_mul(g17, in0);
    let g19 = circuit_add(g18, in12);
    let g20 = circuit_mul(g19, in0);
    let g21 = circuit_add(g20, in13);
    let g22 = circuit_mul(in14, in0);
    let g23 = circuit_add(g22, in15);
    let g24 = circuit_mul(g23, in0);
    let g25 = circuit_add(g24, in16);
    let g26 = circuit_mul(g25, in0);
    let g27 = circuit_add(g26, in17);
    let g28 = circuit_mul(g27, in0);
    let g29 = circuit_add(g28, in18);
    let g30 = circuit_mul(g29, in0);
    let g31 = circuit_add(g30, in19);
    let g32 = circuit_mul(g31, in0);
    let g33 = circuit_add(g32, in20);
    let g34 = circuit_mul(g33, in0);
    let g35 = circuit_add(g34, in21);
    let g36 = circuit_mul(g35, in0);
    let g37 = circuit_add(g36, in22);
    let g38 = circuit_mul(g37, in0);
    let g39 = circuit_add(g38, in23);
    let g40 = circuit_mul(g39, in0);
    let g41 = circuit_add(g40, in24);
    let g42 = circuit_mul(in25, in0);
    let g43 = circuit_add(g42, in26);
    let g44 = circuit_mul(g43, in0);
    let g45 = circuit_add(g44, in27);
    let g46 = circuit_mul(g45, in0);
    let g47 = circuit_add(g46, in28);
    let g48 = circuit_mul(g47, in0);
    let g49 = circuit_add(g48, in29);
    let g50 = circuit_mul(g49, in0);
    let g51 = circuit_add(g50, in30);
    let g52 = circuit_mul(g51, in0);
    let g53 = circuit_add(g52, in31);
    let g54 = circuit_mul(g53, in0);
    let g55 = circuit_add(g54, in32);
    let g56 = circuit_mul(g55, in0);
    let g57 = circuit_add(g56, in33);
    let g58 = circuit_mul(g57, in0);
    let g59 = circuit_add(g58, in34);
    let g60 = circuit_mul(g59, in0);
    let g61 = circuit_add(g60, in35);
    let g62 = circuit_mul(g61, in0);
    let g63 = circuit_add(g62, in36);
    let g64 = circuit_mul(g63, in0);
    let g65 = circuit_add(g64, in37);
    let g66 = circuit_mul(g65, in0);
    let g67 = circuit_add(g66, in38);
    let g68 = circuit_mul(g67, in0);
    let g69 = circuit_add(g68, in39);
    let g70 = circuit_mul(g69, in0);
    let g71 = circuit_add(g70, in40);
    let g72 = circuit_mul(in14, in0);
    let g73 = circuit_add(g72, in41);
    let g74 = circuit_mul(g73, in0);
    let g75 = circuit_add(g74, in42);
    let g76 = circuit_mul(g75, in0);
    let g77 = circuit_add(g76, in43);
    let g78 = circuit_mul(g77, in0);
    let g79 = circuit_add(g78, in44);
    let g80 = circuit_mul(g79, in0);
    let g81 = circuit_add(g80, in45);
    let g82 = circuit_mul(g81, in0);
    let g83 = circuit_add(g82, in46);
    let g84 = circuit_mul(g83, in0);
    let g85 = circuit_add(g84, in47);
    let g86 = circuit_mul(g85, in0);
    let g87 = circuit_add(g86, in48);
    let g88 = circuit_mul(g87, in0);
    let g89 = circuit_add(g88, in49);
    let g90 = circuit_mul(g89, in0);
    let g91 = circuit_add(g90, in50);
    let g92 = circuit_mul(g91, in0);
    let g93 = circuit_add(g92, in51);
    let g94 = circuit_mul(g93, in0);
    let g95 = circuit_add(g94, in52);
    let g96 = circuit_mul(g95, in0);
    let g97 = circuit_add(g96, in53);
    let g98 = circuit_mul(g97, in0);
    let g99 = circuit_add(g98, in54);
    let g100 = circuit_mul(g99, in0);
    let g101 = circuit_add(g100, in55);
    let g102 = circuit_inverse(g41);
    let g103 = circuit_mul(g21, g102);
    let g104 = circuit_inverse(g101);
    let g105 = circuit_mul(g71, g104);
    let g106 = circuit_mul(in1, g105);
    let outputs = (g103, g106)
        .new_inputs()
        .next(p.x)
        .next(p.y)
        .next(u384 { limb0: 0xb64d391fa9c8ba2e8ba2d229, limb1: 0x23c0bf1bc24c6b68c24b1b80, limb2: 0x81edee3d31d79d7e22c837bc, limb3: 0x6e08c248e260e70bd1e9623 })
        .next(u384 { limb0: 0x8c285decca67df3f1605fb7b, limb1: 0xd50af36003b14866f69b771f, limb2: 0xd2565b0dfa7dccdde6787f96, limb3: 0x10321da079ce07e272d8ec09 })
        .next(u384 { limb0: 0xdc0327797f241067be390c9e, limb1: 0x676314baf4bb1b7fa3190b2e, limb2: 0x5d138f22dd2ecb803a0c5c99, limb3: 0x169b1f8e1bcfa7c42e0c3751 })
        .next(u384 { limb0: 0x96b74e956d71986a8497e317, limb1: 0xa2c596c928c5d1de4fa295f2, limb2: 0x63be990dc43b756ce79f5574, limb3: 0x80d3cf1f9a78fc47b90b335 })
        .next(u384 { limb0: 0xc8f475af9ccb5618e3f0c88e, limb1: 0xa682c62ef0f2753339b7c8f8, limb2: 0xd1117e53356de5ab275b4db1, limb3: 0x17b81e7701abdbe2e8743884 })
        .next(u384 { limb0: 0xc1052ecaddd7f225a139ed84, limb1: 0x9008e218f9c86b2a8da25128, limb2: 0x8ae652bfb11586264f0f8ce1, limb3: 0xd6ed6553fe44d296a3726c3 })
        .next(u384 { limb0: 0xcae73d19cd13c1c66f652983, limb1: 0x9ed3ab9097e68f90a0870d2d, limb2: 0xf7a74ab5db3cb17dd952799b, limb3: 0x1630c3250d7313ff01d1201b })
        .next(u384 { limb0: 0x301e77c451154ce9ac8895d9, limb1: 0x86eeb65982fac18985a286f, limb2: 0xe4118e5499db995a1257fb3f, limb3: 0xe99726a3199f4436642b4b3 })
        .next(u384 { limb0: 0xe3107193c5b388641d9b6861, limb1: 0xf1b33289f1b330835336e25c, limb2: 0x7e55412d7f5e4656a8dbf25, limb3: 0x1778e7166fcc6db74e0609d3 })
        .next(u384 { limb0: 0x2a09729fe0179f9dac9edcb0, limb1: 0x6878e501ec68e25c958c3e3d, limb2: 0xd10a9a1bce032473295983e5, limb3: 0xd54005db97678ec1d1048c5 })
        .next(u384 { limb0: 0xf318c356e834eef1b3cb83bb, limb1: 0xf565e33c70d1e86b4838f2a6, limb2: 0x2147a81c7c17e75b2f6a8417, limb3: 0x17294ed3e943ab2f0588bab2 })
        .next(u384 { limb0: 0xf2e62d6eaeac1662734649b7, limb1: 0xf2627b56cdb4e2c85610c2d5, limb2: 0xd99815856b303e88a2d7005f, limb3: 0x11a05f2b1e833340b809101d })
        .next(u384 { limb0: 0x1, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .next(u384 { limb0: 0x4b7865002d6384d168ecdd0a, limb1: 0x76df533978f31c1593174e4b, limb2: 0xb3a56680f682b4ee96f7d037, limb3: 0x95fc13ab9e92ad4476d6e3e })
        .next(u384 { limb0: 0xabba43704776ec3a79a1d641, limb1: 0x74100da67f39883503826692, limb2: 0xafc7a3cce07f8d1d7161366b, limb3: 0xa10ecf6ada54f825e920b3d })
        .next(u384 { limb0: 0x9d11e2d311f7d99bbdcc5a5e, limb1: 0x1996e1cdf9822c580fa5b948, limb2: 0x74cf01996e7f63c21bca68a8, limb3: 0x14a7ac2a9d64a8b230b3f5b0 })
        .next(u384 { limb0: 0x8f0de06cec2574496ee84a3a, limb1: 0x4e2e073062aede9cea73b353, limb2: 0xe0596721570f5799af53a189, limb3: 0x772caacf16936190f3e0c63 })
        .next(u384 { limb0: 0xc4228f11c02df9a29f6304a5, limb1: 0xa43bcef24b8982f7400d24b, limb2: 0x506c6e9395735e9ce9cad4d, limb3: 0xe7355f8e4e667b955390f7f })
        .next(u384 { limb0: 0x1f35781d539d395b3532a21e, limb1: 0x8d6b44e833b306da9bd29ba8, limb2: 0x43e7a07dffdfc759a12062bb, limb3: 0x13a8e162022914a80a6f1d5f })
        .next(u384 { limb0: 0x3eecf5c4130de8938dc62cd8, limb1: 0x54cca8abc28d6fd04976d524, limb2: 0x7c40eb545b08243f16b16551, limb3: 0x3425581a58ae2fec83aafef })
        .next(u384 { limb0: 0x7c94fedcfcc239ba5cb83e19, limb1: 0xfca64e00b11aceacd6a3d096, limb2: 0xbff2991f6f89416f5a718cd1, limb3: 0xb2962fe57a3225e8137e629 })
        .next(u384 { limb0: 0x6cb026e9e5c8276ec82b3bff, limb1: 0x126c2588c48bf5713daa884, limb2: 0x98e536367041e8ca0cf0800c, limb3: 0x12561a5deb559c4348b47112 })
        .next(u384 { limb0: 0xbe343df8993cf9fa40d21b1c, limb1: 0x9c9588617fc8ac62b558d681, limb2: 0x4bd3fa6f01d5ef4ba35b48ba, limb3: 0x8ca8d548cff19ae18b2e62f })
        .next(u384 { limb0: 0xfec01c7704b456be69c8b604, limb1: 0x57add4fa95af01b2b665027e, limb2: 0x42df2eb5cb181d8f84965a39, limb3: 0x15e6be4e990f03ce4ea50b3b })
        .next(u384 { limb0: 0x6579afb7866b1e715475224b, limb1: 0xd9ab0f5d396a7ce46ba1049b, limb2: 0x48c4a3fc5e673d81d7e86568, limb3: 0x5c129645e44cf1102a159f7 })
        .next(u384 { limb0: 0x1c232a6442d9d3f5db980133, limb1: 0x13e6632d3c40659cc6cf90ad, limb2: 0x7be315dc757b3b080d4c1580, limb3: 0x245a394ad1eca9b72fc00ae })
        .next(u384 { limb0: 0x919211f20d4c04f00b971ef8, limb1: 0xc02710e807b4633f06c851c1, limb2: 0x4f53f447aa7b12a3426b08e, limb3: 0xb182cac101b9399d1550960 })
        .next(u384 { limb0: 0x1b44d606ce07c8a4d0074d8e, limb1: 0x2e6bfe7f911f643249d9cdf4, limb2: 0xfed2edcc523559b8aaf0c246, limb3: 0x18b46a908f36f6deb918c143 })
        .next(u384 { limb0: 0xce3fbafce813711ad011c132, limb1: 0xd1183e416389e61031bf3a5c, limb2: 0x1d43fb93cd2fcbcb6caf493f, limb3: 0x19713e47937cd1be0dfd0b8f })
        .next(u384 { limb0: 0xdd4eba6f2bafaaebca731c30, limb1: 0x6985e7ed1e4d43b9b3f7055, limb2: 0xada14a23c42a0ca7915af6fe, limb3: 0xe1bba7a1186bdb5223abde7 })
        .next(u384 { limb0: 0xc78607a360370e577bdba587, limb1: 0x1e8b6e6a1f20cabe69d65201, limb2: 0x1e4da1bb8f3abd16679dc26c, limb3: 0x9fc4018bd96684be88c9e22 })
        .next(u384 { limb0: 0xfedfe935a15e4ca31870fb29, limb1: 0xfd038da6c26c842642f64550, limb2: 0x2ca6c674170a05bfe3bdd81f, limb3: 0x987c8d5333ab86fde9926bd })
        .next(u384 { limb0: 0x460f415ec961f8855fe9d6f2, limb1: 0x5231413c4d634f3747a87ac2, limb2: 0x27796b3ce75bb8ca2be184cb, limb3: 0x4ab0b9bcfac1bbcb2c977d0 })
        .next(u384 { limb0: 0xc95a807299b23ab13633a5f0, limb1: 0x76505c3d3ad5544e203f6326, limb2: 0xb8f0a6a074a7d0d4afadb7bd, limb3: 0x16603fca40634b6a2211e11d })
        .next(u384 { limb0: 0x99040a841b6daecf2e8fedb, limb1: 0x79833fd221351adc2ee7f8dc, limb2: 0xa21529c4195536fbe3ce50b8, limb3: 0x8cc03fdefe0ff135caf4fe2 })
        .next(u384 { limb0: 0x9ec61deca6355c77b0e5f4cb, limb1: 0x9e4a3ec03251cf9de405aba, limb2: 0xd8746757d42aa7b90eeb791c, limb3: 0x1f86376e8981c217898751a })
        .next(u384 { limb0: 0x28b00523b8dfe240c72de1f6, limb1: 0xc344be4b91400da7d26d5216, limb2: 0x6a3b49942552e2d658a31ce2, limb3: 0xcc786baa966e66f4a384c8 })
        .next(u384 { limb0: 0x962fa8bfe097e75a2e41c696, limb1: 0xf906343eb67ad34d6c56711, limb2: 0x76fb46831223e96c254f383d, limb3: 0x134996a104ee5811d51036d7 })
        .next(u384 { limb0: 0x9b3ba3c2be9845719707bb33, limb1: 0x2b52af6c956543d3cd0c7aee, limb2: 0x4980dcfa11ad138e48a86952, limb3: 0x90d97c81ba24ee0259d1f09 })
        .next(u384 { limb0: 0xf13497804415473a1d634b8f, limb1: 0x324efcd6356caa205ca2f570, limb2: 0xd7819c171c40f65e273b853, limb3: 0xe0fa1d816ddc03e6b24255e })
        .next(u384 { limb0: 0x8714cc80d1fadc1326ed06f7, limb1: 0xcb748df27942480e420517bd, limb2: 0x53cd76f2bf565b94e72927c1, limb3: 0x2660400eb2e4f3b628bdd0d })
        .next(u384 { limb0: 0xe3b90ac11e99b138573345cc, limb1: 0x7d5ceef9a00d9b8693000763, limb2: 0xb45f1496543346d98adf0226, limb3: 0xad6b9514c767fe3c3613144 })
        .next(u384 { limb0: 0x6f7ebbea9684b529e2561092, limb1: 0x8c0f9a88cea7913516f96898, limb2: 0x48c50c477f94ff8aefce42d2, limb3: 0xaccbb67481d033ff5852c1e })
        .next(u384 { limb0: 0x4f83060400f8b49cba8f6aa8, limb1: 0xe591b36e636a5c871a5c29f, limb2: 0x1ad2911d9c6dd039bb61a629, limb3: 0x4d2f259eea405bd48f010a0 })
        .next(u384 { limb0: 0xd529b35e346ef48bb8913f55, limb1: 0x5308592e7ea7d4fbc7385ea3, limb2: 0xd94a84903216f763e13d87bb, limb3: 0x167a55cda70a6e1cea820597 })
        .next(u384 { limb0: 0xbb9248836b233d9d55535d4a, limb1: 0xabc5750c4bf39b4852cfe2f7, limb2: 0xd1d74cc4f9fb0ce4c6af5920, limb3: 0x1866c8ed336c61231a1be54f })
        .next(u384 { limb0: 0x801dee460ee415a15812ed9, limb1: 0xfeb34fd206357132b920f5b0, limb2: 0xbba6ff6ee5a4375efa1f4fd7, limb3: 0x16a3ef08be3ea7ea03bcddfa })
        .next(u384 { limb0: 0xa58b1fb93d1a1399126a775c, limb1: 0x5dd365bc400a0051d5fa9c01, limb2: 0xace9824b5eecfdfa8d0cf8ef, limb3: 0x166007c08a99db2fc3ba8734 })
        .next(u384 { limb0: 0xdfa9cce202c6477faaf9b7ac, limb1: 0xc5ecd87b6f0f5a6449f38db9, limb2: 0xac783182b70152c65550d881, limb3: 0x8d9e5297186db2d9fb266ea })
        .next(u384 { limb0: 0xfd2ededda39142311a5001d, limb1: 0x542eda0fc9dec916a20b15dc, limb2: 0xf8228ddcc6d19c9f0f69bbb0, limb3: 0xbe0e079545f43e4b00cc912 })
        .next(u384 { limb0: 0xc28297ada8d26d98445f5416, limb1: 0x123da489e726af41727364f2, limb2: 0x89edb4d1d115c5dbddbcd30e, limb3: 0x16b7d288798e5395f20d23bf })
        .next(u384 { limb0: 0x36f96f891e2538b53dbf67f2, limb1: 0xc35a5dd279cd2eca6757cd6, limb2: 0x6e8eb15778c4855551ae7f31, limb3: 0x58df3306640da276faaae7d })
        .next(u384 { limb0: 0x63529e3532f6102c2e49a03d, limb1: 0xa4a10356f453e01f78a42607, limb2: 0x43c348b885c84ff731c4d59c, limb3: 0x1962d75c2381201e1a0cbd6c })
        .next(u384 { limb0: 0xf60c206d01479253b03663c1, limb1: 0xeec3232b5be72e7a07f3688e, limb2: 0xfad0eae9601a6de578980be6, limb3: 0x16112c4c3a9c98b252181140 })
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g103);
    let o1 = outputs.get_output(g106);
    G1 { x: o0, y: o1 }
}
#[inline(never)]
fn swu2_den(u: F2) -> F2 {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let g0 = circuit_mul(in0, in0);
    let g1 = circuit_mul(in1, in1);
    let g2 = circuit_sub(g0, g1);
    let g3 = circuit_mul(in0, in1);
    let g4 = circuit_mul(in1, in0);
    let g5 = circuit_add(g3, g4);
    let g6 = circuit_mul(in2, g2);
    let g7 = circuit_mul(in3, g5);
    let g8 = circuit_sub(g6, g7);
    let g9 = circuit_mul(in2, g5);
    let g10 = circuit_mul(in3, g2);
    let g11 = circuit_add(g9, g10);
    let g12 = circuit_mul(g8, g8);
    let g13 = circuit_mul(g11, g11);
    let g14 = circuit_sub(g12, g13);
    let g15 = circuit_mul(g8, g11);
    let g16 = circuit_mul(g11, g8);
    let g17 = circuit_add(g15, g16);
    let g18 = circuit_add(g14, g8);
    let g19 = circuit_add(g17, g11);
    let outputs = (g18, g19)
        .new_inputs()
        .next(u.a)
        .next(u.b)
        .next(u384 { limb0: 0xb153ffffb9feffffffffaaa9, limb1: 0x6730d2a0f6b0f6241eabfffe, limb2: 0x434bacd764774b84f38512bf, limb3: 0x1a0111ea397fe69a4b1ba7b6 })
        .next(u384 { limb0: 0xb153ffffb9feffffffffaaaa, limb1: 0x6730d2a0f6b0f6241eabfffe, limb2: 0x434bacd764774b84f38512bf, limb3: 0x1a0111ea397fe69a4b1ba7b6 })
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g18);
    let o1 = outputs.get_output(g19);
    F2 { a: o0, b: o1 }
}
#[inline(never)]
fn swu2_x1(d: F2) -> F2 {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let in4 = CircuitElement::<CircuitInput<4>> {};
    let in5 = CircuitElement::<CircuitInput<5>> {};
    let g0 = circuit_mul(in3, in3);
    let g1 = circuit_mul(in4, in4);
    let g2 = circuit_add(g0, g1);
    let g3 = circuit_inverse(g2);
    let g4 = circuit_mul(in3, g3);
    let g5 = circuit_mul(in4, g3);
    let g6 = circuit_sub(in3, g5);
    let g7 = circuit_mul(in2, g4);
    let g8 = circuit_mul(in2, g6);
    let g9 = circuit_sub(g7, g8);
    let g10 = circuit_mul(in2, g6);
    let g11 = circuit_mul(in2, g4);
    let g12 = circuit_add(g10, g11);
    let g13 = circuit_sub(in3, g9);
    let g14 = circuit_sub(in3, g12);
    let g15 = circuit_mul(in0, in0);
    let g16 = circuit_mul(in1, in1);
    let g17 = circuit_add(g15, g16);
    let g18 = circuit_inverse(g17);
    let g19 = circuit_mul(in0, g18);
    let g20 = circuit_mul(in1, g18);
    let g21 = circuit_sub(in3, g20);
    let g22 = circuit_add(in5, g19);
    let g23 = circuit_add(in3, g21);
    let g24 = circuit_mul(g13, g22);
    let g25 = circuit_mul(g14, g23);
    let g26 = circuit_sub(g24, g25);
    let g27 = circuit_mul(g13, g23);
    let g28 = circuit_mul(g14, g22);
    let g29 = circuit_add(g27, g28);
    let outputs = (g26, g29)
        .new_inputs()
        .next(d.a)
        .next(d.b)
        .next(u384 { limb0: 0x3f4, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .next(u384 { limb0: 0x0, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .next(u384 { limb0: 0xf0, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .next(u384 { limb0: 0x1, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g26);
    let o1 = outputs.get_output(g29);
    F2 { a: o0, b: o1 }
}
#[inline(never)]
fn swu2_g(x1: F2, u: F2) -> (F2, F2, F2) {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let in4 = CircuitElement::<CircuitInput<4>> {};
    let in5 = CircuitElement::<CircuitInput<5>> {};
    let in6 = CircuitElement::<CircuitInput<6>> {};
    let in7 = CircuitElement::<CircuitInput<7>> {};
    let in8 = CircuitElement::<CircuitInput<8>> {};
    let g0 = circuit_mul(in2, in2);
    let g1 = circuit_mul(in3, in3);
    let g2 = circuit_sub(g0, g1);
    let g3 = circuit_mul(in2, in3);
    let g4 = circuit_mul(in3, in2);
    let g5 = circuit_add(g3, g4);
    let g6 = circuit_mul(in4, g2);
    let g7 = circuit_mul(in5, g5);
    let g8 = circuit_sub(g6, g7);
    let g9 = circuit_mul(in4, g5);
    let g10 = circuit_mul(in5, g2);
    let g11 = circuit_add(g9, g10);
    let g12 = circuit_mul(g8, in0);
    let g13 = circuit_mul(g11, in1);
    let g14 = circuit_sub(g12, g13);
    let g15 = circuit_mul(g8, in1);
    let g16 = circuit_mul(g11, in0);
    let g17 = circuit_add(g15, g16);
    let g18 = circuit_mul(in0, in0);
    let g19 = circuit_mul(in1, in1);
    let g20 = circuit_sub(g18, g19);
    let g21 = circuit_mul(in0, in1);
    let g22 = circuit_mul(in1, in0);
    let g23 = circuit_add(g21, g22);
    let g24 = circuit_add(g20, in6);
    let g25 = circuit_add(g23, in7);
    let g26 = circuit_mul(g24, in0);
    let g27 = circuit_mul(g25, in1);
    let g28 = circuit_sub(g26, g27);
    let g29 = circuit_mul(g24, in1);
    let g30 = circuit_mul(g25, in0);
    let g31 = circuit_add(g29, g30);
    let g32 = circuit_add(g28, in8);
    let g33 = circuit_add(g31, in8);
    let g34 = circuit_mul(g14, g14);
    let g35 = circuit_mul(g17, g17);
    let g36 = circuit_sub(g34, g35);
    let g37 = circuit_mul(g14, g17);
    let g38 = circuit_mul(g17, g14);
    let g39 = circuit_add(g37, g38);
    let g40 = circuit_add(g36, in6);
    let g41 = circuit_add(g39, in7);
    let g42 = circuit_mul(g40, g14);
    let g43 = circuit_mul(g41, g17);
    let g44 = circuit_sub(g42, g43);
    let g45 = circuit_mul(g40, g17);
    let g46 = circuit_mul(g41, g14);
    let g47 = circuit_add(g45, g46);
    let g48 = circuit_add(g44, in8);
    let g49 = circuit_add(g47, in8);
    let outputs = (g32, g33, g14, g17, g48, g49)
        .new_inputs()
        .next(x1.a)
        .next(x1.b)
        .next(u.a)
        .next(u.b)
        .next(u384 { limb0: 0xb153ffffb9feffffffffaaa9, limb1: 0x6730d2a0f6b0f6241eabfffe, limb2: 0x434bacd764774b84f38512bf, limb3: 0x1a0111ea397fe69a4b1ba7b6 })
        .next(u384 { limb0: 0xb153ffffb9feffffffffaaaa, limb1: 0x6730d2a0f6b0f6241eabfffe, limb2: 0x434bacd764774b84f38512bf, limb3: 0x1a0111ea397fe69a4b1ba7b6 })
        .next(u384 { limb0: 0x0, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .next(u384 { limb0: 0xf0, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .next(u384 { limb0: 0x3f4, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g32);
    let o1 = outputs.get_output(g33);
    let o2 = outputs.get_output(g14);
    let o3 = outputs.get_output(g17);
    let o4 = outputs.get_output(g48);
    let o5 = outputs.get_output(g49);
    (F2 { a: o0, b: o1 }, F2 { a: o2, b: o3 }, F2 { a: o4, b: o5 })
}
#[inline(never)]
fn iso2_den(x: F2) -> (F2, F2) {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let in4 = CircuitElement::<CircuitInput<4>> {};
    let in5 = CircuitElement::<CircuitInput<5>> {};
    let in6 = CircuitElement::<CircuitInput<6>> {};
    let in7 = CircuitElement::<CircuitInput<7>> {};
    let in8 = CircuitElement::<CircuitInput<8>> {};
    let in9 = CircuitElement::<CircuitInput<9>> {};
    let in10 = CircuitElement::<CircuitInput<10>> {};
    let g0 = circuit_mul(in2, in0);
    let g1 = circuit_mul(in2, in1);
    let g2 = circuit_sub(g0, g1);
    let g3 = circuit_mul(in2, in1);
    let g4 = circuit_mul(in2, in0);
    let g5 = circuit_add(g3, g4);
    let g6 = circuit_add(g2, in3);
    let g7 = circuit_add(g5, in2);
    let g8 = circuit_mul(g6, in0);
    let g9 = circuit_mul(g7, in1);
    let g10 = circuit_sub(g8, g9);
    let g11 = circuit_mul(g6, in1);
    let g12 = circuit_mul(g7, in0);
    let g13 = circuit_add(g11, g12);
    let g14 = circuit_add(g10, in4);
    let g15 = circuit_add(g13, in5);
    let g16 = circuit_mul(g14, in0);
    let g17 = circuit_mul(g15, in1);
    let g18 = circuit_sub(g16, g17);
    let g19 = circuit_mul(g14, in1);
    let g20 = circuit_mul(g15, in0);
    let g21 = circuit_add(g19, g20);
    let g22 = circuit_add(g18, in2);
    let g23 = circuit_add(g21, in6);
    let g24 = circuit_mul(in3, in0);
    let g25 = circuit_mul(in2, in1);
    let g26 = circuit_sub(g24, g25);
    let g27 = circuit_mul(in3, in1);
    let g28 = circuit_mul(in2, in0);
    let g29 = circuit_add(g27, g28);
    let g30 = circuit_add(g26, in7);
    let g31 = circuit_add(g29, in8);
    let g32 = circuit_mul(g30, in0);
    let g33 = circuit_mul(g31, in1);
    let g34 = circuit_sub(g32, g33);
    let g35 = circuit_mul(g30, in1);
    let g36 = circuit_mul(g31, in0);
    let g37 = circuit_add(g35, g36);
    let g38 = circuit_add(g34, in2);
    let g39 = circuit_add(g37, in9);
    let g40 = circuit_mul(g38, in0);
    let g41 = circuit_mul(g39, in1);
    let g42 = circuit_sub(g40, g41);
    let g43 = circuit_mul(g38, in1);
    let g44 = circuit_mul(g39, in0);
    let g45 = circuit_add(g43, g44);
    let g46 = circuit_add(g42, in10);
    let g47 = circuit_add(g45, in10);
    let outputs = (g22, g23, g46, g47)
        .new_inputs()
        .next(x.a)
        .next(x.b)
        .next(u384 { limb0: 0x0, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .next(u384 { limb0: 0x1, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .next(u384 { limb0: 0xc, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .next(u384 { limb0: 0xb153ffffb9feffffffffaa9f, limb1: 0x6730d2a0f6b0f6241eabfffe, limb2: 0x434bacd764774b84f38512bf, limb3: 0x1a0111ea397fe69a4b1ba7b6 })
        .next(u384 { limb0: 0xb153ffffb9feffffffffaa63, limb1: 0x6730d2a0f6b0f6241eabfffe, limb2: 0x434bacd764774b84f38512bf, limb3: 0x1a0111ea397fe69a4b1ba7b6 })
        .next(u384 { limb0: 0x12, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .next(u384 { limb0: 0xb153ffffb9feffffffffaa99, limb1: 0x6730d2a0f6b0f6241eabfffe, limb2: 0x434bacd764774b84f38512bf, limb3: 0x1a0111ea397fe69a4b1ba7b6 })
        .next(u384 { limb0: 0xb153ffffb9feffffffffa9d3, limb1: 0x6730d2a0f6b0f6241eabfffe, limb2: 0x434bacd764774b84f38512bf, limb3: 0x1a0111ea397fe69a4b1ba7b6 })
        .next(u384 { limb0: 0xb153ffffb9feffffffffa8fb, limb1: 0x6730d2a0f6b0f6241eabfffe, limb2: 0x434bacd764774b84f38512bf, limb3: 0x1a0111ea397fe69a4b1ba7b6 })
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g22);
    let o1 = outputs.get_output(g23);
    let o2 = outputs.get_output(g46);
    let o3 = outputs.get_output(g47);
    (F2 { a: o0, b: o1 }, F2 { a: o2, b: o3 })
}
#[inline(never)]
fn iso2(p: G2) -> G2 {
    core::internal::revoke_ap_tracking();
    let p = p.unbox();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let in4 = CircuitElement::<CircuitInput<4>> {};
    let in5 = CircuitElement::<CircuitInput<5>> {};
    let in6 = CircuitElement::<CircuitInput<6>> {};
    let in7 = CircuitElement::<CircuitInput<7>> {};
    let in8 = CircuitElement::<CircuitInput<8>> {};
    let in9 = CircuitElement::<CircuitInput<9>> {};
    let in10 = CircuitElement::<CircuitInput<10>> {};
    let in11 = CircuitElement::<CircuitInput<11>> {};
    let in12 = CircuitElement::<CircuitInput<12>> {};
    let in13 = CircuitElement::<CircuitInput<13>> {};
    let in14 = CircuitElement::<CircuitInput<14>> {};
    let in15 = CircuitElement::<CircuitInput<15>> {};
    let in16 = CircuitElement::<CircuitInput<16>> {};
    let in17 = CircuitElement::<CircuitInput<17>> {};
    let in18 = CircuitElement::<CircuitInput<18>> {};
    let in19 = CircuitElement::<CircuitInput<19>> {};
    let in20 = CircuitElement::<CircuitInput<20>> {};
    let in21 = CircuitElement::<CircuitInput<21>> {};
    let in22 = CircuitElement::<CircuitInput<22>> {};
    let g0 = circuit_mul(in4, in0);
    let g1 = circuit_mul(in5, in1);
    let g2 = circuit_sub(g0, g1);
    let g3 = circuit_mul(in4, in1);
    let g4 = circuit_mul(in5, in0);
    let g5 = circuit_add(g3, g4);
    let g6 = circuit_add(g2, in6);
    let g7 = circuit_add(g5, in7);
    let g8 = circuit_mul(g6, in0);
    let g9 = circuit_mul(g7, in1);
    let g10 = circuit_sub(g8, g9);
    let g11 = circuit_mul(g6, in1);
    let g12 = circuit_mul(g7, in0);
    let g13 = circuit_add(g11, g12);
    let g14 = circuit_add(g10, in5);
    let g15 = circuit_add(g13, in8);
    let g16 = circuit_mul(g14, in0);
    let g17 = circuit_mul(g15, in1);
    let g18 = circuit_sub(g16, g17);
    let g19 = circuit_mul(g14, in1);
    let g20 = circuit_mul(g15, in0);
    let g21 = circuit_add(g19, g20);
    let g22 = circuit_add(g18, in9);
    let g23 = circuit_add(g21, in9);
    let g24 = circuit_mul(in5, in0);
    let g25 = circuit_mul(in5, in1);
    let g26 = circuit_sub(g24, g25);
    let g27 = circuit_mul(in5, in1);
    let g28 = circuit_mul(in5, in0);
    let g29 = circuit_add(g27, g28);
    let g30 = circuit_add(g26, in10);
    let g31 = circuit_add(g29, in5);
    let g32 = circuit_mul(g30, in0);
    let g33 = circuit_mul(g31, in1);
    let g34 = circuit_sub(g32, g33);
    let g35 = circuit_mul(g30, in1);
    let g36 = circuit_mul(g31, in0);
    let g37 = circuit_add(g35, g36);
    let g38 = circuit_add(g34, in11);
    let g39 = circuit_add(g37, in12);
    let g40 = circuit_mul(g38, in0);
    let g41 = circuit_mul(g39, in1);
    let g42 = circuit_sub(g40, g41);
    let g43 = circuit_mul(g38, in1);
    let g44 = circuit_mul(g39, in0);
    let g45 = circuit_add(g43, g44);
    let g46 = circuit_add(g42, in5);
    let g47 = circuit_add(g45, in13);
    let g48 = circuit_mul(in14, in0);
    let g49 = circuit_mul(in5, in1);
    let g50 = circuit_sub(g48, g49);
    let g51 = circuit_mul(in14, in1);
    let g52 = circuit_mul(in5, in0);
    let g53 = circuit_add(g51, g52);
    let g54 = circuit_add(g50, in15);
    let g55 = circuit_add(g53, in16);
    let g56 = circuit_mul(g54, in0);
    let g57 = circuit_mul(g55, in1);
    let g58 = circuit_sub(g56, g57);
    let g59 = circuit_mul(g54, in1);
    let g60 = circuit_mul(g55, in0);
    let g61 = circuit_add(g59, g60);
    let g62 = circuit_add(g58, in5);
    let g63 = circuit_add(g61, in17);
    let g64 = circuit_mul(g62, in0);
    let g65 = circuit_mul(g63, in1);
    let g66 = circuit_sub(g64, g65);
    let g67 = circuit_mul(g62, in1);
    let g68 = circuit_mul(g63, in0);
    let g69 = circuit_add(g67, g68);
    let g70 = circuit_add(g66, in18);
    let g71 = circuit_add(g69, in18);
    let g72 = circuit_mul(in10, in0);
    let g73 = circuit_mul(in5, in1);
    let g74 = circuit_sub(g72, g73);
    let g75 = circuit_mul(in10, in1);
    let g76 = circuit_mul(in5, in0);
    let g77 = circuit_add(g75, g76);
    let g78 = circuit_add(g74, in19);
    let g79 = circuit_add(g77, in20);
    let g80 = circuit_mul(g78, in0);
    let g81 = circuit_mul(g79, in1);
    let g82 = circuit_sub(g80, g81);
    let g83 = circuit_mul(g78, in1);
    let g84 = circuit_mul(g79, in0);
    let g85 = circuit_add(g83, g84);
    let g86 = circuit_add(g82, in5);
    let g87 = circuit_add(g85, in21);
    let g88 = circuit_mul(g86, in0);
    let g89 = circuit_mul(g87, in1);
    let g90 = circuit_sub(g88, g89);
    let g91 = circuit_mul(g86, in1);
    let g92 = circuit_mul(g87, in0);
    let g93 = circuit_add(g91, g92);
    let g94 = circuit_add(g90, in22);
    let g95 = circuit_add(g93, in22);
    let g96 = circuit_mul(g46, g46);
    let g97 = circuit_mul(g47, g47);
    let g98 = circuit_add(g96, g97);
    let g99 = circuit_inverse(g98);
    let g100 = circuit_mul(g46, g99);
    let g101 = circuit_mul(g47, g99);
    let g102 = circuit_sub(in5, g101);
    let g103 = circuit_mul(g22, g100);
    let g104 = circuit_mul(g23, g102);
    let g105 = circuit_sub(g103, g104);
    let g106 = circuit_mul(g22, g102);
    let g107 = circuit_mul(g23, g100);
    let g108 = circuit_add(g106, g107);
    let g109 = circuit_mul(g94, g94);
    let g110 = circuit_mul(g95, g95);
    let g111 = circuit_add(g109, g110);
    let g112 = circuit_inverse(g111);
    let g113 = circuit_mul(g94, g112);
    let g114 = circuit_mul(g95, g112);
    let g115 = circuit_sub(in5, g114);
    let g116 = circuit_mul(g70, g113);
    let g117 = circuit_mul(g71, g115);
    let g118 = circuit_sub(g116, g117);
    let g119 = circuit_mul(g70, g115);
    let g120 = circuit_mul(g71, g113);
    let g121 = circuit_add(g119, g120);
    let g122 = circuit_mul(in2, g118);
    let g123 = circuit_mul(in3, g121);
    let g124 = circuit_sub(g122, g123);
    let g125 = circuit_mul(in2, g121);
    let g126 = circuit_mul(in3, g118);
    let g127 = circuit_add(g125, g126);
    let outputs = (g105, g108, g124, g127)
        .new_inputs()
        .next(p.x.a)
        .next(p.x.b)
        .next(p.y.a)
        .next(p.y.b)
        .next(u384 { limb0: 0xf671c7188e2aaaaaaaa5ed1, limb1: 0x22d6108f142b85757098e38d, limb2: 0x1f5fb614cb14b4e7f4e810aa, limb3: 0x171d6541fa38ccfaed6dea69 })
        .next(u384 { limb0: 0x0, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .next(u384 { limb0: 0xcb8d555526a9ffffffffc71e, limb1: 0x9a208c6b4f20a4181472aaa9, limb2: 0xd787c88f984f87adf7ae0c7f, limb3: 0x11560bf17baa99bc32126fce })
        .next(u384 { limb0: 0xe5c6aaaa9354ffffffffe38d, limb1: 0xcd104635a790520c0a395554, limb2: 0x6bc3e447cc27c3d6fbd7063f, limb3: 0x8ab05f8bdd54cde190937e7 })
        .next(u384 { limb0: 0xcb8d555526a9ffffffffc71a, limb1: 0x9a208c6b4f20a4181472aaa9, limb2: 0xd787c88f984f87adf7ae0c7f, limb3: 0x11560bf17baa99bc32126fce })
        .next(u384 { limb0: 0x43d9c71c6238aaaaaaaa97d6, limb1: 0x88b58423c50ae15d5c2638e3, limb2: 0x47d7ed8532c52d39fd3a042a, limb3: 0x5c759507e8e333ebb5b7a9a })
        .next(u384 { limb0: 0x1, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .next(u384 { limb0: 0xc, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .next(u384 { limb0: 0xb153ffffb9feffffffffaa9f, limb1: 0x6730d2a0f6b0f6241eabfffe, limb2: 0x434bacd764774b84f38512bf, limb3: 0x1a0111ea397fe69a4b1ba7b6 })
        .next(u384 { limb0: 0xb153ffffb9feffffffffaa63, limb1: 0x6730d2a0f6b0f6241eabfffe, limb2: 0x434bacd764774b84f38512bf, limb3: 0x1a0111ea397fe69a4b1ba7b6 })
        .next(u384 { limb0: 0x56dc4bd9e1b371c71c718b10, limb1: 0xb0e977c69aa274524e79097a, limb2: 0xe3811ad0761b0f37a1e26286, limb3: 0x124c9ad43b6cf79bfbf7043d })
        .next(u384 { limb0: 0xcb8d555526a9ffffffffc71c, limb1: 0x9a208c6b4f20a4181472aaa9, limb2: 0xd787c88f984f87adf7ae0c7f, limb3: 0x11560bf17baa99bc32126fce })
        .next(u384 { limb0: 0xe5c6aaaa9354ffffffffe38f, limb1: 0xcd104635a790520c0a395554, limb2: 0x6bc3e447cc27c3d6fbd7063f, limb3: 0x8ab05f8bdd54cde190937e7 })
        .next(u384 { limb0: 0x43d9c71c6238aaaaaaaa97be, limb1: 0x88b58423c50ae15d5c2638e3, limb2: 0x47d7ed8532c52d39fd3a042a, limb3: 0x5c759507e8e333ebb5b7a9a })
        .next(u384 { limb0: 0xf8c92f6812cfc71c71c6d706, limb1: 0xf54439d87d27e500fc8c25eb, limb2: 0x76d11930f7da5d4a07f649b, limb3: 0x1530477c7ab4113b59a4c18b })
        .next(u384 { limb0: 0x12, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .next(u384 { limb0: 0xb153ffffb9feffffffffaa99, limb1: 0x6730d2a0f6b0f6241eabfffe, limb2: 0x434bacd764774b84f38512bf, limb3: 0x1a0111ea397fe69a4b1ba7b6 })
        .next(u384 { limb0: 0xb153ffffb9feffffffffa9d3, limb1: 0x6730d2a0f6b0f6241eabfffe, limb2: 0x434bacd764774b84f38512bf, limb3: 0x1a0111ea397fe69a4b1ba7b6 })
        .next(u384 { limb0: 0xb153ffffb9feffffffffa8fb, limb1: 0x6730d2a0f6b0f6241eabfffe, limb2: 0x434bacd764774b84f38512bf, limb3: 0x1a0111ea397fe69a4b1ba7b6 })
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g105);
    let o1 = outputs.get_output(g108);
    let o2 = outputs.get_output(g124);
    let o3 = outputs.get_output(g127);
    mk_g2(F2 { a: o0, b: o1 }, F2 { a: o2, b: o3 })
}
#[inline(never)]
fn fp_sqrt(v: u384) -> (u384, u384) {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let g0 = circuit_mul(in0, in0);
    let g1 = circuit_mul(g0, in0);
    let g2 = circuit_mul(g1, g1);
    let g3 = circuit_mul(g2, g2);
    let g4 = circuit_mul(g3, in0);
    let g5 = circuit_mul(g4, g4);
    let g6 = circuit_mul(g5, g5);
    let g7 = circuit_mul(g6, g6);
    let g8 = circuit_mul(g7, g7);
    let g9 = circuit_mul(g8, g8);
    let g10 = circuit_mul(g9, g9);
    let g11 = circuit_mul(g10, g10);
    let g12 = circuit_mul(g11, g11);
    let g13 = circuit_mul(g12, g12);
    let g14 = circuit_mul(g13, in0);
    let g15 = circuit_mul(g14, g14);
    let g16 = circuit_mul(g15, g15);
    let g17 = circuit_mul(g16, g16);
    let g18 = circuit_mul(g17, g17);
    let g19 = circuit_mul(g18, in0);
    let g20 = circuit_mul(g19, g19);
    let g21 = circuit_mul(g20, g20);
    let g22 = circuit_mul(g21, g21);
    let g23 = circuit_mul(g22, g22);
    let g24 = circuit_mul(g23, in0);
    let g25 = circuit_mul(g24, g24);
    let g26 = circuit_mul(g25, in0);
    let g27 = circuit_mul(g26, g26);
    let g28 = circuit_mul(g27, in0);
    let g29 = circuit_mul(g28, g28);
    let g30 = circuit_mul(g29, in0);
    let g31 = circuit_mul(g30, g30);
    let g32 = circuit_mul(g31, g31);
    let g33 = circuit_mul(g32, in0);
    let g34 = circuit_mul(g33, g33);
    let g35 = circuit_mul(g34, g34);
    let g36 = circuit_mul(g35, in0);
    let g37 = circuit_mul(g36, g36);
    let g38 = circuit_mul(g37, g37);
    let g39 = circuit_mul(g38, g38);
    let g40 = circuit_mul(g39, g39);
    let g41 = circuit_mul(g40, in0);
    let g42 = circuit_mul(g41, g41);
    let g43 = circuit_mul(g42, in0);
    let g44 = circuit_mul(g43, g43);
    let g45 = circuit_mul(g44, in0);
    let g46 = circuit_mul(g45, g45);
    let g47 = circuit_mul(g46, g46);
    let g48 = circuit_mul(g47, g47);
    let g49 = circuit_mul(g48, in0);
    let g50 = circuit_mul(g49, g49);
    let g51 = circuit_mul(g50, g50);
    let g52 = circuit_mul(g51, in0);
    let g53 = circuit_mul(g52, g52);
    let g54 = circuit_mul(g53, in0);
    let g55 = circuit_mul(g54, g54);
    let g56 = circuit_mul(g55, in0);
    let g57 = circuit_mul(g56, g56);
    let g58 = circuit_mul(g57, in0);
    let g59 = circuit_mul(g58, g58);
    let g60 = circuit_mul(g59, in0);
    let g61 = circuit_mul(g60, g60);
    let g62 = circuit_mul(g61, in0);
    let g63 = circuit_mul(g62, g62);
    let g64 = circuit_mul(g63, in0);
    let g65 = circuit_mul(g64, g64);
    let g66 = circuit_mul(g65, in0);
    let g67 = circuit_mul(g66, g66);
    let g68 = circuit_mul(g67, in0);
    let g69 = circuit_mul(g68, g68);
    let g70 = circuit_mul(g69, in0);
    let g71 = circuit_mul(g70, g70);
    let g72 = circuit_mul(g71, g71);
    let g73 = circuit_mul(g72, g72);
    let g74 = circuit_mul(g73, in0);
    let g75 = circuit_mul(g74, g74);
    let g76 = circuit_mul(g75, in0);
    let g77 = circuit_mul(g76, g76);
    let g78 = circuit_mul(g77, g77);
    let g79 = circuit_mul(g78, in0);
    let g80 = circuit_mul(g79, g79);
    let g81 = circuit_mul(g80, g80);
    let g82 = circuit_mul(g81, g81);
    let g83 = circuit_mul(g82, in0);
    let g84 = circuit_mul(g83, g83);
    let g85 = circuit_mul(g84, in0);
    let g86 = circuit_mul(g85, g85);
    let g87 = circuit_mul(g86, g86);
    let g88 = circuit_mul(g87, in0);
    let g89 = circuit_mul(g88, g88);
    let g90 = circuit_mul(g89, g89);
    let g91 = circuit_mul(g90, g90);
    let g92 = circuit_mul(g91, in0);
    let g93 = circuit_mul(g92, g92);
    let g94 = circuit_mul(g93, g93);
    let g95 = circuit_mul(g94, g94);
    let g96 = circuit_mul(g95, in0);
    let g97 = circuit_mul(g96, g96);
    let g98 = circuit_mul(g97, g97);
    let g99 = circuit_mul(g98, in0);
    let g100 = circuit_mul(g99, g99);
    let g101 = circuit_mul(g100, in0);
    let g102 = circuit_mul(g101, g101);
    let g103 = circuit_mul(g102, g102);
    let g104 = circuit_mul(g103, g103);
    let g105 = circuit_mul(g104, g104);
    let g106 = circuit_mul(g105, in0);
    let g107 = circuit_mul(g106, g106);
    let g108 = circuit_mul(g107, in0);
    let g109 = circuit_mul(g108, g108);
    let g110 = circuit_mul(g109, g109);
    let g111 = circuit_mul(g110, in0);
    let g112 = circuit_mul(g111, g111);
    let g113 = circuit_mul(g112, in0);
    let g114 = circuit_mul(g113, g113);
    let g115 = circuit_mul(g114, in0);
    let g116 = circuit_mul(g115, g115);
    let g117 = circuit_mul(g116, g116);
    let g118 = circuit_mul(g117, in0);
    let g119 = circuit_mul(g118, g118);
    let g120 = circuit_mul(g119, g119);
    let g121 = circuit_mul(g120, g120);
    let g122 = circuit_mul(g121, in0);
    let g123 = circuit_mul(g122, g122);
    let g124 = circuit_mul(g123, in0);
    let g125 = circuit_mul(g124, g124);
    let g126 = circuit_mul(g125, in0);
    let g127 = circuit_mul(g126, g126);
    let g128 = circuit_mul(g127, in0);
    let g129 = circuit_mul(g128, g128);
    let g130 = circuit_mul(g129, g129);
    let g131 = circuit_mul(g130, in0);
    let g132 = circuit_mul(g131, g131);
    let g133 = circuit_mul(g132, in0);
    let g134 = circuit_mul(g133, g133);
    let g135 = circuit_mul(g134, g134);
    let g136 = circuit_mul(g135, in0);
    let g137 = circuit_mul(g136, g136);
    let g138 = circuit_mul(g137, in0);
    let g139 = circuit_mul(g138, g138);
    let g140 = circuit_mul(g139, g139);
    let g141 = circuit_mul(g140, g140);
    let g142 = circuit_mul(g141, in0);
    let g143 = circuit_mul(g142, g142);
    let g144 = circuit_mul(g143, g143);
    let g145 = circuit_mul(g144, g144);
    let g146 = circuit_mul(g145, g145);
    let g147 = circuit_mul(g146, g146);
    let g148 = circuit_mul(g147, in0);
    let g149 = circuit_mul(g148, g148);
    let g150 = circuit_mul(g149, in0);
    let g151 = circuit_mul(g150, g150);
    let g152 = circuit_mul(g151, g151);
    let g153 = circuit_mul(g152, in0);
    let g154 = circuit_mul(g153, g153);
    let g155 = circuit_mul(g154, g154);
    let g156 = circuit_mul(g155, g155);
    let g157 = circuit_mul(g156, in0);
    let g158 = circuit_mul(g157, g157);
    let g159 = circuit_mul(g158, g158);
    let g160 = circuit_mul(g159, in0);
    let g161 = circuit_mul(g160, g160);
    let g162 = circuit_mul(g161, in0);
    let g163 = circuit_mul(g162, g162);
    let g164 = circuit_mul(g163, in0);
    let g165 = circuit_mul(g164, g164);
    let g166 = circuit_mul(g165, g165);
    let g167 = circuit_mul(g166, in0);
    let g168 = circuit_mul(g167, g167);
    let g169 = circuit_mul(g168, g168);
    let g170 = circuit_mul(g169, in0);
    let g171 = circuit_mul(g170, g170);
    let g172 = circuit_mul(g171, in0);
    let g173 = circuit_mul(g172, g172);
    let g174 = circuit_mul(g173, g173);
    let g175 = circuit_mul(g174, g174);
    let g176 = circuit_mul(g175, in0);
    let g177 = circuit_mul(g176, g176);
    let g178 = circuit_mul(g177, in0);
    let g179 = circuit_mul(g178, g178);
    let g180 = circuit_mul(g179, g179);
    let g181 = circuit_mul(g180, in0);
    let g182 = circuit_mul(g181, g181);
    let g183 = circuit_mul(g182, g182);
    let g184 = circuit_mul(g183, in0);
    let g185 = circuit_mul(g184, g184);
    let g186 = circuit_mul(g185, in0);
    let g187 = circuit_mul(g186, g186);
    let g188 = circuit_mul(g187, in0);
    let g189 = circuit_mul(g188, g188);
    let g190 = circuit_mul(g189, g189);
    let g191 = circuit_mul(g190, in0);
    let g192 = circuit_mul(g191, g191);
    let g193 = circuit_mul(g192, in0);
    let g194 = circuit_mul(g193, g193);
    let g195 = circuit_mul(g194, g194);
    let g196 = circuit_mul(g195, g195);
    let g197 = circuit_mul(g196, in0);
    let g198 = circuit_mul(g197, g197);
    let g199 = circuit_mul(g198, g198);
    let g200 = circuit_mul(g199, g199);
    let g201 = circuit_mul(g200, g200);
    let g202 = circuit_mul(g201, in0);
    let g203 = circuit_mul(g202, g202);
    let g204 = circuit_mul(g203, in0);
    let g205 = circuit_mul(g204, g204);
    let g206 = circuit_mul(g205, in0);
    let g207 = circuit_mul(g206, g206);
    let g208 = circuit_mul(g207, g207);
    let g209 = circuit_mul(g208, in0);
    let g210 = circuit_mul(g209, g209);
    let g211 = circuit_mul(g210, in0);
    let g212 = circuit_mul(g211, g211);
    let g213 = circuit_mul(g212, in0);
    let g214 = circuit_mul(g213, g213);
    let g215 = circuit_mul(g214, g214);
    let g216 = circuit_mul(g215, in0);
    let g217 = circuit_mul(g216, g216);
    let g218 = circuit_mul(g217, g217);
    let g219 = circuit_mul(g218, g218);
    let g220 = circuit_mul(g219, in0);
    let g221 = circuit_mul(g220, g220);
    let g222 = circuit_mul(g221, g221);
    let g223 = circuit_mul(g222, in0);
    let g224 = circuit_mul(g223, g223);
    let g225 = circuit_mul(g224, in0);
    let g226 = circuit_mul(g225, g225);
    let g227 = circuit_mul(g226, in0);
    let g228 = circuit_mul(g227, g227);
    let g229 = circuit_mul(g228, g228);
    let g230 = circuit_mul(g229, g229);
    let g231 = circuit_mul(g230, g230);
    let g232 = circuit_mul(g231, g231);
    let g233 = circuit_mul(g232, in0);
    let g234 = circuit_mul(g233, g233);
    let g235 = circuit_mul(g234, g234);
    let g236 = circuit_mul(g235, g235);
    let g237 = circuit_mul(g236, in0);
    let g238 = circuit_mul(g237, g237);
    let g239 = circuit_mul(g238, in0);
    let g240 = circuit_mul(g239, g239);
    let g241 = circuit_mul(g240, in0);
    let g242 = circuit_mul(g241, g241);
    let g243 = circuit_mul(g242, in0);
    let g244 = circuit_mul(g243, g243);
    let g245 = circuit_mul(g244, g244);
    let g246 = circuit_mul(g245, g245);
    let g247 = circuit_mul(g246, in0);
    let g248 = circuit_mul(g247, g247);
    let g249 = circuit_mul(g248, in0);
    let g250 = circuit_mul(g249, g249);
    let g251 = circuit_mul(g250, in0);
    let g252 = circuit_mul(g251, g251);
    let g253 = circuit_mul(g252, g252);
    let g254 = circuit_mul(g253, g253);
    let g255 = circuit_mul(g254, g254);
    let g256 = circuit_mul(g255, g255);
    let g257 = circuit_mul(g256, in0);
    let g258 = circuit_mul(g257, g257);
    let g259 = circuit_mul(g258, g258);
    let g260 = circuit_mul(g259, in0);
    let g261 = circuit_mul(g260, g260);
    let g262 = circuit_mul(g261, g261);
    let g263 = circuit_mul(g262, g262);
    let g264 = circuit_mul(g263, g263);
    let g265 = circuit_mul(g264, in0);
    let g266 = circuit_mul(g265, g265);
    let g267 = circuit_mul(g266, g266);
    let g268 = circuit_mul(g267, g267);
    let g269 = circuit_mul(g268, in0);
    let g270 = circuit_mul(g269, g269);
    let g271 = circuit_mul(g270, g270);
    let g272 = circuit_mul(g271, in0);
    let g273 = circuit_mul(g272, g272);
    let g274 = circuit_mul(g273, g273);
    let g275 = circuit_mul(g274, in0);
    let g276 = circuit_mul(g275, g275);
    let g277 = circuit_mul(g276, in0);
    let g278 = circuit_mul(g277, g277);
    let g279 = circuit_mul(g278, in0);
    let g280 = circuit_mul(g279, g279);
    let g281 = circuit_mul(g280, in0);
    let g282 = circuit_mul(g281, g281);
    let g283 = circuit_mul(g282, in0);
    let g284 = circuit_mul(g283, g283);
    let g285 = circuit_mul(g284, in0);
    let g286 = circuit_mul(g285, g285);
    let g287 = circuit_mul(g286, g286);
    let g288 = circuit_mul(g287, in0);
    let g289 = circuit_mul(g288, g288);
    let g290 = circuit_mul(g289, in0);
    let g291 = circuit_mul(g290, g290);
    let g292 = circuit_mul(g291, g291);
    let g293 = circuit_mul(g292, g292);
    let g294 = circuit_mul(g293, in0);
    let g295 = circuit_mul(g294, g294);
    let g296 = circuit_mul(g295, in0);
    let g297 = circuit_mul(g296, g296);
    let g298 = circuit_mul(g297, in0);
    let g299 = circuit_mul(g298, g298);
    let g300 = circuit_mul(g299, g299);
    let g301 = circuit_mul(g300, g300);
    let g302 = circuit_mul(g301, in0);
    let g303 = circuit_mul(g302, g302);
    let g304 = circuit_mul(g303, in0);
    let g305 = circuit_mul(g304, g304);
    let g306 = circuit_mul(g305, g305);
    let g307 = circuit_mul(g306, g306);
    let g308 = circuit_mul(g307, g307);
    let g309 = circuit_mul(g308, g308);
    let g310 = circuit_mul(g309, in0);
    let g311 = circuit_mul(g310, g310);
    let g312 = circuit_mul(g311, in0);
    let g313 = circuit_mul(g312, g312);
    let g314 = circuit_mul(g313, g313);
    let g315 = circuit_mul(g314, in0);
    let g316 = circuit_mul(g315, g315);
    let g317 = circuit_mul(g316, g316);
    let g318 = circuit_mul(g317, g317);
    let g319 = circuit_mul(g318, in0);
    let g320 = circuit_mul(g319, g319);
    let g321 = circuit_mul(g320, g320);
    let g322 = circuit_mul(g321, in0);
    let g323 = circuit_mul(g322, g322);
    let g324 = circuit_mul(g323, g323);
    let g325 = circuit_mul(g324, in0);
    let g326 = circuit_mul(g325, g325);
    let g327 = circuit_mul(g326, g326);
    let g328 = circuit_mul(g327, g327);
    let g329 = circuit_mul(g328, g328);
    let g330 = circuit_mul(g329, g329);
    let g331 = circuit_mul(g330, g330);
    let g332 = circuit_mul(g331, in0);
    let g333 = circuit_mul(g332, g332);
    let g334 = circuit_mul(g333, in0);
    let g335 = circuit_mul(g334, g334);
    let g336 = circuit_mul(g335, in0);
    let g337 = circuit_mul(g336, g336);
    let g338 = circuit_mul(g337, in0);
    let g339 = circuit_mul(g338, g338);
    let g340 = circuit_mul(g339, g339);
    let g341 = circuit_mul(g340, in0);
    let g342 = circuit_mul(g341, g341);
    let g343 = circuit_mul(g342, in0);
    let g344 = circuit_mul(g343, g343);
    let g345 = circuit_mul(g344, g344);
    let g346 = circuit_mul(g345, in0);
    let g347 = circuit_mul(g346, g346);
    let g348 = circuit_mul(g347, g347);
    let g349 = circuit_mul(g348, in0);
    let g350 = circuit_mul(g349, g349);
    let g351 = circuit_mul(g350, in0);
    let g352 = circuit_mul(g351, g351);
    let g353 = circuit_mul(g352, g352);
    let g354 = circuit_mul(g353, g353);
    let g355 = circuit_mul(g354, g354);
    let g356 = circuit_mul(g355, g355);
    let g357 = circuit_mul(g356, in0);
    let g358 = circuit_mul(g357, g357);
    let g359 = circuit_mul(g358, in0);
    let g360 = circuit_mul(g359, g359);
    let g361 = circuit_mul(g360, in0);
    let g362 = circuit_mul(g361, g361);
    let g363 = circuit_mul(g362, in0);
    let g364 = circuit_mul(g363, g363);
    let g365 = circuit_mul(g364, g364);
    let g366 = circuit_mul(g365, in0);
    let g367 = circuit_mul(g366, g366);
    let g368 = circuit_mul(g367, in0);
    let g369 = circuit_mul(g368, g368);
    let g370 = circuit_mul(g369, g369);
    let g371 = circuit_mul(g370, g370);
    let g372 = circuit_mul(g371, g371);
    let g373 = circuit_mul(g372, in0);
    let g374 = circuit_mul(g373, g373);
    let g375 = circuit_mul(g374, g374);
    let g376 = circuit_mul(g375, g375);
    let g377 = circuit_mul(g376, in0);
    let g378 = circuit_mul(g377, g377);
    let g379 = circuit_mul(g378, g378);
    let g380 = circuit_mul(g379, g379);
    let g381 = circuit_mul(g380, g380);
    let g382 = circuit_mul(g381, g381);
    let g383 = circuit_mul(g382, g382);
    let g384 = circuit_mul(g383, in0);
    let g385 = circuit_mul(g384, g384);
    let g386 = circuit_mul(g385, in0);
    let g387 = circuit_mul(g386, g386);
    let g388 = circuit_mul(g387, in0);
    let g389 = circuit_mul(g388, g388);
    let g390 = circuit_mul(g389, in0);
    let g391 = circuit_mul(g390, g390);
    let g392 = circuit_mul(g391, g391);
    let g393 = circuit_mul(g392, in0);
    let g394 = circuit_mul(g393, g393);
    let g395 = circuit_mul(g394, g394);
    let g396 = circuit_mul(g395, in0);
    let g397 = circuit_mul(g396, g396);
    let g398 = circuit_mul(g397, g397);
    let g399 = circuit_mul(g398, in0);
    let g400 = circuit_mul(g399, g399);
    let g401 = circuit_mul(g400, g400);
    let g402 = circuit_mul(g401, in0);
    let g403 = circuit_mul(g402, g402);
    let g404 = circuit_mul(g403, in0);
    let g405 = circuit_mul(g404, g404);
    let g406 = circuit_mul(g405, in0);
    let g407 = circuit_mul(g406, g406);
    let g408 = circuit_mul(g407, in0);
    let g409 = circuit_mul(g408, g408);
    let g410 = circuit_mul(g409, in0);
    let g411 = circuit_mul(g410, g410);
    let g412 = circuit_mul(g411, in0);
    let g413 = circuit_mul(g412, g412);
    let g414 = circuit_mul(g413, in0);
    let g415 = circuit_mul(g414, g414);
    let g416 = circuit_mul(g415, in0);
    let g417 = circuit_mul(g416, g416);
    let g418 = circuit_mul(g417, in0);
    let g419 = circuit_mul(g418, g418);
    let g420 = circuit_mul(g419, in0);
    let g421 = circuit_mul(g420, g420);
    let g422 = circuit_mul(g421, in0);
    let g423 = circuit_mul(g422, g422);
    let g424 = circuit_mul(g423, in0);
    let g425 = circuit_mul(g424, g424);
    let g426 = circuit_mul(g425, in0);
    let g427 = circuit_mul(g426, g426);
    let g428 = circuit_mul(g427, in0);
    let g429 = circuit_mul(g428, g428);
    let g430 = circuit_mul(g429, in0);
    let g431 = circuit_mul(g430, g430);
    let g432 = circuit_mul(g431, in0);
    let g433 = circuit_mul(g432, g432);
    let g434 = circuit_mul(g433, in0);
    let g435 = circuit_mul(g434, g434);
    let g436 = circuit_mul(g435, g435);
    let g437 = circuit_mul(g436, in0);
    let g438 = circuit_mul(g437, g437);
    let g439 = circuit_mul(g438, g438);
    let g440 = circuit_mul(g439, in0);
    let g441 = circuit_mul(g440, g440);
    let g442 = circuit_mul(g441, in0);
    let g443 = circuit_mul(g442, g442);
    let g444 = circuit_mul(g443, g443);
    let g445 = circuit_mul(g444, g444);
    let g446 = circuit_mul(g445, g445);
    let g447 = circuit_mul(g446, in0);
    let g448 = circuit_mul(g447, g447);
    let g449 = circuit_mul(g448, g448);
    let g450 = circuit_mul(g449, in0);
    let g451 = circuit_mul(g450, g450);
    let g452 = circuit_mul(g451, g451);
    let g453 = circuit_mul(g452, in0);
    let g454 = circuit_mul(g453, g453);
    let g455 = circuit_mul(g454, g454);
    let g456 = circuit_mul(g455, g455);
    let g457 = circuit_mul(g456, in0);
    let g458 = circuit_mul(g457, g457);
    let g459 = circuit_mul(g458, in0);
    let g460 = circuit_mul(g459, g459);
    let g461 = circuit_mul(g460, in0);
    let g462 = circuit_mul(g461, g461);
    let g463 = circuit_mul(g462, in0);
    let g464 = circuit_mul(g463, g463);
    let g465 = circuit_mul(g464, in0);
    let g466 = circuit_mul(g465, g465);
    let g467 = circuit_mul(g466, in0);
    let g468 = circuit_mul(g467, g467);
    let g469 = circuit_mul(g468, in0);
    let g470 = circuit_mul(g469, g469);
    let g471 = circuit_mul(g470, in0);
    let g472 = circuit_mul(g471, g471);
    let g473 = circuit_mul(g472, in0);
    let g474 = circuit_mul(g473, g473);
    let g475 = circuit_mul(g474, in0);
    let g476 = circuit_mul(g475, g475);
    let g477 = circuit_mul(g476, in0);
    let g478 = circuit_mul(g477, g477);
    let g479 = circuit_mul(g478, in0);
    let g480 = circuit_mul(g479, g479);
    let g481 = circuit_mul(g480, in0);
    let g482 = circuit_mul(g481, g481);
    let g483 = circuit_mul(g482, in0);
    let g484 = circuit_mul(g483, g483);
    let g485 = circuit_mul(g484, in0);
    let g486 = circuit_mul(g485, g485);
    let g487 = circuit_mul(g486, in0);
    let g488 = circuit_mul(g487, g487);
    let g489 = circuit_mul(g488, in0);
    let g490 = circuit_mul(g489, g489);
    let g491 = circuit_mul(g490, in0);
    let g492 = circuit_mul(g491, g491);
    let g493 = circuit_mul(g492, in0);
    let g494 = circuit_mul(g493, g493);
    let g495 = circuit_mul(g494, g494);
    let g496 = circuit_mul(g495, in0);
    let g497 = circuit_mul(g496, g496);
    let g498 = circuit_mul(g497, in0);
    let g499 = circuit_mul(g498, g498);
    let g500 = circuit_mul(g499, in0);
    let g501 = circuit_mul(g500, g500);
    let g502 = circuit_mul(g501, g501);
    let g503 = circuit_mul(g502, g502);
    let g504 = circuit_mul(g503, in0);
    let g505 = circuit_mul(g504, g504);
    let g506 = circuit_mul(g505, in0);
    let g507 = circuit_mul(g506, g506);
    let g508 = circuit_mul(g507, in0);
    let g509 = circuit_mul(g508, g508);
    let g510 = circuit_mul(g509, in0);
    let g511 = circuit_mul(g510, g510);
    let g512 = circuit_mul(g511, in0);
    let g513 = circuit_mul(g512, g512);
    let g514 = circuit_mul(g513, in0);
    let g515 = circuit_mul(g514, g514);
    let g516 = circuit_mul(g515, in0);
    let g517 = circuit_mul(g516, g516);
    let g518 = circuit_mul(g517, in0);
    let g519 = circuit_mul(g518, g518);
    let g520 = circuit_mul(g519, g519);
    let g521 = circuit_mul(g520, in0);
    let g522 = circuit_mul(g521, g521);
    let g523 = circuit_mul(g522, in0);
    let g524 = circuit_mul(g523, g523);
    let g525 = circuit_mul(g524, in0);
    let g526 = circuit_mul(g525, g525);
    let g527 = circuit_mul(g526, in0);
    let g528 = circuit_mul(g527, g527);
    let g529 = circuit_mul(g528, in0);
    let g530 = circuit_mul(g529, g529);
    let g531 = circuit_mul(g530, in0);
    let g532 = circuit_mul(g531, g531);
    let g533 = circuit_mul(g532, in0);
    let g534 = circuit_mul(g533, g533);
    let g535 = circuit_mul(g534, in0);
    let g536 = circuit_mul(g535, g535);
    let g537 = circuit_mul(g536, in0);
    let g538 = circuit_mul(g537, g537);
    let g539 = circuit_mul(g538, in0);
    let g540 = circuit_mul(g539, g539);
    let g541 = circuit_mul(g540, in0);
    let g542 = circuit_mul(g541, g541);
    let g543 = circuit_mul(g542, in0);
    let g544 = circuit_mul(g543, g543);
    let g545 = circuit_mul(g544, in0);
    let g546 = circuit_mul(g545, g545);
    let g547 = circuit_mul(g546, in0);
    let g548 = circuit_mul(g547, g547);
    let g549 = circuit_mul(g548, in0);
    let g550 = circuit_mul(g549, g549);
    let g551 = circuit_mul(g550, in0);
    let g552 = circuit_mul(g551, g551);
    let g553 = circuit_mul(g552, in0);
    let g554 = circuit_mul(g553, g553);
    let g555 = circuit_mul(g554, in0);
    let g556 = circuit_mul(g555, g555);
    let g557 = circuit_mul(g556, in0);
    let g558 = circuit_mul(g557, g557);
    let g559 = circuit_mul(g558, in0);
    let g560 = circuit_mul(g559, g559);
    let g561 = circuit_mul(g560, in0);
    let g562 = circuit_mul(g561, g561);
    let g563 = circuit_mul(g562, in0);
    let g564 = circuit_mul(g563, g563);
    let g565 = circuit_mul(g564, in0);
    let g566 = circuit_mul(g565, g565);
    let g567 = circuit_mul(g566, in0);
    let g568 = circuit_mul(g567, g567);
    let g569 = circuit_mul(g568, in0);
    let g570 = circuit_mul(g569, g569);
    let g571 = circuit_mul(g570, in0);
    let g572 = circuit_mul(g571, g571);
    let g573 = circuit_mul(g572, in0);
    let g574 = circuit_mul(g573, g573);
    let g575 = circuit_mul(g574, in0);
    let g576 = circuit_mul(g575, g575);
    let g577 = circuit_mul(g576, in0);
    let g578 = circuit_mul(g577, g577);
    let g579 = circuit_mul(g578, in0);
    let g580 = circuit_mul(g579, g579);
    let g581 = circuit_mul(g580, in0);
    let g582 = circuit_mul(g581, g581);
    let g583 = circuit_mul(g582, in0);
    let g584 = circuit_mul(g583, g583);
    let g585 = circuit_mul(g584, in0);
    let g586 = circuit_mul(g585, g585);
    let g587 = circuit_mul(g586, g586);
    let g588 = circuit_mul(g587, in0);
    let g589 = circuit_mul(g588, g588);
    let g590 = circuit_mul(g589, g589);
    let g591 = circuit_mul(g590, in0);
    let g592 = circuit_mul(g591, g591);
    let g593 = circuit_mul(g592, g592);
    let g594 = circuit_mul(g593, in0);
    let g595 = circuit_mul(g594, g594);
    let g596 = circuit_mul(g595, g595);
    let g597 = circuit_mul(g596, in0);
    let g598 = circuit_mul(g597, g597);
    let g599 = circuit_mul(g598, g598);
    let g600 = circuit_mul(g599, in0);
    let g601 = circuit_mul(g600, g600);
    let g602 = circuit_mul(g601, g601);
    let g603 = circuit_mul(g602, in0);
    let g604 = circuit_mul(g603, g603);
    let g605 = circuit_mul(g604, in0);
    let g606 = circuit_mul(g605, g605);
    let g607 = circuit_sub(g606, in0);
    let outputs = (g605, g607)
        .new_inputs()
        .next(v)
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g605);
    let o1 = outputs.get_output(g607);
    (o0, o1)
}
#[inline(never)]
fn f2_norm(v: F2) -> u384 {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let g0 = circuit_mul(in0, in1);
    let g1 = circuit_mul(in2, in3);
    let g2 = circuit_add(g0, g1);
    let outputs = (g2,)
        .new_inputs()
        .next(v.a)
        .next(v.a)
        .next(v.b)
        .next(v.b)
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g2);
    o0
}
#[inline(never)]
fn half_sum(a: u384, s: u384) -> u384 {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let g0 = circuit_add(in0, in1);
    let g1 = circuit_mul(g0, in2);
    let outputs = (g1,)
        .new_inputs()
        .next(a)
        .next(s)
        .next(u384 { limb0: 0x58a9ffffdcff7fffffffd556, limb1: 0xb39869507b587b120f55ffff, limb2: 0x21a5d66bb23ba5c279c2895f, limb3: 0xd0088f51cbff34d258dd3db })
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g1);
    o0
}
#[inline(never)]
fn f2_im(b: u384, x0: u384) -> u384 {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let g0 = circuit_add(in1, in2);
    let g1 = circuit_inverse(g0);
    let g2 = circuit_mul(in0, g1);
    let outputs = (g2,)
        .new_inputs()
        .next(b)
        .next(x0)
        .next(x0)
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g2);
    o0
}
#[inline(never)]
fn psi(q: G2) -> G2 {
    core::internal::revoke_ap_tracking();
    let q = q.unbox();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let in2 = CircuitElement::<CircuitInput<2>> {};
    let in3 = CircuitElement::<CircuitInput<3>> {};
    let in4 = CircuitElement::<CircuitInput<4>> {};
    let in5 = CircuitElement::<CircuitInput<5>> {};
    let in6 = CircuitElement::<CircuitInput<6>> {};
    let in7 = CircuitElement::<CircuitInput<7>> {};
    let g0 = circuit_sub(in4, in1);
    let g1 = circuit_mul(in0, in4);
    let g2 = circuit_mul(g0, in5);
    let g3 = circuit_sub(g1, g2);
    let g4 = circuit_mul(in0, in5);
    let g5 = circuit_mul(g0, in4);
    let g6 = circuit_add(g4, g5);
    let g7 = circuit_sub(in4, in3);
    let g8 = circuit_mul(in2, in6);
    let g9 = circuit_mul(g7, in7);
    let g10 = circuit_sub(g8, g9);
    let g11 = circuit_mul(in2, in7);
    let g12 = circuit_mul(g7, in6);
    let g13 = circuit_add(g11, g12);
    let outputs = (g3, g6, g10, g13)
        .new_inputs()
        .next(q.x.a)
        .next(q.x.b)
        .next(q.y.a)
        .next(q.y.b)
        .next(u384 { limb0: 0x0, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .next(u384 { limb0: 0x4f49fffd8bfd00000000aaad, limb1: 0x897d29650fb85f9b409427eb, limb2: 0x63d4de85aa0d857d89759ad4, limb3: 0x1a0111ea397fe699ec024086 })
        .next(u384 { limb0: 0x3e67fa0af1ee7b04121bdea2, limb1: 0xef396489f61eb45e304466cf, limb2: 0xd77a2cd91c3dedd930b1cf60, limb3: 0x135203e60180a68ee2e9c448 })
        .next(u384 { limb0: 0x72ec05f4c81084fbede3cc09, limb1: 0x77f76e17009241c5ee67992f, limb2: 0x6bd17ffe48395dabc2d3435e, limb3: 0x6af0e0437ff400b6831e36d })
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g3);
    let o1 = outputs.get_output(g6);
    let o2 = outputs.get_output(g10);
    let o3 = outputs.get_output(g13);
    mk_g2(F2 { a: o0, b: o1 }, F2 { a: o2, b: o3 })
}

// ---- encoding ---------------------------------------------------------------

const POW96: u256 = 0x1000000000000000000000000;
const POW64: u256 = 0x10000000000000000;
const POW32: u256 = 0x100000000;

fn limb(v: u256) -> felt252 {
    v.try_into().unwrap()
}

/// h * 2^256 + l as a u384 (h < 2^128).
fn to_u384(h: u128, l: u256) -> u384 {
    let r = l / POW96;
    let h: u256 = h.into();
    u384 {
        limb0: limb(l % POW96).try_into().unwrap(),
        limb1: limb(r % POW96).try_into().unwrap(),
        limb2: limb(r / POW96 + (h % POW32) * POW64).try_into().unwrap(),
        limb3: limb(h / POW32).try_into().unwrap(),
    }
}

/// (v / 2^256, v % 2^256).
fn from_u384(v: u384) -> (u128, u256) {
    let l0: felt252 = v.limb0.into();
    let l1: felt252 = v.limb1.into();
    let l2: felt252 = v.limb2.into();
    let l3: felt252 = v.limb3.into();
    let (l0, l1, l2, l3): (u256, u256, u256, u256) = (l0.into(), l1.into(), l2.into(), l3.into());
    let lo = l0 + l1 * POW96 + (l2 % POW64) * POW96 * POW96;
    let hi = l2 / POW64 + l3 * POW32;
    (hi.try_into().unwrap(), lo)
}

/// The field element at byte `off`: None unless its top 16 bytes are zero
/// and it is below p.
fn read_fp(input: @Bytes, off: u32) -> Option<u384> {
    let hi = bytes::load(input, off.into());
    let lo = bytes::load(input, (off + 32).into());
    if hi.high != 0 || hi.low > P_HI || (hi.low == P_HI && lo >= P_LO) {
        return None;
    }
    Some(to_u384(hi.low, lo))
}

fn push_fp(ref b: bytes::Builder, v: u384) {
    let (hi, lo) = from_u384(v);
    bytes::push_chunk(ref b, 0);
    bytes::push_chunk(ref b, hi);
    bytes::push_chunk(ref b, lo.high);
    bytes::push_chunk(ref b, lo.low);
}

/// A G1 point at `off`: None if malformed or off the curve; Some(None) for
/// the point at infinity.
fn read_g1(input: @Bytes, off: u32) -> Option<Option<G1>> {
    let x = read_fp(input, off)?;
    let y = read_fp(input, off + 64)?;
    if x == zero() && y == zero() {
        return Some(None);
    }
    let p = G1 { x, y };
    if g1_curve(p) != zero() {
        return None;
    }
    Some(Some(p))
}

fn read_g2(input: @Bytes, off: u32) -> Option<Option<G2>> {
    let xa = read_fp(input, off)?;
    let xb = read_fp(input, off + 64)?;
    let ya = read_fp(input, off + 128)?;
    let yb = read_fp(input, off + 192)?;
    let q = mk_g2(F2 { a: xa, b: xb }, F2 { a: ya, b: yb });
    if q.x == f2_zero() && q.y == f2_zero() {
        return Some(None);
    }
    if g2_curve(q) != f2_zero() {
        return None;
    }
    Some(Some(q))
}

fn encode_g1(p: Option<G1>) -> Bytes {
    let mut b = bytes::builder();
    match p {
        Some(p) => {
            push_fp(ref b, p.x);
            push_fp(ref b, p.y);
        },
        None => {
            push_fp(ref b, zero());
            push_fp(ref b, zero());
        },
    }
    bytes::finish(b)
}

fn encode_g2(q: Option<G2>) -> Bytes {
    let mut b = bytes::builder();
    let q = match q {
        Some(q) => q,
        None => mk_g2(f2_zero(), f2_zero()),
    };
    push_fp(ref b, q.x.a);
    push_fp(ref b, q.x.b);
    push_fp(ref b, q.y.a);
    push_fp(ref b, q.y.b);
    bytes::finish(b)
}

// ---- group operations -----------------------------------------------------

fn g1_add(p: Option<G1>, q: Option<G1>) -> Option<G1> {
    let p = match p {
        Some(p) => p,
        None => { return q; },
    };
    let q = match q {
        Some(q) => q,
        None => { return Some(p); },
    };
    if p.x == q.x {
        if p.y == q.y && p.y != zero() {
            return g1_d1(p);
        }
        return None;
    }
    g1_d0a(p, q)
}

fn g2_add(p: Option<G2>, q: Option<G2>) -> Option<G2> {
    let p = match p {
        Some(p) => p,
        None => { return q; },
    };
    let q = match q {
        Some(q) => q,
        None => { return Some(p); },
    };
    if p.x == q.x {
        if p.y == q.y && p.y != f2_zero() {
            return g2_d1(p);
        }
        return None;
    }
    g2_d0a(p, q)
}

/// s * p, double-and-add from the top set bit of s.
#[inline(never)]
fn g1_mul(p: Option<G1>, s: u256) -> Option<G1> {
    core::internal::revoke_ap_tracking();
    let mut acc: Option<G1> = None;
    let mut bit: u256 = 0x8000000000000000000000000000000000000000000000000000000000000000;
    while bit != 0 && s & bit == 0 {
        bit /= 2;
    }
    while bit != 0 {
        acc = g1_add(acc, acc);
        if s & bit != 0 {
            acc = g1_add(acc, p);
        }
        bit /= 2;
    }
    acc
}

#[inline(never)]
fn g2_mul(q: Option<G2>, s: u256) -> Option<G2> {
    core::internal::revoke_ap_tracking();
    let mut acc: Option<G2> = None;
    let mut bit: u256 = 0x8000000000000000000000000000000000000000000000000000000000000000;
    while bit != 0 && s & bit == 0 {
        bit /= 2;
    }
    while bit != 0 {
        acc = g2_add(acc, acc);
        if s & bit != 0 {
            acc = g2_add(acc, q);
        }
        bit /= 2;
    }
    acc
}

/// [|x|]q by the chain of |x|'s bits; None on an exceptional step (a
/// doubling of y = 0 or an addition of +-q), which needs k q = O for some
/// 0 < k < 2^66: never for q of order r.
fn g2_xmul(q: G2) -> Option<G2> {
    core::internal::revoke_ap_tracking();
    let mut t = q;
    for seg in xsegs() {
        let (mut k, a) = *seg;
        while k > 4 {
            t = g2_d4(t)?;
            k -= 4;
        }
        if !a {
            t = g2_d4(t)?;
        } else if k == 4 {
            t = g2_d4a(t, q)?;
        } else {
            while k > 1 {
                t = g2_d1(t)?;
                k -= 1;
            }
            t = g2_d1a(t, q)?;
        }
    }
    Some(t)
}

/// [|x|]p by the same chain (None on an exceptional step).
fn g1_xmul(p: G1) -> Option<G1> {
    core::internal::revoke_ap_tracking();
    let mut t = p;
    for seg in xsegs() {
        let (mut k, a) = *seg;
        while k > 4 {
            t = g1_d4(t)?;
            k -= 4;
        }
        if !a {
            t = g1_d4(t)?;
        } else if k == 4 {
            t = g1_d4a(t, p)?;
        } else {
            while k > 1 {
                t = g1_d1(t)?;
                k -= 1;
            }
            t = g1_d1a(t, p)?;
        }
    }
    Some(t)
}

/// The chain of |x| after its leading bit: runs of k doublings, each but
/// the last followed by an addition of the base (a).
fn xsegs() -> Span<(u32, bool)> {
    array![(1, true), (2, true), (3, true), (9, true), (32, true), (16, false)].span()
}

/// p in G1, or infinity: phi(p) = -[x^2]p with phi(x, y) = (BETA x, y)
/// (Scott, "A note on group membership tests for G1, G2 and GT on BLS
/// pairing-friendly curves", 2021; checked on every small-order point in
/// scripts/bls/ref.py). An exceptional step means p has order below 2^66.
fn in_g1(p: Option<G1>) -> bool {
    let p = match p {
        Some(p) => p,
        None => { return true; },
    };
    let t = match g1_xmul(p) {
        Some(t) => t,
        None => { return false; },
    };
    let t = match g1_xmul(t) {
        Some(t) => t,
        None => { return false; },
    };
    let (a, b) = g1_endo(p, t);
    a == zero() && b == zero()
}

/// q in G2, or infinity: psi(q) = [x]q (same note).
fn in_g2(q: Option<G2>) -> bool {
    let q = match q {
        Some(q) => q,
        None => { return true; },
    };
    let t = match g2_xmul(q) {
        Some(t) => t,
        None => { return false; },
    };
    let (a, b) = g2_endo(q, t);
    a == f2_zero() && b == f2_zero()
}

/// p in G1, or infinity, by the definition of G1: [r]p = O (g1_mul over
/// the bits of r). The check of the proved mode (hyperdrive.toml
/// `[precompiles] proved_g2`; G2Subgroup.lean `inG1R_iff`).
fn in_g1_r(p: Option<G1>) -> bool {
    match g1_mul(p, R) {
        Some(_) => false,
        None => true,
    }
}

/// q in G2, or infinity, by the definition: [r]q = O (`inG2R_iff`).
fn in_g2_r(q: Option<G2>) -> bool {
    match g2_mul(q, R) {
        Some(_) => false,
        None => true,
    }
}

/// The G1 subgroup check of the mode: in_g1_r if proved, else in_g1.
fn g1_member(p: Option<G1>, proved: bool) -> bool {
    if proved {
        in_g1_r(p)
    } else {
        in_g1(p)
    }
}

/// The G2 subgroup check of the mode: in_g2_r if proved, else in_g2.
fn g2_member(q: Option<G2>, proved: bool) -> bool {
    if proved {
        in_g2_r(q)
    } else {
        in_g2(q)
    }
}

/// (v / 2^128, v % 2^128) digits of v in base 16, most significant first,
/// leading zeros dropped.
fn nibbles(s: u256) -> Array<u8> {
    let mut rev: Array<u8> = array![];
    let sixteen: NonZero<u128> = 16;
    let mut lo = s.low;
    let mut hi = s.high;
    while hi != 0 || lo != 0 {
        let mut k: u32 = 0;
        // 32 nibbles of the low half while the high half remains.
        while k < 32 && (lo != 0 || hi != 0) {
            let (q, r) = DivRem::div_rem(lo, sixteen);
            rev.append(r.try_into().unwrap());
            lo = q;
            k += 1;
        }
        if hi == 0 {
            break;
        }
        while k < 32 {
            rev.append(0);
            k += 1;
        }
        lo = hi;
        hi = 0;
    }
    let mut out: Array<u8> = array![];
    let mut sp = rev.span();
    while let Some(n) = sp.pop_back() {
        out.append(*n);
    }
    out
}

/// s p for p in G1 (s mod r): 4-bit windows from the top over the table
/// j p (0 < j < 16). For 0 < s < r every step is a proper doubling or a sum
/// of points k p and j p with k != +-j mod r, so the strict circuits
/// succeed; Some(None) for s = 0.
fn g1_smul_fast(p: G1, s: u256) -> Option<Option<G1>> {
    core::internal::revoke_ap_tracking();
    let nib = nibbles(s);
    if nib.len() == 0 {
        return Some(None);
    }
    let mut tab: Array<G1> = array![p, g1_d1(p)?];
    let mut j = 2;
    while j < 15 {
        tab.append(g1_d0a(*tab.at(j - 1), p)?);
        j += 1;
    }
    let mut sp = nib.span();
    let top: u32 = (*sp.pop_front().unwrap()).into();
    let mut acc = *tab.at(top - 1);
    while let Some(n) = sp.pop_front() {
        let n: u32 = (*n).into();
        acc = if n == 0 { g1_d4(acc)? } else { g1_d4a(acc, *tab.at(n - 1))? };
    }
    Some(Some(acc))
}

/// s p for p in G1 (or infinity), any 256-bit s.
fn g1_smul(p: Option<G1>, s: u256) -> Option<G1> {
    let pt = match p {
        Some(pt) => pt,
        None => { return None; },
    };
    let s = s % R;
    match g1_smul_fast(pt, s) {
        Some(r) => r,
        None => g1_mul(p, s),
    }
}

/// s q for q in G2 (s mod r) by GLS: psi(q) = [x]q, so with
/// s = d0 + d1 |x| + d2 |x|^2 + d3 |x|^3 (digits below |x| < 2^64),
/// s q = d0 q + d1 (-psi q) + d2 psi^2 q + d3 (-psi^3 q): one double-and-add
/// over the digits' bits with the 15 subset sums. None on an exceptional
/// step (then g2_mul decides); Some(None) for s = 0.
fn g2_smul_fast(q: G2, s: u256) -> Option<Option<G2>> {
    core::internal::revoke_ap_tracking();
    if s == 0 {
        return Some(None);
    }
    let xa: NonZero<u256> = 0xd201000000010000;
    let (s, d0) = DivRem::div_rem(s, xa);
    let (s, d1) = DivRem::div_rem(s, xa);
    let (d3, d2) = DivRem::div_rem(s, xa);
    let (mut d0, mut d1, mut d2, mut d3) = (d0.low, d1.low, d2.low, d3.low);
    let (q1, q2, q3) = g2_psis(q);
    let t3 = g2_d0a(q1, q)?;
    let mut tab: Array<G2> = array![q, q1, t3, q2, g2_d0a(q2, q)?, g2_d0a(q2, q1)?, g2_d0a(q2, t3)?, q3];
    let mut i = 0;
    while i < 7 {
        tab.append(g2_d0a(q3, *tab.at(i))?);
        i += 1;
    }
    // Bits b of the digits, least significant first: sum bit_b(d_i) 2^i.
    let two: NonZero<u128> = 2;
    let mut idx: Array<u32> = array![];
    while d0 != 0 || d1 != 0 || d2 != 0 || d3 != 0 {
        let (a0, b0) = DivRem::div_rem(d0, two);
        let (a1, b1) = DivRem::div_rem(d1, two);
        let (a2, b2) = DivRem::div_rem(d2, two);
        let (a3, b3) = DivRem::div_rem(d3, two);
        idx.append((b0 + 2 * b1 + 4 * b2 + 8 * b3).try_into().unwrap());
        d0 = a0;
        d1 = a1;
        d2 = a2;
        d3 = a3;
    }
    let mut sp = idx.span();
    let top = *sp.pop_back().unwrap();
    let mut acc = *tab.at(top - 1);
    while let Some(k) = sp.pop_back() {
        acc = if *k == 0 { g2_d1(acc)? } else { g2_d1a(acc, *tab.at(*k - 1))? };
    }
    Some(Some(acc))
}

/// s q for q in G2 (or infinity), any 256-bit s.
fn g2_smul(q: Option<G2>, s: u256) -> Option<G2> {
    let qq = match q {
        Some(qq) => qq,
        None => { return None; },
    };
    let s = s % R;
    match g2_smul_fast(qq, s) {
        Some(r) => r,
        None => g2_mul(q, s),
    }
}

// ---- pairing ----------------------------------------------------------------

/// Bits of |x| after the leading one.
fn x_bits() -> Span<u8> {
    array![1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].span()
}

/// The Miller loop over |x| of every pair (q, miller_prep(p)) at once, f
/// squared once per step (no conjugation for x < 0: it inverts every factor
/// alike, so "product == 1" is unchanged). For q of order r the loop never
/// meets t = +-q.
#[inline(never)]
fn miller(pairs: Span<(G2, G1)>) -> F12 {
    core::internal::revoke_ap_tracking();
    let mut f = f12_one();
    let mut ts: Array<G2> = array![];
    for pr in pairs {
        let (q, _) = *pr;
        ts.append(q);
    }
    for bit in x_bits() {
        let mut next: Array<G2> = array![];
        let mut i = 0;
        for pr in pairs {
            let (_, p) = *pr;
            let (f2, t2) = if i == 0 { miller_dbl_sq(f, *ts.at(i), p) } else { miller_dbl(f, *ts.at(i), p) };
            f = f2;
            next.append(t2);
            i += 1;
        }
        ts = next;
        if *bit == 1 {
            let mut next: Array<G2> = array![];
            let mut i = 0;
            for pr in pairs {
                let (q, p) = *pr;
                let (f3, t3) = miller_add(f, *ts.at(i), q, p);
                f = f3;
                next.append(t3);
                i += 1;
            }
            ts = next;
        }
    }
    f
}

/// r^(2^k) for r in the cyclotomic subgroup: one Granger-Scott squaring
/// for k = 1, else k compressed squarings (Karabina) and one
/// decompression, or k Granger-Scott squarings if that fails.
fn cyc_pow(r: F12, k: u32) -> F12 {
    core::internal::revoke_ap_tracking();
    if k == 1 {
        return cyc1(r);
    }
    let mut g = BoxTrait::new(K4V { g1: r.c2, g2: r.c4, g3: r.c1, g5: r.c5 });
    let mut j = k;
    while j >= 4 {
        g = ksq4(g);
        j -= 4;
    }
    while j > 0 {
        g = ksq1(g);
        j -= 1;
    }
    if let Some(v) = kdec(g) {
        return v;
    }
    let mut r = r;
    let mut j = k;
    while j > 0 {
        r = cyc1(r);
        j -= 1;
    }
    r
}

/// f^x for f in the cyclotomic subgroup (x < 0: conj is the inverse there):
/// cyclotomic squarings and multiplications along the bits of |x|.
#[inline(never)]
fn exp_x(f: F12) -> F12 {
    core::internal::revoke_ap_tracking();
    let mut r = f;
    for seg in xsegs() {
        let (k, a) = *seg;
        r = cyc_pow(r, k);
        if a {
            r = mul12(r, f);
        }
    }
    conj12(r)
}

/// f^(3 (p^12 - 1)/r).
#[inline(never)]
fn final_exp(f: F12) -> F12 {
    core::internal::revoke_ap_tracking();
    let f = easy(f);
    let fx = exp_x(f);
    let t3 = mul12(mul12(exp_x(fx), cyc1(conj12(fx))), f);
    let t2 = exp_x(t3);
    let t1 = mul12(exp_x(t2), conj12(t3));
    let t0 = mul12(exp_x(t1), mul12(cyc1(f), f));
    mul12(mul12(t0, frob12(t1)), mul12(frob12(frob12(t2)), frob12(frob12(frob12(t3)))))
}

// ---- KZG point evaluation (EIP-4844) ---------------------------------------

fn g1_gen() -> G1 {
    G1 { x: u384 { limb0: 0xf97a1aeffb3af00adb22c6bb, limb1: 0xa14e3a3f171bac586c55e83f, limb2: 0x4fa9ac0fc3688c4f9774b905, limb3: 0x17f1d3a73197d7942695638c }, y: u384 { limb0: 0xa2888ae40caa232946c5e7e1, limb1: 0xdb18cb2c04b3edd03cc744, limb2: 0x741d8ae4fcf5e095d5d00af6, limb3: 0x8b3f481e3aaa0f1a09e30ed } }
}

fn g2_gen() -> G2 {
    mk_g2(F2 { a: u384 { limb0: 0xa805bbefd48056c8c121bdb8, limb1: 0xb4510b647ae3d1770bac0326, limb2: 0x2dc51051c6e47ad4fa403b02, limb3: 0x24aa2b2f08f0a9126080527 }, b: u384 { limb0: 0x13945d57e5ac7d055d042b7e, limb1: 0xb5da61bbdc7f5049334cf112, limb2: 0x88274f65596bd0d09920b61a, limb3: 0x13e02b6052719f607dacd3a0 } }, F2 { a: u384 { limb0: 0x3baca289e193548608b82801, limb1: 0x6d429a695160d12c923ac9cc, limb2: 0xda2e351aadfd9baa8cbdd3a7, limb3: 0xce5d527727d6e118cc9cdc6 }, b: u384 { limb0: 0x5cec1da1aaa9075ff05f79be, limb1: 0x267492ab572e99ab3f370d27, limb2: 0x2bc28b99cb3e287e85a763af, limb3: 0x606c4a02ea734cc32acd2b0 } })
}

/// [tau]G2 of the Ethereum KZG ceremony (g2_monomial_1 of trusted_setup_4096).
fn tau_g2() -> G2 {
    mk_g2(F2 { a: u384 { limb0: 0x621000edc98edada20c1def2, limb1: 0xa36851477ba4c60b087041de, limb2: 0xb38608e23926c911cceceac9, limb3: 0x185cbfee53492714734429b7 }, b: u384 { limb0: 0xcb452d2afaaab24f3499f72, limb1: 0x1009a2ce615ac53d2914e587, limb2: 0x230af38926187075cbfbefa8, limb3: 0x15bfd7dd8cdeb128843bc287 } }, F2 { a: u384 { limb0: 0x5941f383ee689bfbbb832a99, limb1: 0xe82451a496a9c9794ce26d10, limb2: 0x99d1fca2131569490e28de18, limb3: 0x14353bdb96b626dd7d5ee85 }, b: u384 { limb0: 0x3d7ac9cd23048ef30d0a154f, limb1: 0xda5ed1ba9bfa07899495346f, limb2: 0xe0181b4bef79de09fc63671f, limb3: 0x1666c54b0a32529503432fca } })
}

const HALF_HI: u128 = 0xd0088f51cbff34d258dd3db21a5d66b;
const HALF_LO: u256 = 0xb23ba5c279c2895fb39869507b587b120f55ffff58a9ffffdcff7fffffffd555;
const POW125: u128 = 0x20000000000000000000000000000000;

fn g1_neg(p: Option<G1>) -> Option<G1> {
    match p {
        Some(p) => Some(G1 { x: p.x, y: fp_neg(p.y) }),
        None => None,
    }
}

fn g2_neg(q: Option<G2>) -> Option<G2> {
    match q {
        Some(q) => Some(mk_g2(q.x, f2_neg(q.y))),
        None => None,
    }
}

/// A compressed G1 point (48 bytes, ZCash format) at `off`, in G1: the
/// top three bits are the compression, infinity and sign flags.
fn read_compressed(input: @Bytes, off: u32, proved: bool) -> Option<Option<G1>> {
    let w0 = bytes::load(input, off.into());
    let w1 = bytes::load(input, (off + 32).into());
    let hi = w0.high;
    let lo = u256 { high: w0.low, low: w1.high };
    let compressed = hi / (POW125 * 4) == 1;
    let infinity = (hi / (POW125 * 2)) % 2 == 1;
    let largest = (hi / POW125) % 2 == 1;
    if !compressed || (largest && infinity) {
        return None;
    }
    let xh = hi % POW125;
    if infinity {
        return if xh == 0 && lo == 0 { Some(None) } else { None };
    }
    if xh > P_HI || (xh == P_HI && lo >= P_LO) {
        return None;
    }
    let x = to_u384(xh, lo);
    let (y, check) = fp_sqrt(g1_rhs(x));
    if check != zero() {
        return None;
    }
    let (yh, yl) = from_u384(y);
    let big = yh > HALF_HI || (yh == HALF_HI && yl > HALF_LO);
    let y = if big == largest { y } else { fp_neg(y) };
    let p = Some(G1 { x, y });
    if !g1_member(p, proved) {
        return None;
    }
    Some(p)
}

/// 0x0a: KZG point evaluation. Input: versioned_hash, z, y (32 bytes each),
/// commitment, proof (48 bytes each, compressed G1). Checks the versioned
/// hash (0x01 ++ sha256(commitment)[1..]), z, y < r, and
/// e(C - [y]G1, -G2) e(proof, [tau - z]G2) == 1. Returns
/// FIELD_ELEMENTS_PER_BLOB (4096) and the BLS modulus r; None otherwise.
pub fn kzg(input: @Bytes, proved: bool) -> Option<Bytes> {
    core::internal::revoke_ap_tracking();
    if input.len != 192 {
        return None;
    }
    let mut cb = bytes::builder();
    let mut i = 96;
    while i < 144 {
        bytes::push(ref cb, bytes::byte_at(input, i));
        i += 1;
    }
    let h = bytes::load(@super::precompile::sha256(@bytes::finish(cb)), 0);
    let mask: u256 = 0x00ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff;
    let versioned: u256 = (h & mask) | 0x0100000000000000000000000000000000000000000000000000000000000000;
    if bytes::load(input, 0) != versioned {
        return None;
    }
    let z = bytes::load(input, 32);
    let y = bytes::load(input, 64);
    if z >= R || y >= R {
        return None;
    }
    let c = read_compressed(input, 96, proved)?;
    let w = read_compressed(input, 144, proved)?;
    let pmy = g1_add(c, g1_neg(g1_smul(Some(g1_gen()), y)));
    let xmz = g2_add(Some(tau_g2()), g2_neg(g2_smul(Some(g2_gen()), z)));
    let mut pairs: Array<(G2, G1)> = array![];
    if let (Some(p), Some(q)) = (pmy, g2_neg(Some(g2_gen()))) {
        pairs.append((q, miller_prep(p)));
    }
    if let (Some(p), Some(q)) = (w, xmz) {
        pairs.append((q, miller_prep(p)));
    }
    if pairs.len() > 0 && final_exp(miller(pairs.span())).unbox() != f12_one().unbox() {
        return None;
    }
    let mut b = bytes::builder();
    bytes::push_chunk(ref b, 0);
    bytes::push_chunk(ref b, 4096);
    bytes::push_chunk(ref b, R.high);
    bytes::push_chunk(ref b, R.low);
    Some(bytes::finish(b))
}

// ---- map to curve (RFC 9380 simplified SWU) -------------------------------

fn sgn0(v: u384) -> bool {
    let (_, lo) = from_u384(v);
    lo % 2 == 1
}

fn sgn0_f2(v: F2) -> bool {
    sgn0(v.a) || (v.a == zero() && sgn0(v.b))
}

/// A square root of v in Fp2, if v is a square (any of the two).
fn f2_sqrt(v: F2) -> Option<F2> {
    if v.b == zero() {
        let (r, c) = fp_sqrt(v.a);
        if c == zero() {
            return Some(F2 { a: r, b: zero() });
        }
        let (r, c) = fp_sqrt(fp_neg(v.a));
        if c == zero() {
            return Some(F2 { a: zero(), b: r });
        }
        return None;
    }
    let (n, c) = fp_sqrt(f2_norm(v));
    if c != zero() {
        return None;
    }
    let (x0, c) = fp_sqrt(half_sum(v.a, n));
    if c == zero() && x0 != zero() {
        return Some(F2 { a: x0, b: f2_im(v.b, x0) });
    }
    let (x0, c) = fp_sqrt(half_sum(v.a, fp_neg(n)));
    if c == zero() && x0 != zero() {
        return Some(F2 { a: x0, b: f2_im(v.b, x0) });
    }
    None
}

/// u to G1: SWU onto the 11-isogenous curve, the isogeny, then h_eff.
#[inline(never)]
fn map_g1(u: u384) -> Option<G1> {
    core::internal::revoke_ap_tracking();
    let d = swu1_den(u);
    let x1 = if d == zero() { u384 { limb0: 0xbe8e2c4ff7d4816af76d2814, limb1: 0x310d5ce1d27d1aadf79a5d5c, limb2: 0x591ea140683bca0c62efb105, limb3: 0x123939a31626a32de772bc7a } } else { swu1_x1(d) };
    let (g1v, x2, g2v) = swu1_g(x1, u);
    let (y, c) = fp_sqrt(g1v);
    let (y2, _) = if c == zero() { (y, c) } else { fp_sqrt(g2v) };
    let (x, y) = if c == zero() { (x1, y) } else { (x2, y2) };
    let y = if sgn0(u) != sgn0(y) { fp_neg(y) } else { y };
    let (xd, yd) = iso1_den(x);
    if xd == zero() || yd == zero() {
        return None;
    }
    // h_eff = |x| + 1.
    let q = iso1(G1 { x, y });
    match g1_xmul(q) {
        Some(t) => g1_add(Some(t), Some(q)),
        None => g1_mul(Some(q), 0xd201000000010001),
    }
}

/// u to the twist: SWU onto the 3-isogenous curve, then the isogeny; None
/// when a denominator of the isogeny vanishes (the identity).
#[inline(never)]
fn map_iso2(u: F2) -> Option<G2> {
    core::internal::revoke_ap_tracking();
    let d = swu2_den(u);
    let x1 = if d == f2_zero() { F2 { a: u384 { limb0: 0x5edb81b4e3ac4f5c28f5bd27, limb1: 0x66f64ac7a265a9305e1a40da, limb2: 0x28e2deeebe8d5d97ca64b6d, limb3: 0x1a59d4b6bbf912a32d63b43 }, b: u384 { limb0: 0x94c17ae10efa11eb851e7336, limb1: 0x324df24a0f7ffa93045d3d6f, limb2: 0x3ba1230aa0bcc9f87d923077, limb3: 0x15103a07f641331bb298f5ed } } } else { swu2_x1(d) };
    let (g1v, x2, g2v) = swu2_g(x1, u);
    let (x, y) = match f2_sqrt(g1v) {
        Some(y) => (x1, y),
        None => (x2, f2_sqrt(g2v).unwrap()),
    };
    let y = if sgn0_f2(u) != sgn0_f2(y) { f2_neg(y) } else { y };
    let (xd, yd) = iso2_den(x);
    if xd == f2_zero() || yd == f2_zero() {
        return None;
    }
    Some(iso2(mk_g2(x, y)))
}

/// u to G2: map_iso2, then the Budroni-Pintore cofactor clearing h(psi)
/// (equal to multiplying by h_eff given the Frobenius relation of psi and
/// the order of the twist, BlsG2.lean `clearG2_heff`).
#[inline(never)]
fn map_g2(u: F2) -> Option<G2> {
    core::internal::revoke_ap_tracking();
    let q = match map_iso2(u) {
        Some(q) => Some(q),
        None => { return None; },
    };
    let t1 = g2_neg(g2_xmul_any(q));
    let t2 = psi_opt(q);
    let t3 = psi_opt(psi_opt(g2_add(q, q)));
    let t3 = g2_add(t3, g2_neg(t2));
    let t2 = g2_neg(g2_xmul_any(g2_add(t1, t2)));
    let t3 = g2_add(t3, t2);
    let t3 = g2_add(t3, g2_neg(t1));
    g2_add(t3, g2_neg(q))
}

/// u to G2 by RFC 9380's definition clear_cofactor(P) = h_eff P: map_iso2,
/// then g2_mul_wide by h_eff (the proved mode; BlsG2.lean `mapG2Heff_some`).
#[inline(never)]
fn map_g2_heff(u: F2) -> Option<G2> {
    core::internal::revoke_ap_tracking();
    let q = match map_iso2(u) {
        Some(q) => Some(q),
        None => { return None; },
    };
    g2_mul_wide(q, heff_limbs())
}

/// h_eff of RFC 9380 8.8.2 (BLS12381G2) in 256-bit limbs, most
/// significant first.
fn heff_limbs() -> Span<u256> {
    array![0xbc69f08f2ee75b3584c6a0ea91b3528, 0x88e2a8e9145ad7689986ff031508ffe1329c2f178731db956d82bf015d1212b0, 0x2ec0ec69d7477c1ae954cbc06689f6a359894c0adebbf6b4e8020005aaa95551].span()
}

/// s q, s = sum of limbs[i] 2^(256 (n - 1 - i)) (most significant limb
/// first): double-and-add over every bit of every limb, as g2_mul.
#[inline(never)]
fn g2_mul_wide(q: Option<G2>, limbs: Span<u256>) -> Option<G2> {
    core::internal::revoke_ap_tracking();
    let mut acc: Option<G2> = None;
    for l in limbs {
        let s = *l;
        let mut bit: u256 = 0x8000000000000000000000000000000000000000000000000000000000000000;
        while bit != 0 {
            acc = g2_add(acc, acc);
            if s & bit != 0 {
                acc = g2_add(acc, q);
            }
            bit /= 2;
        }
    }
    acc
}

/// [|x|]q for any q on the curve (or infinity): the chain, or g2_mul if
/// the chain meets an exceptional step.
fn g2_xmul_any(q: Option<G2>) -> Option<G2> {
    let qq = match q {
        Some(qq) => qq,
        None => { return None; },
    };
    match g2_xmul(qq) {
        Some(t) => Some(t),
        None => g2_mul(q, 0xd201000000010000),
    }
}

fn psi_opt(q: Option<G2>) -> Option<G2> {
    match q {
        Some(q) => Some(psi(q)),
        None => None,
    }
}

// ---- the precompiles --------------------------------------------------------

/// 0x10: MAP_FP_TO_G1, one field element (64 bytes) to a point in G1.
pub fn map_fp_to_g1(input: @Bytes) -> Option<Bytes> {
    if input.len != 64 {
        return None;
    }
    Some(encode_g1(map_g1(read_fp(input, 0)?)))
}

/// 0x11: MAP_FP2_TO_G2, an Fp2 element (c0, c1; 128 bytes) to a point in G2
/// (map_g2_heff if proved, else map_g2).
pub fn map_fp2_to_g2(input: @Bytes, proved: bool) -> Option<Bytes> {
    if input.len != 128 {
        return None;
    }
    let a = read_fp(input, 0)?;
    let b = read_fp(input, 64)?;
    let u = F2 { a, b };
    Some(encode_g2(if proved { map_g2_heff(u) } else { map_g2(u) }))
}

/// 0x0b: p + q for two points on G1's curve (no subgroup check).
pub fn g1add(input: @Bytes) -> Option<Bytes> {
    if input.len != 256 {
        return None;
    }
    let p = read_g1(input, 0)?;
    let q = read_g1(input, 128)?;
    Some(encode_g1(g1_add(p, q)))
}

/// 0x0d: p + q on G2's curve.
pub fn g2add(input: @Bytes) -> Option<Bytes> {
    if input.len != 512 {
        return None;
    }
    let p = read_g2(input, 0)?;
    let q = read_g2(input, 256)?;
    Some(encode_g2(g2_add(p, q)))
}

/// 0x0c: sum of s_i p_i over k >= 1 (point, scalar) pairs, points in G1.
pub fn g1msm(input: @Bytes, proved: bool) -> Option<Bytes> {
    core::internal::revoke_ap_tracking();
    let len: u32 = input.len;
    if len == 0 || len % 160 != 0 {
        return None;
    }
    let mut acc: Option<G1> = None;
    let mut off = 0;
    while off < len {
        let p = read_g1(input, off)?;
        if !g1_member(p, proved) {
            return None;
        }
        let s = bytes::load(input, (off + 128).into());
        acc = g1_add(acc, g1_smul(p, s));
        off += 160;
    }
    Some(encode_g1(acc))
}

/// 0x0e: sum of s_i q_i over k >= 1 pairs, points in G2.
pub fn g2msm(input: @Bytes, proved: bool) -> Option<Bytes> {
    core::internal::revoke_ap_tracking();
    let len: u32 = input.len;
    if len == 0 || len % 288 != 0 {
        return None;
    }
    let mut acc: Option<G2> = None;
    let mut off = 0;
    while off < len {
        let q = read_g2(input, off)?;
        if !g2_member(q, proved) {
            return None;
        }
        let s = bytes::load(input, (off + 256).into());
        acc = g2_add(acc, g2_smul(q, s));
        off += 288;
    }
    Some(encode_g2(acc))
}

/// 0x0f: 1 if the product of e(p_i, q_i) over k >= 1 pairs is 1, else 0.
pub fn pairing(input: @Bytes, proved: bool) -> Option<Bytes> {
    core::internal::revoke_ap_tracking();
    let len: u32 = input.len;
    if len == 0 || len % 384 != 0 {
        return None;
    }
    let mut pairs: Array<(G2, G1)> = array![];
    let mut off = 0;
    while off < len {
        let p = read_g1(input, off)?;
        let q = read_g2(input, off + 128)?;
        off += 384;
        if !g1_member(p, proved) || !g2_member(q, proved) {
            return None;
        }
        if let (Some(p), Some(q)) = (p, q) {
            pairs.append((q, miller_prep(p)));
        }
    }
    let one = pairs.len() == 0 || final_exp(miller(pairs.span())).unbox() == f12_one().unbox();
    let mut b = bytes::builder();
    bytes::push_chunk(ref b, 0);
    bytes::push_chunk(ref b, if one { 1 } else { 0 });
    Some(bytes::finish(b))
}
