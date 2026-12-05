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
struct F12 {
    c0: F2,
    c1: F2,
    c2: F2,
    c3: F2,
    c4: F2,
    c5: F2,
}

/// A point on the twist (affine).
#[derive(Copy, Drop, PartialEq)]
struct G2 {
    x: F2,
    y: F2,
}

fn f2_zero() -> F2 {
    F2 { a: zero(), b: zero() }
}

fn f12_one() -> F12 {
    let z = f2_zero();
    F12 { c0: F2 { a: one(), b: zero() }, c1: z, c2: z, c3: z, c4: z, c5: z }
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

#[inline(never)]
fn mul12(f: F12, g: F12) -> F12 {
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
    let g0 = circuit_mul(in0, in12);
    let g1 = circuit_mul(in1, in13);
    let g2 = circuit_add(in0, in1);
    let g3 = circuit_add(in12, in13);
    let g4 = circuit_mul(g2, g3);
    let g5 = circuit_sub(g0, g1);
    let g6 = circuit_sub(g4, g0);
    let g7 = circuit_sub(g6, g1);
    let g8 = circuit_mul(in0, in14);
    let g9 = circuit_mul(in1, in15);
    let g10 = circuit_add(in0, in1);
    let g11 = circuit_add(in14, in15);
    let g12 = circuit_mul(g10, g11);
    let g13 = circuit_sub(g8, g9);
    let g14 = circuit_sub(g12, g8);
    let g15 = circuit_sub(g14, g9);
    let g16 = circuit_mul(in0, in16);
    let g17 = circuit_mul(in1, in17);
    let g18 = circuit_add(in0, in1);
    let g19 = circuit_add(in16, in17);
    let g20 = circuit_mul(g18, g19);
    let g21 = circuit_sub(g16, g17);
    let g22 = circuit_sub(g20, g16);
    let g23 = circuit_sub(g22, g17);
    let g24 = circuit_mul(in0, in18);
    let g25 = circuit_mul(in1, in19);
    let g26 = circuit_add(in0, in1);
    let g27 = circuit_add(in18, in19);
    let g28 = circuit_mul(g26, g27);
    let g29 = circuit_sub(g24, g25);
    let g30 = circuit_sub(g28, g24);
    let g31 = circuit_sub(g30, g25);
    let g32 = circuit_mul(in0, in20);
    let g33 = circuit_mul(in1, in21);
    let g34 = circuit_add(in0, in1);
    let g35 = circuit_add(in20, in21);
    let g36 = circuit_mul(g34, g35);
    let g37 = circuit_sub(g32, g33);
    let g38 = circuit_sub(g36, g32);
    let g39 = circuit_sub(g38, g33);
    let g40 = circuit_mul(in0, in22);
    let g41 = circuit_mul(in1, in23);
    let g42 = circuit_add(in0, in1);
    let g43 = circuit_add(in22, in23);
    let g44 = circuit_mul(g42, g43);
    let g45 = circuit_sub(g40, g41);
    let g46 = circuit_sub(g44, g40);
    let g47 = circuit_sub(g46, g41);
    let g48 = circuit_mul(in2, in12);
    let g49 = circuit_mul(in3, in13);
    let g50 = circuit_add(in2, in3);
    let g51 = circuit_add(in12, in13);
    let g52 = circuit_mul(g50, g51);
    let g53 = circuit_sub(g48, g49);
    let g54 = circuit_sub(g52, g48);
    let g55 = circuit_sub(g54, g49);
    let g56 = circuit_add(g13, g53);
    let g57 = circuit_add(g15, g55);
    let g58 = circuit_mul(in2, in14);
    let g59 = circuit_mul(in3, in15);
    let g60 = circuit_add(in2, in3);
    let g61 = circuit_add(in14, in15);
    let g62 = circuit_mul(g60, g61);
    let g63 = circuit_sub(g58, g59);
    let g64 = circuit_sub(g62, g58);
    let g65 = circuit_sub(g64, g59);
    let g66 = circuit_add(g21, g63);
    let g67 = circuit_add(g23, g65);
    let g68 = circuit_mul(in2, in16);
    let g69 = circuit_mul(in3, in17);
    let g70 = circuit_add(in2, in3);
    let g71 = circuit_add(in16, in17);
    let g72 = circuit_mul(g70, g71);
    let g73 = circuit_sub(g68, g69);
    let g74 = circuit_sub(g72, g68);
    let g75 = circuit_sub(g74, g69);
    let g76 = circuit_add(g29, g73);
    let g77 = circuit_add(g31, g75);
    let g78 = circuit_mul(in2, in18);
    let g79 = circuit_mul(in3, in19);
    let g80 = circuit_add(in2, in3);
    let g81 = circuit_add(in18, in19);
    let g82 = circuit_mul(g80, g81);
    let g83 = circuit_sub(g78, g79);
    let g84 = circuit_sub(g82, g78);
    let g85 = circuit_sub(g84, g79);
    let g86 = circuit_add(g37, g83);
    let g87 = circuit_add(g39, g85);
    let g88 = circuit_mul(in2, in20);
    let g89 = circuit_mul(in3, in21);
    let g90 = circuit_add(in2, in3);
    let g91 = circuit_add(in20, in21);
    let g92 = circuit_mul(g90, g91);
    let g93 = circuit_sub(g88, g89);
    let g94 = circuit_sub(g92, g88);
    let g95 = circuit_sub(g94, g89);
    let g96 = circuit_add(g45, g93);
    let g97 = circuit_add(g47, g95);
    let g98 = circuit_mul(in2, in22);
    let g99 = circuit_mul(in3, in23);
    let g100 = circuit_add(in2, in3);
    let g101 = circuit_add(in22, in23);
    let g102 = circuit_mul(g100, g101);
    let g103 = circuit_sub(g98, g99);
    let g104 = circuit_sub(g102, g98);
    let g105 = circuit_sub(g104, g99);
    let g106 = circuit_mul(in4, in12);
    let g107 = circuit_mul(in5, in13);
    let g108 = circuit_add(in4, in5);
    let g109 = circuit_add(in12, in13);
    let g110 = circuit_mul(g108, g109);
    let g111 = circuit_sub(g106, g107);
    let g112 = circuit_sub(g110, g106);
    let g113 = circuit_sub(g112, g107);
    let g114 = circuit_add(g66, g111);
    let g115 = circuit_add(g67, g113);
    let g116 = circuit_mul(in4, in14);
    let g117 = circuit_mul(in5, in15);
    let g118 = circuit_add(in4, in5);
    let g119 = circuit_add(in14, in15);
    let g120 = circuit_mul(g118, g119);
    let g121 = circuit_sub(g116, g117);
    let g122 = circuit_sub(g120, g116);
    let g123 = circuit_sub(g122, g117);
    let g124 = circuit_add(g76, g121);
    let g125 = circuit_add(g77, g123);
    let g126 = circuit_mul(in4, in16);
    let g127 = circuit_mul(in5, in17);
    let g128 = circuit_add(in4, in5);
    let g129 = circuit_add(in16, in17);
    let g130 = circuit_mul(g128, g129);
    let g131 = circuit_sub(g126, g127);
    let g132 = circuit_sub(g130, g126);
    let g133 = circuit_sub(g132, g127);
    let g134 = circuit_add(g86, g131);
    let g135 = circuit_add(g87, g133);
    let g136 = circuit_mul(in4, in18);
    let g137 = circuit_mul(in5, in19);
    let g138 = circuit_add(in4, in5);
    let g139 = circuit_add(in18, in19);
    let g140 = circuit_mul(g138, g139);
    let g141 = circuit_sub(g136, g137);
    let g142 = circuit_sub(g140, g136);
    let g143 = circuit_sub(g142, g137);
    let g144 = circuit_add(g96, g141);
    let g145 = circuit_add(g97, g143);
    let g146 = circuit_mul(in4, in20);
    let g147 = circuit_mul(in5, in21);
    let g148 = circuit_add(in4, in5);
    let g149 = circuit_add(in20, in21);
    let g150 = circuit_mul(g148, g149);
    let g151 = circuit_sub(g146, g147);
    let g152 = circuit_sub(g150, g146);
    let g153 = circuit_sub(g152, g147);
    let g154 = circuit_add(g103, g151);
    let g155 = circuit_add(g105, g153);
    let g156 = circuit_mul(in4, in22);
    let g157 = circuit_mul(in5, in23);
    let g158 = circuit_add(in4, in5);
    let g159 = circuit_add(in22, in23);
    let g160 = circuit_mul(g158, g159);
    let g161 = circuit_sub(g156, g157);
    let g162 = circuit_sub(g160, g156);
    let g163 = circuit_sub(g162, g157);
    let g164 = circuit_mul(in6, in12);
    let g165 = circuit_mul(in7, in13);
    let g166 = circuit_add(in6, in7);
    let g167 = circuit_add(in12, in13);
    let g168 = circuit_mul(g166, g167);
    let g169 = circuit_sub(g164, g165);
    let g170 = circuit_sub(g168, g164);
    let g171 = circuit_sub(g170, g165);
    let g172 = circuit_add(g124, g169);
    let g173 = circuit_add(g125, g171);
    let g174 = circuit_mul(in6, in14);
    let g175 = circuit_mul(in7, in15);
    let g176 = circuit_add(in6, in7);
    let g177 = circuit_add(in14, in15);
    let g178 = circuit_mul(g176, g177);
    let g179 = circuit_sub(g174, g175);
    let g180 = circuit_sub(g178, g174);
    let g181 = circuit_sub(g180, g175);
    let g182 = circuit_add(g134, g179);
    let g183 = circuit_add(g135, g181);
    let g184 = circuit_mul(in6, in16);
    let g185 = circuit_mul(in7, in17);
    let g186 = circuit_add(in6, in7);
    let g187 = circuit_add(in16, in17);
    let g188 = circuit_mul(g186, g187);
    let g189 = circuit_sub(g184, g185);
    let g190 = circuit_sub(g188, g184);
    let g191 = circuit_sub(g190, g185);
    let g192 = circuit_add(g144, g189);
    let g193 = circuit_add(g145, g191);
    let g194 = circuit_mul(in6, in18);
    let g195 = circuit_mul(in7, in19);
    let g196 = circuit_add(in6, in7);
    let g197 = circuit_add(in18, in19);
    let g198 = circuit_mul(g196, g197);
    let g199 = circuit_sub(g194, g195);
    let g200 = circuit_sub(g198, g194);
    let g201 = circuit_sub(g200, g195);
    let g202 = circuit_add(g154, g199);
    let g203 = circuit_add(g155, g201);
    let g204 = circuit_mul(in6, in20);
    let g205 = circuit_mul(in7, in21);
    let g206 = circuit_add(in6, in7);
    let g207 = circuit_add(in20, in21);
    let g208 = circuit_mul(g206, g207);
    let g209 = circuit_sub(g204, g205);
    let g210 = circuit_sub(g208, g204);
    let g211 = circuit_sub(g210, g205);
    let g212 = circuit_add(g161, g209);
    let g213 = circuit_add(g163, g211);
    let g214 = circuit_mul(in6, in22);
    let g215 = circuit_mul(in7, in23);
    let g216 = circuit_add(in6, in7);
    let g217 = circuit_add(in22, in23);
    let g218 = circuit_mul(g216, g217);
    let g219 = circuit_sub(g214, g215);
    let g220 = circuit_sub(g218, g214);
    let g221 = circuit_sub(g220, g215);
    let g222 = circuit_mul(in8, in12);
    let g223 = circuit_mul(in9, in13);
    let g224 = circuit_add(in8, in9);
    let g225 = circuit_add(in12, in13);
    let g226 = circuit_mul(g224, g225);
    let g227 = circuit_sub(g222, g223);
    let g228 = circuit_sub(g226, g222);
    let g229 = circuit_sub(g228, g223);
    let g230 = circuit_add(g182, g227);
    let g231 = circuit_add(g183, g229);
    let g232 = circuit_mul(in8, in14);
    let g233 = circuit_mul(in9, in15);
    let g234 = circuit_add(in8, in9);
    let g235 = circuit_add(in14, in15);
    let g236 = circuit_mul(g234, g235);
    let g237 = circuit_sub(g232, g233);
    let g238 = circuit_sub(g236, g232);
    let g239 = circuit_sub(g238, g233);
    let g240 = circuit_add(g192, g237);
    let g241 = circuit_add(g193, g239);
    let g242 = circuit_mul(in8, in16);
    let g243 = circuit_mul(in9, in17);
    let g244 = circuit_add(in8, in9);
    let g245 = circuit_add(in16, in17);
    let g246 = circuit_mul(g244, g245);
    let g247 = circuit_sub(g242, g243);
    let g248 = circuit_sub(g246, g242);
    let g249 = circuit_sub(g248, g243);
    let g250 = circuit_add(g202, g247);
    let g251 = circuit_add(g203, g249);
    let g252 = circuit_mul(in8, in18);
    let g253 = circuit_mul(in9, in19);
    let g254 = circuit_add(in8, in9);
    let g255 = circuit_add(in18, in19);
    let g256 = circuit_mul(g254, g255);
    let g257 = circuit_sub(g252, g253);
    let g258 = circuit_sub(g256, g252);
    let g259 = circuit_sub(g258, g253);
    let g260 = circuit_add(g212, g257);
    let g261 = circuit_add(g213, g259);
    let g262 = circuit_mul(in8, in20);
    let g263 = circuit_mul(in9, in21);
    let g264 = circuit_add(in8, in9);
    let g265 = circuit_add(in20, in21);
    let g266 = circuit_mul(g264, g265);
    let g267 = circuit_sub(g262, g263);
    let g268 = circuit_sub(g266, g262);
    let g269 = circuit_sub(g268, g263);
    let g270 = circuit_add(g219, g267);
    let g271 = circuit_add(g221, g269);
    let g272 = circuit_mul(in8, in22);
    let g273 = circuit_mul(in9, in23);
    let g274 = circuit_add(in8, in9);
    let g275 = circuit_add(in22, in23);
    let g276 = circuit_mul(g274, g275);
    let g277 = circuit_sub(g272, g273);
    let g278 = circuit_sub(g276, g272);
    let g279 = circuit_sub(g278, g273);
    let g280 = circuit_mul(in10, in12);
    let g281 = circuit_mul(in11, in13);
    let g282 = circuit_add(in10, in11);
    let g283 = circuit_add(in12, in13);
    let g284 = circuit_mul(g282, g283);
    let g285 = circuit_sub(g280, g281);
    let g286 = circuit_sub(g284, g280);
    let g287 = circuit_sub(g286, g281);
    let g288 = circuit_add(g240, g285);
    let g289 = circuit_add(g241, g287);
    let g290 = circuit_mul(in10, in14);
    let g291 = circuit_mul(in11, in15);
    let g292 = circuit_add(in10, in11);
    let g293 = circuit_add(in14, in15);
    let g294 = circuit_mul(g292, g293);
    let g295 = circuit_sub(g290, g291);
    let g296 = circuit_sub(g294, g290);
    let g297 = circuit_sub(g296, g291);
    let g298 = circuit_add(g250, g295);
    let g299 = circuit_add(g251, g297);
    let g300 = circuit_mul(in10, in16);
    let g301 = circuit_mul(in11, in17);
    let g302 = circuit_add(in10, in11);
    let g303 = circuit_add(in16, in17);
    let g304 = circuit_mul(g302, g303);
    let g305 = circuit_sub(g300, g301);
    let g306 = circuit_sub(g304, g300);
    let g307 = circuit_sub(g306, g301);
    let g308 = circuit_add(g260, g305);
    let g309 = circuit_add(g261, g307);
    let g310 = circuit_mul(in10, in18);
    let g311 = circuit_mul(in11, in19);
    let g312 = circuit_add(in10, in11);
    let g313 = circuit_add(in18, in19);
    let g314 = circuit_mul(g312, g313);
    let g315 = circuit_sub(g310, g311);
    let g316 = circuit_sub(g314, g310);
    let g317 = circuit_sub(g316, g311);
    let g318 = circuit_add(g270, g315);
    let g319 = circuit_add(g271, g317);
    let g320 = circuit_mul(in10, in20);
    let g321 = circuit_mul(in11, in21);
    let g322 = circuit_add(in10, in11);
    let g323 = circuit_add(in20, in21);
    let g324 = circuit_mul(g322, g323);
    let g325 = circuit_sub(g320, g321);
    let g326 = circuit_sub(g324, g320);
    let g327 = circuit_sub(g326, g321);
    let g328 = circuit_add(g277, g325);
    let g329 = circuit_add(g279, g327);
    let g330 = circuit_mul(in10, in22);
    let g331 = circuit_mul(in11, in23);
    let g332 = circuit_add(in10, in11);
    let g333 = circuit_add(in22, in23);
    let g334 = circuit_mul(g332, g333);
    let g335 = circuit_sub(g330, g331);
    let g336 = circuit_sub(g334, g330);
    let g337 = circuit_sub(g336, g331);
    let g338 = circuit_sub(g298, g299);
    let g339 = circuit_add(g298, g299);
    let g340 = circuit_add(g5, g338);
    let g341 = circuit_add(g7, g339);
    let g342 = circuit_sub(g308, g309);
    let g343 = circuit_add(g308, g309);
    let g344 = circuit_add(g56, g342);
    let g345 = circuit_add(g57, g343);
    let g346 = circuit_sub(g318, g319);
    let g347 = circuit_add(g318, g319);
    let g348 = circuit_add(g114, g346);
    let g349 = circuit_add(g115, g347);
    let g350 = circuit_sub(g328, g329);
    let g351 = circuit_add(g328, g329);
    let g352 = circuit_add(g172, g350);
    let g353 = circuit_add(g173, g351);
    let g354 = circuit_sub(g335, g337);
    let g355 = circuit_add(g335, g337);
    let g356 = circuit_add(g230, g354);
    let g357 = circuit_add(g231, g355);
    let outputs = (g340, g341, g344, g345, g348, g349, g352, g353, g356, g357, g288, g289)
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
    let o0 = outputs.get_output(g340);
    let o1 = outputs.get_output(g341);
    let o2 = outputs.get_output(g344);
    let o3 = outputs.get_output(g345);
    let o4 = outputs.get_output(g348);
    let o5 = outputs.get_output(g349);
    let o6 = outputs.get_output(g352);
    let o7 = outputs.get_output(g353);
    let o8 = outputs.get_output(g356);
    let o9 = outputs.get_output(g357);
    let o10 = outputs.get_output(g288);
    let o11 = outputs.get_output(g289);
    F12 { c0: F2 { a: o0, b: o1 }, c1: F2 { a: o2, b: o3 }, c2: F2 { a: o4, b: o5 }, c3: F2 { a: o6, b: o7 }, c4: F2 { a: o8, b: o9 }, c5: F2 { a: o10, b: o11 } }
}
#[inline(never)]
fn sq12(f: F12) -> F12 {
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
    let g0 = circuit_mul(in0, in1);
    let g1 = circuit_add(in0, in1);
    let g2 = circuit_sub(in0, in1);
    let g3 = circuit_mul(g1, g2);
    let g4 = circuit_add(g0, g0);
    let g5 = circuit_mul(in0, in2);
    let g6 = circuit_mul(in1, in3);
    let g7 = circuit_add(in0, in1);
    let g8 = circuit_add(in2, in3);
    let g9 = circuit_mul(g7, g8);
    let g10 = circuit_sub(g5, g6);
    let g11 = circuit_sub(g9, g5);
    let g12 = circuit_sub(g11, g6);
    let g13 = circuit_add(g10, g10);
    let g14 = circuit_add(g12, g12);
    let g15 = circuit_mul(in0, in4);
    let g16 = circuit_mul(in1, in5);
    let g17 = circuit_add(in0, in1);
    let g18 = circuit_add(in4, in5);
    let g19 = circuit_mul(g17, g18);
    let g20 = circuit_sub(g15, g16);
    let g21 = circuit_sub(g19, g15);
    let g22 = circuit_sub(g21, g16);
    let g23 = circuit_add(g20, g20);
    let g24 = circuit_add(g22, g22);
    let g25 = circuit_mul(in0, in6);
    let g26 = circuit_mul(in1, in7);
    let g27 = circuit_add(in0, in1);
    let g28 = circuit_add(in6, in7);
    let g29 = circuit_mul(g27, g28);
    let g30 = circuit_sub(g25, g26);
    let g31 = circuit_sub(g29, g25);
    let g32 = circuit_sub(g31, g26);
    let g33 = circuit_add(g30, g30);
    let g34 = circuit_add(g32, g32);
    let g35 = circuit_mul(in0, in8);
    let g36 = circuit_mul(in1, in9);
    let g37 = circuit_add(in0, in1);
    let g38 = circuit_add(in8, in9);
    let g39 = circuit_mul(g37, g38);
    let g40 = circuit_sub(g35, g36);
    let g41 = circuit_sub(g39, g35);
    let g42 = circuit_sub(g41, g36);
    let g43 = circuit_add(g40, g40);
    let g44 = circuit_add(g42, g42);
    let g45 = circuit_mul(in0, in10);
    let g46 = circuit_mul(in1, in11);
    let g47 = circuit_add(in0, in1);
    let g48 = circuit_add(in10, in11);
    let g49 = circuit_mul(g47, g48);
    let g50 = circuit_sub(g45, g46);
    let g51 = circuit_sub(g49, g45);
    let g52 = circuit_sub(g51, g46);
    let g53 = circuit_add(g50, g50);
    let g54 = circuit_add(g52, g52);
    let g55 = circuit_mul(in2, in3);
    let g56 = circuit_add(in2, in3);
    let g57 = circuit_sub(in2, in3);
    let g58 = circuit_mul(g56, g57);
    let g59 = circuit_add(g55, g55);
    let g60 = circuit_add(g23, g58);
    let g61 = circuit_add(g24, g59);
    let g62 = circuit_mul(in2, in4);
    let g63 = circuit_mul(in3, in5);
    let g64 = circuit_add(in2, in3);
    let g65 = circuit_add(in4, in5);
    let g66 = circuit_mul(g64, g65);
    let g67 = circuit_sub(g62, g63);
    let g68 = circuit_sub(g66, g62);
    let g69 = circuit_sub(g68, g63);
    let g70 = circuit_add(g67, g67);
    let g71 = circuit_add(g69, g69);
    let g72 = circuit_add(g33, g70);
    let g73 = circuit_add(g34, g71);
    let g74 = circuit_mul(in2, in6);
    let g75 = circuit_mul(in3, in7);
    let g76 = circuit_add(in2, in3);
    let g77 = circuit_add(in6, in7);
    let g78 = circuit_mul(g76, g77);
    let g79 = circuit_sub(g74, g75);
    let g80 = circuit_sub(g78, g74);
    let g81 = circuit_sub(g80, g75);
    let g82 = circuit_add(g79, g79);
    let g83 = circuit_add(g81, g81);
    let g84 = circuit_add(g43, g82);
    let g85 = circuit_add(g44, g83);
    let g86 = circuit_mul(in2, in8);
    let g87 = circuit_mul(in3, in9);
    let g88 = circuit_add(in2, in3);
    let g89 = circuit_add(in8, in9);
    let g90 = circuit_mul(g88, g89);
    let g91 = circuit_sub(g86, g87);
    let g92 = circuit_sub(g90, g86);
    let g93 = circuit_sub(g92, g87);
    let g94 = circuit_add(g91, g91);
    let g95 = circuit_add(g93, g93);
    let g96 = circuit_add(g53, g94);
    let g97 = circuit_add(g54, g95);
    let g98 = circuit_mul(in2, in10);
    let g99 = circuit_mul(in3, in11);
    let g100 = circuit_add(in2, in3);
    let g101 = circuit_add(in10, in11);
    let g102 = circuit_mul(g100, g101);
    let g103 = circuit_sub(g98, g99);
    let g104 = circuit_sub(g102, g98);
    let g105 = circuit_sub(g104, g99);
    let g106 = circuit_add(g103, g103);
    let g107 = circuit_add(g105, g105);
    let g108 = circuit_mul(in4, in5);
    let g109 = circuit_add(in4, in5);
    let g110 = circuit_sub(in4, in5);
    let g111 = circuit_mul(g109, g110);
    let g112 = circuit_add(g108, g108);
    let g113 = circuit_add(g84, g111);
    let g114 = circuit_add(g85, g112);
    let g115 = circuit_mul(in4, in6);
    let g116 = circuit_mul(in5, in7);
    let g117 = circuit_add(in4, in5);
    let g118 = circuit_add(in6, in7);
    let g119 = circuit_mul(g117, g118);
    let g120 = circuit_sub(g115, g116);
    let g121 = circuit_sub(g119, g115);
    let g122 = circuit_sub(g121, g116);
    let g123 = circuit_add(g120, g120);
    let g124 = circuit_add(g122, g122);
    let g125 = circuit_add(g96, g123);
    let g126 = circuit_add(g97, g124);
    let g127 = circuit_mul(in4, in8);
    let g128 = circuit_mul(in5, in9);
    let g129 = circuit_add(in4, in5);
    let g130 = circuit_add(in8, in9);
    let g131 = circuit_mul(g129, g130);
    let g132 = circuit_sub(g127, g128);
    let g133 = circuit_sub(g131, g127);
    let g134 = circuit_sub(g133, g128);
    let g135 = circuit_add(g132, g132);
    let g136 = circuit_add(g134, g134);
    let g137 = circuit_add(g106, g135);
    let g138 = circuit_add(g107, g136);
    let g139 = circuit_mul(in4, in10);
    let g140 = circuit_mul(in5, in11);
    let g141 = circuit_add(in4, in5);
    let g142 = circuit_add(in10, in11);
    let g143 = circuit_mul(g141, g142);
    let g144 = circuit_sub(g139, g140);
    let g145 = circuit_sub(g143, g139);
    let g146 = circuit_sub(g145, g140);
    let g147 = circuit_add(g144, g144);
    let g148 = circuit_add(g146, g146);
    let g149 = circuit_mul(in6, in7);
    let g150 = circuit_add(in6, in7);
    let g151 = circuit_sub(in6, in7);
    let g152 = circuit_mul(g150, g151);
    let g153 = circuit_add(g149, g149);
    let g154 = circuit_add(g137, g152);
    let g155 = circuit_add(g138, g153);
    let g156 = circuit_mul(in6, in8);
    let g157 = circuit_mul(in7, in9);
    let g158 = circuit_add(in6, in7);
    let g159 = circuit_add(in8, in9);
    let g160 = circuit_mul(g158, g159);
    let g161 = circuit_sub(g156, g157);
    let g162 = circuit_sub(g160, g156);
    let g163 = circuit_sub(g162, g157);
    let g164 = circuit_add(g161, g161);
    let g165 = circuit_add(g163, g163);
    let g166 = circuit_add(g147, g164);
    let g167 = circuit_add(g148, g165);
    let g168 = circuit_mul(in6, in10);
    let g169 = circuit_mul(in7, in11);
    let g170 = circuit_add(in6, in7);
    let g171 = circuit_add(in10, in11);
    let g172 = circuit_mul(g170, g171);
    let g173 = circuit_sub(g168, g169);
    let g174 = circuit_sub(g172, g168);
    let g175 = circuit_sub(g174, g169);
    let g176 = circuit_add(g173, g173);
    let g177 = circuit_add(g175, g175);
    let g178 = circuit_mul(in8, in9);
    let g179 = circuit_add(in8, in9);
    let g180 = circuit_sub(in8, in9);
    let g181 = circuit_mul(g179, g180);
    let g182 = circuit_add(g178, g178);
    let g183 = circuit_add(g176, g181);
    let g184 = circuit_add(g177, g182);
    let g185 = circuit_mul(in8, in10);
    let g186 = circuit_mul(in9, in11);
    let g187 = circuit_add(in8, in9);
    let g188 = circuit_add(in10, in11);
    let g189 = circuit_mul(g187, g188);
    let g190 = circuit_sub(g185, g186);
    let g191 = circuit_sub(g189, g185);
    let g192 = circuit_sub(g191, g186);
    let g193 = circuit_add(g190, g190);
    let g194 = circuit_add(g192, g192);
    let g195 = circuit_mul(in10, in11);
    let g196 = circuit_add(in10, in11);
    let g197 = circuit_sub(in10, in11);
    let g198 = circuit_mul(g196, g197);
    let g199 = circuit_add(g195, g195);
    let g200 = circuit_sub(g154, g155);
    let g201 = circuit_add(g154, g155);
    let g202 = circuit_add(g3, g200);
    let g203 = circuit_add(g4, g201);
    let g204 = circuit_sub(g166, g167);
    let g205 = circuit_add(g166, g167);
    let g206 = circuit_add(g13, g204);
    let g207 = circuit_add(g14, g205);
    let g208 = circuit_sub(g183, g184);
    let g209 = circuit_add(g183, g184);
    let g210 = circuit_add(g60, g208);
    let g211 = circuit_add(g61, g209);
    let g212 = circuit_sub(g193, g194);
    let g213 = circuit_add(g193, g194);
    let g214 = circuit_add(g72, g212);
    let g215 = circuit_add(g73, g213);
    let g216 = circuit_sub(g198, g199);
    let g217 = circuit_add(g198, g199);
    let g218 = circuit_add(g113, g216);
    let g219 = circuit_add(g114, g217);
    let outputs = (g202, g203, g206, g207, g210, g211, g214, g215, g218, g219, g125, g126)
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
    let o0 = outputs.get_output(g202);
    let o1 = outputs.get_output(g203);
    let o2 = outputs.get_output(g206);
    let o3 = outputs.get_output(g207);
    let o4 = outputs.get_output(g210);
    let o5 = outputs.get_output(g211);
    let o6 = outputs.get_output(g214);
    let o7 = outputs.get_output(g215);
    let o8 = outputs.get_output(g218);
    let o9 = outputs.get_output(g219);
    let o10 = outputs.get_output(g125);
    let o11 = outputs.get_output(g126);
    F12 { c0: F2 { a: o0, b: o1 }, c1: F2 { a: o2, b: o3 }, c2: F2 { a: o4, b: o5 }, c3: F2 { a: o6, b: o7 }, c4: F2 { a: o8, b: o9 }, c5: F2 { a: o10, b: o11 } }
}
#[inline(never)]
fn frob12(f: F12) -> F12 {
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
    let g0 = circuit_sub(in12, in1);
    let g1 = circuit_sub(in12, in3);
    let g2 = circuit_mul(in2, in13);
    let g3 = circuit_mul(g1, in14);
    let g4 = circuit_add(in2, g1);
    let g5 = circuit_add(in13, in14);
    let g6 = circuit_mul(g4, g5);
    let g7 = circuit_sub(g2, g3);
    let g8 = circuit_sub(g6, g2);
    let g9 = circuit_sub(g8, g3);
    let g10 = circuit_sub(in12, in5);
    let g11 = circuit_mul(in4, in12);
    let g12 = circuit_mul(g10, in15);
    let g13 = circuit_add(in4, g10);
    let g14 = circuit_add(in12, in15);
    let g15 = circuit_mul(g13, g14);
    let g16 = circuit_sub(g11, g12);
    let g17 = circuit_sub(g15, g11);
    let g18 = circuit_sub(g17, g12);
    let g19 = circuit_sub(in12, in7);
    let g20 = circuit_mul(in6, in16);
    let g21 = circuit_mul(g19, in16);
    let g22 = circuit_add(in6, g19);
    let g23 = circuit_add(in16, in16);
    let g24 = circuit_mul(g22, g23);
    let g25 = circuit_sub(g20, g21);
    let g26 = circuit_sub(g24, g20);
    let g27 = circuit_sub(g26, g21);
    let g28 = circuit_sub(in12, in9);
    let g29 = circuit_mul(in8, in17);
    let g30 = circuit_mul(g28, in12);
    let g31 = circuit_add(in8, g28);
    let g32 = circuit_add(in17, in12);
    let g33 = circuit_mul(g31, g32);
    let g34 = circuit_sub(g29, g30);
    let g35 = circuit_sub(g33, g29);
    let g36 = circuit_sub(g35, g30);
    let g37 = circuit_sub(in12, in11);
    let g38 = circuit_mul(in10, in18);
    let g39 = circuit_mul(g37, in19);
    let g40 = circuit_add(in10, g37);
    let g41 = circuit_add(in18, in19);
    let g42 = circuit_mul(g40, g41);
    let g43 = circuit_sub(g38, g39);
    let g44 = circuit_sub(g42, g38);
    let g45 = circuit_sub(g44, g39);
    let outputs = (in0, g0, g7, g9, g16, g18, g25, g27, g34, g36, g43, g45)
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
    let o2 = outputs.get_output(g7);
    let o3 = outputs.get_output(g9);
    let o4 = outputs.get_output(g16);
    let o5 = outputs.get_output(g18);
    let o6 = outputs.get_output(g25);
    let o7 = outputs.get_output(g27);
    let o8 = outputs.get_output(g34);
    let o9 = outputs.get_output(g36);
    let o10 = outputs.get_output(g43);
    let o11 = outputs.get_output(g45);
    F12 { c0: F2 { a: o0, b: o1 }, c1: F2 { a: o2, b: o3 }, c2: F2 { a: o4, b: o5 }, c3: F2 { a: o6, b: o7 }, c4: F2 { a: o8, b: o9 }, c5: F2 { a: o10, b: o11 } }
}
#[inline(never)]
fn conj12(f: F12) -> F12 {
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
    F12 { c0: F2 { a: o0, b: o1 }, c1: F2 { a: o2, b: o3 }, c2: F2 { a: o4, b: o5 }, c3: F2 { a: o6, b: o7 }, c4: F2 { a: o8, b: o9 }, c5: F2 { a: o10, b: o11 } }
}
#[inline(never)]
fn easy(f: F12) -> F12 {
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
    let g14 = circuit_add(in0, in1);
    let g15 = circuit_add(in0, in1);
    let g16 = circuit_mul(g14, g15);
    let g17 = circuit_sub(g12, g13);
    let g18 = circuit_sub(g16, g12);
    let g19 = circuit_sub(g18, g13);
    let g20 = circuit_mul(in0, g6);
    let g21 = circuit_mul(in1, g7);
    let g22 = circuit_add(in0, in1);
    let g23 = circuit_add(g6, g7);
    let g24 = circuit_mul(g22, g23);
    let g25 = circuit_sub(g20, g21);
    let g26 = circuit_sub(g24, g20);
    let g27 = circuit_sub(g26, g21);
    let g28 = circuit_mul(in0, in4);
    let g29 = circuit_mul(in1, in5);
    let g30 = circuit_add(in0, in1);
    let g31 = circuit_add(in4, in5);
    let g32 = circuit_mul(g30, g31);
    let g33 = circuit_sub(g28, g29);
    let g34 = circuit_sub(g32, g28);
    let g35 = circuit_sub(g34, g29);
    let g36 = circuit_mul(in0, g8);
    let g37 = circuit_mul(in1, g9);
    let g38 = circuit_add(in0, in1);
    let g39 = circuit_add(g8, g9);
    let g40 = circuit_mul(g38, g39);
    let g41 = circuit_sub(g36, g37);
    let g42 = circuit_sub(g40, g36);
    let g43 = circuit_sub(g42, g37);
    let g44 = circuit_mul(in0, in8);
    let g45 = circuit_mul(in1, in9);
    let g46 = circuit_add(in0, in1);
    let g47 = circuit_add(in8, in9);
    let g48 = circuit_mul(g46, g47);
    let g49 = circuit_sub(g44, g45);
    let g50 = circuit_sub(g48, g44);
    let g51 = circuit_sub(g50, g45);
    let g52 = circuit_mul(in0, g10);
    let g53 = circuit_mul(in1, g11);
    let g54 = circuit_add(in0, in1);
    let g55 = circuit_add(g10, g11);
    let g56 = circuit_mul(g54, g55);
    let g57 = circuit_sub(g52, g53);
    let g58 = circuit_sub(g56, g52);
    let g59 = circuit_sub(g58, g53);
    let g60 = circuit_mul(in2, in0);
    let g61 = circuit_mul(in3, in1);
    let g62 = circuit_add(in2, in3);
    let g63 = circuit_add(in0, in1);
    let g64 = circuit_mul(g62, g63);
    let g65 = circuit_sub(g60, g61);
    let g66 = circuit_sub(g64, g60);
    let g67 = circuit_sub(g66, g61);
    let g68 = circuit_add(g25, g65);
    let g69 = circuit_add(g27, g67);
    let g70 = circuit_mul(in2, g6);
    let g71 = circuit_mul(in3, g7);
    let g72 = circuit_add(in2, in3);
    let g73 = circuit_add(g6, g7);
    let g74 = circuit_mul(g72, g73);
    let g75 = circuit_sub(g70, g71);
    let g76 = circuit_sub(g74, g70);
    let g77 = circuit_sub(g76, g71);
    let g78 = circuit_add(g33, g75);
    let g79 = circuit_add(g35, g77);
    let g80 = circuit_mul(in2, in4);
    let g81 = circuit_mul(in3, in5);
    let g82 = circuit_add(in2, in3);
    let g83 = circuit_add(in4, in5);
    let g84 = circuit_mul(g82, g83);
    let g85 = circuit_sub(g80, g81);
    let g86 = circuit_sub(g84, g80);
    let g87 = circuit_sub(g86, g81);
    let g88 = circuit_add(g41, g85);
    let g89 = circuit_add(g43, g87);
    let g90 = circuit_mul(in2, g8);
    let g91 = circuit_mul(in3, g9);
    let g92 = circuit_add(in2, in3);
    let g93 = circuit_add(g8, g9);
    let g94 = circuit_mul(g92, g93);
    let g95 = circuit_sub(g90, g91);
    let g96 = circuit_sub(g94, g90);
    let g97 = circuit_sub(g96, g91);
    let g98 = circuit_add(g49, g95);
    let g99 = circuit_add(g51, g97);
    let g100 = circuit_mul(in2, in8);
    let g101 = circuit_mul(in3, in9);
    let g102 = circuit_add(in2, in3);
    let g103 = circuit_add(in8, in9);
    let g104 = circuit_mul(g102, g103);
    let g105 = circuit_sub(g100, g101);
    let g106 = circuit_sub(g104, g100);
    let g107 = circuit_sub(g106, g101);
    let g108 = circuit_add(g57, g105);
    let g109 = circuit_add(g59, g107);
    let g110 = circuit_mul(in2, g10);
    let g111 = circuit_mul(in3, g11);
    let g112 = circuit_add(in2, in3);
    let g113 = circuit_add(g10, g11);
    let g114 = circuit_mul(g112, g113);
    let g115 = circuit_sub(g110, g111);
    let g116 = circuit_sub(g114, g110);
    let g117 = circuit_sub(g116, g111);
    let g118 = circuit_mul(in4, in0);
    let g119 = circuit_mul(in5, in1);
    let g120 = circuit_add(in4, in5);
    let g121 = circuit_add(in0, in1);
    let g122 = circuit_mul(g120, g121);
    let g123 = circuit_sub(g118, g119);
    let g124 = circuit_sub(g122, g118);
    let g125 = circuit_sub(g124, g119);
    let g126 = circuit_add(g78, g123);
    let g127 = circuit_add(g79, g125);
    let g128 = circuit_mul(in4, g6);
    let g129 = circuit_mul(in5, g7);
    let g130 = circuit_add(in4, in5);
    let g131 = circuit_add(g6, g7);
    let g132 = circuit_mul(g130, g131);
    let g133 = circuit_sub(g128, g129);
    let g134 = circuit_sub(g132, g128);
    let g135 = circuit_sub(g134, g129);
    let g136 = circuit_add(g88, g133);
    let g137 = circuit_add(g89, g135);
    let g138 = circuit_mul(in4, in4);
    let g139 = circuit_mul(in5, in5);
    let g140 = circuit_add(in4, in5);
    let g141 = circuit_add(in4, in5);
    let g142 = circuit_mul(g140, g141);
    let g143 = circuit_sub(g138, g139);
    let g144 = circuit_sub(g142, g138);
    let g145 = circuit_sub(g144, g139);
    let g146 = circuit_add(g98, g143);
    let g147 = circuit_add(g99, g145);
    let g148 = circuit_mul(in4, g8);
    let g149 = circuit_mul(in5, g9);
    let g150 = circuit_add(in4, in5);
    let g151 = circuit_add(g8, g9);
    let g152 = circuit_mul(g150, g151);
    let g153 = circuit_sub(g148, g149);
    let g154 = circuit_sub(g152, g148);
    let g155 = circuit_sub(g154, g149);
    let g156 = circuit_add(g108, g153);
    let g157 = circuit_add(g109, g155);
    let g158 = circuit_mul(in4, in8);
    let g159 = circuit_mul(in5, in9);
    let g160 = circuit_add(in4, in5);
    let g161 = circuit_add(in8, in9);
    let g162 = circuit_mul(g160, g161);
    let g163 = circuit_sub(g158, g159);
    let g164 = circuit_sub(g162, g158);
    let g165 = circuit_sub(g164, g159);
    let g166 = circuit_add(g115, g163);
    let g167 = circuit_add(g117, g165);
    let g168 = circuit_mul(in4, g10);
    let g169 = circuit_mul(in5, g11);
    let g170 = circuit_add(in4, in5);
    let g171 = circuit_add(g10, g11);
    let g172 = circuit_mul(g170, g171);
    let g173 = circuit_sub(g168, g169);
    let g174 = circuit_sub(g172, g168);
    let g175 = circuit_sub(g174, g169);
    let g176 = circuit_mul(in6, in0);
    let g177 = circuit_mul(in7, in1);
    let g178 = circuit_add(in6, in7);
    let g179 = circuit_add(in0, in1);
    let g180 = circuit_mul(g178, g179);
    let g181 = circuit_sub(g176, g177);
    let g182 = circuit_sub(g180, g176);
    let g183 = circuit_sub(g182, g177);
    let g184 = circuit_add(g136, g181);
    let g185 = circuit_add(g137, g183);
    let g186 = circuit_mul(in6, g6);
    let g187 = circuit_mul(in7, g7);
    let g188 = circuit_add(in6, in7);
    let g189 = circuit_add(g6, g7);
    let g190 = circuit_mul(g188, g189);
    let g191 = circuit_sub(g186, g187);
    let g192 = circuit_sub(g190, g186);
    let g193 = circuit_sub(g192, g187);
    let g194 = circuit_add(g146, g191);
    let g195 = circuit_add(g147, g193);
    let g196 = circuit_mul(in6, in4);
    let g197 = circuit_mul(in7, in5);
    let g198 = circuit_add(in6, in7);
    let g199 = circuit_add(in4, in5);
    let g200 = circuit_mul(g198, g199);
    let g201 = circuit_sub(g196, g197);
    let g202 = circuit_sub(g200, g196);
    let g203 = circuit_sub(g202, g197);
    let g204 = circuit_add(g156, g201);
    let g205 = circuit_add(g157, g203);
    let g206 = circuit_mul(in6, g8);
    let g207 = circuit_mul(in7, g9);
    let g208 = circuit_add(in6, in7);
    let g209 = circuit_add(g8, g9);
    let g210 = circuit_mul(g208, g209);
    let g211 = circuit_sub(g206, g207);
    let g212 = circuit_sub(g210, g206);
    let g213 = circuit_sub(g212, g207);
    let g214 = circuit_add(g166, g211);
    let g215 = circuit_add(g167, g213);
    let g216 = circuit_mul(in6, in8);
    let g217 = circuit_mul(in7, in9);
    let g218 = circuit_add(in6, in7);
    let g219 = circuit_add(in8, in9);
    let g220 = circuit_mul(g218, g219);
    let g221 = circuit_sub(g216, g217);
    let g222 = circuit_sub(g220, g216);
    let g223 = circuit_sub(g222, g217);
    let g224 = circuit_add(g173, g221);
    let g225 = circuit_add(g175, g223);
    let g226 = circuit_mul(in6, g10);
    let g227 = circuit_mul(in7, g11);
    let g228 = circuit_add(in6, in7);
    let g229 = circuit_add(g10, g11);
    let g230 = circuit_mul(g228, g229);
    let g231 = circuit_sub(g226, g227);
    let g232 = circuit_sub(g230, g226);
    let g233 = circuit_sub(g232, g227);
    let g234 = circuit_mul(in8, in0);
    let g235 = circuit_mul(in9, in1);
    let g236 = circuit_add(in8, in9);
    let g237 = circuit_add(in0, in1);
    let g238 = circuit_mul(g236, g237);
    let g239 = circuit_sub(g234, g235);
    let g240 = circuit_sub(g238, g234);
    let g241 = circuit_sub(g240, g235);
    let g242 = circuit_add(g194, g239);
    let g243 = circuit_add(g195, g241);
    let g244 = circuit_mul(in8, g6);
    let g245 = circuit_mul(in9, g7);
    let g246 = circuit_add(in8, in9);
    let g247 = circuit_add(g6, g7);
    let g248 = circuit_mul(g246, g247);
    let g249 = circuit_sub(g244, g245);
    let g250 = circuit_sub(g248, g244);
    let g251 = circuit_sub(g250, g245);
    let g252 = circuit_add(g204, g249);
    let g253 = circuit_add(g205, g251);
    let g254 = circuit_mul(in8, in4);
    let g255 = circuit_mul(in9, in5);
    let g256 = circuit_add(in8, in9);
    let g257 = circuit_add(in4, in5);
    let g258 = circuit_mul(g256, g257);
    let g259 = circuit_sub(g254, g255);
    let g260 = circuit_sub(g258, g254);
    let g261 = circuit_sub(g260, g255);
    let g262 = circuit_add(g214, g259);
    let g263 = circuit_add(g215, g261);
    let g264 = circuit_mul(in8, g8);
    let g265 = circuit_mul(in9, g9);
    let g266 = circuit_add(in8, in9);
    let g267 = circuit_add(g8, g9);
    let g268 = circuit_mul(g266, g267);
    let g269 = circuit_sub(g264, g265);
    let g270 = circuit_sub(g268, g264);
    let g271 = circuit_sub(g270, g265);
    let g272 = circuit_add(g224, g269);
    let g273 = circuit_add(g225, g271);
    let g274 = circuit_mul(in8, in8);
    let g275 = circuit_mul(in9, in9);
    let g276 = circuit_add(in8, in9);
    let g277 = circuit_add(in8, in9);
    let g278 = circuit_mul(g276, g277);
    let g279 = circuit_sub(g274, g275);
    let g280 = circuit_sub(g278, g274);
    let g281 = circuit_sub(g280, g275);
    let g282 = circuit_add(g231, g279);
    let g283 = circuit_add(g233, g281);
    let g284 = circuit_mul(in8, g10);
    let g285 = circuit_mul(in9, g11);
    let g286 = circuit_add(in8, in9);
    let g287 = circuit_add(g10, g11);
    let g288 = circuit_mul(g286, g287);
    let g289 = circuit_sub(g284, g285);
    let g290 = circuit_sub(g288, g284);
    let g291 = circuit_sub(g290, g285);
    let g292 = circuit_mul(in10, in0);
    let g293 = circuit_mul(in11, in1);
    let g294 = circuit_add(in10, in11);
    let g295 = circuit_add(in0, in1);
    let g296 = circuit_mul(g294, g295);
    let g297 = circuit_sub(g292, g293);
    let g298 = circuit_sub(g296, g292);
    let g299 = circuit_sub(g298, g293);
    let g300 = circuit_add(g252, g297);
    let g301 = circuit_add(g253, g299);
    let g302 = circuit_mul(in10, g6);
    let g303 = circuit_mul(in11, g7);
    let g304 = circuit_add(in10, in11);
    let g305 = circuit_add(g6, g7);
    let g306 = circuit_mul(g304, g305);
    let g307 = circuit_sub(g302, g303);
    let g308 = circuit_sub(g306, g302);
    let g309 = circuit_sub(g308, g303);
    let g310 = circuit_add(g262, g307);
    let g311 = circuit_add(g263, g309);
    let g312 = circuit_mul(in10, in4);
    let g313 = circuit_mul(in11, in5);
    let g314 = circuit_add(in10, in11);
    let g315 = circuit_add(in4, in5);
    let g316 = circuit_mul(g314, g315);
    let g317 = circuit_sub(g312, g313);
    let g318 = circuit_sub(g316, g312);
    let g319 = circuit_sub(g318, g313);
    let g320 = circuit_add(g272, g317);
    let g321 = circuit_add(g273, g319);
    let g322 = circuit_mul(in10, g8);
    let g323 = circuit_mul(in11, g9);
    let g324 = circuit_add(in10, in11);
    let g325 = circuit_add(g8, g9);
    let g326 = circuit_mul(g324, g325);
    let g327 = circuit_sub(g322, g323);
    let g328 = circuit_sub(g326, g322);
    let g329 = circuit_sub(g328, g323);
    let g330 = circuit_add(g282, g327);
    let g331 = circuit_add(g283, g329);
    let g332 = circuit_mul(in10, in8);
    let g333 = circuit_mul(in11, in9);
    let g334 = circuit_add(in10, in11);
    let g335 = circuit_add(in8, in9);
    let g336 = circuit_mul(g334, g335);
    let g337 = circuit_sub(g332, g333);
    let g338 = circuit_sub(g336, g332);
    let g339 = circuit_sub(g338, g333);
    let g340 = circuit_add(g289, g337);
    let g341 = circuit_add(g291, g339);
    let g342 = circuit_mul(in10, g10);
    let g343 = circuit_mul(in11, g11);
    let g344 = circuit_add(in10, in11);
    let g345 = circuit_add(g10, g11);
    let g346 = circuit_mul(g344, g345);
    let g347 = circuit_sub(g342, g343);
    let g348 = circuit_sub(g346, g342);
    let g349 = circuit_sub(g348, g343);
    let g350 = circuit_sub(g310, g311);
    let g351 = circuit_add(g310, g311);
    let g352 = circuit_add(g17, g350);
    let g353 = circuit_add(g19, g351);
    let g354 = circuit_sub(g320, g321);
    let g355 = circuit_add(g320, g321);
    let g356 = circuit_add(g68, g354);
    let g357 = circuit_add(g69, g355);
    let g358 = circuit_sub(g330, g331);
    let g359 = circuit_add(g330, g331);
    let g360 = circuit_add(g126, g358);
    let g361 = circuit_add(g127, g359);
    let g362 = circuit_sub(g340, g341);
    let g363 = circuit_add(g340, g341);
    let g364 = circuit_add(g184, g362);
    let g365 = circuit_add(g185, g363);
    let g366 = circuit_sub(g347, g349);
    let g367 = circuit_add(g347, g349);
    let g368 = circuit_add(g242, g366);
    let g369 = circuit_add(g243, g367);
    let g370 = circuit_mul(g352, g352);
    let g371 = circuit_mul(g353, g353);
    let g372 = circuit_add(g352, g353);
    let g373 = circuit_add(g352, g353);
    let g374 = circuit_mul(g372, g373);
    let g375 = circuit_sub(g370, g371);
    let g376 = circuit_sub(g374, g370);
    let g377 = circuit_sub(g376, g371);
    let g378 = circuit_mul(g360, g368);
    let g379 = circuit_mul(g361, g369);
    let g380 = circuit_add(g360, g361);
    let g381 = circuit_add(g368, g369);
    let g382 = circuit_mul(g380, g381);
    let g383 = circuit_sub(g378, g379);
    let g384 = circuit_sub(g382, g378);
    let g385 = circuit_sub(g384, g379);
    let g386 = circuit_sub(g383, g385);
    let g387 = circuit_add(g383, g385);
    let g388 = circuit_sub(g375, g386);
    let g389 = circuit_sub(g377, g387);
    let g390 = circuit_mul(g368, g368);
    let g391 = circuit_mul(g369, g369);
    let g392 = circuit_add(g368, g369);
    let g393 = circuit_add(g368, g369);
    let g394 = circuit_mul(g392, g393);
    let g395 = circuit_sub(g390, g391);
    let g396 = circuit_sub(g394, g390);
    let g397 = circuit_sub(g396, g391);
    let g398 = circuit_sub(g395, g397);
    let g399 = circuit_add(g395, g397);
    let g400 = circuit_mul(g352, g360);
    let g401 = circuit_mul(g353, g361);
    let g402 = circuit_add(g352, g353);
    let g403 = circuit_add(g360, g361);
    let g404 = circuit_mul(g402, g403);
    let g405 = circuit_sub(g400, g401);
    let g406 = circuit_sub(g404, g400);
    let g407 = circuit_sub(g406, g401);
    let g408 = circuit_sub(g398, g405);
    let g409 = circuit_sub(g399, g407);
    let g410 = circuit_mul(g360, g360);
    let g411 = circuit_mul(g361, g361);
    let g412 = circuit_add(g360, g361);
    let g413 = circuit_add(g360, g361);
    let g414 = circuit_mul(g412, g413);
    let g415 = circuit_sub(g410, g411);
    let g416 = circuit_sub(g414, g410);
    let g417 = circuit_sub(g416, g411);
    let g418 = circuit_mul(g352, g368);
    let g419 = circuit_mul(g353, g369);
    let g420 = circuit_add(g352, g353);
    let g421 = circuit_add(g368, g369);
    let g422 = circuit_mul(g420, g421);
    let g423 = circuit_sub(g418, g419);
    let g424 = circuit_sub(g422, g418);
    let g425 = circuit_sub(g424, g419);
    let g426 = circuit_sub(g415, g423);
    let g427 = circuit_sub(g417, g425);
    let g428 = circuit_mul(g352, g388);
    let g429 = circuit_mul(g353, g389);
    let g430 = circuit_add(g352, g353);
    let g431 = circuit_add(g388, g389);
    let g432 = circuit_mul(g430, g431);
    let g433 = circuit_sub(g428, g429);
    let g434 = circuit_sub(g432, g428);
    let g435 = circuit_sub(g434, g429);
    let g436 = circuit_mul(g368, g408);
    let g437 = circuit_mul(g369, g409);
    let g438 = circuit_add(g368, g369);
    let g439 = circuit_add(g408, g409);
    let g440 = circuit_mul(g438, g439);
    let g441 = circuit_sub(g436, g437);
    let g442 = circuit_sub(g440, g436);
    let g443 = circuit_sub(g442, g437);
    let g444 = circuit_mul(g360, g426);
    let g445 = circuit_mul(g361, g427);
    let g446 = circuit_add(g360, g361);
    let g447 = circuit_add(g426, g427);
    let g448 = circuit_mul(g446, g447);
    let g449 = circuit_sub(g444, g445);
    let g450 = circuit_sub(g448, g444);
    let g451 = circuit_sub(g450, g445);
    let g452 = circuit_add(g441, g449);
    let g453 = circuit_add(g443, g451);
    let g454 = circuit_sub(g452, g453);
    let g455 = circuit_add(g452, g453);
    let g456 = circuit_add(g433, g454);
    let g457 = circuit_add(g435, g455);
    let g458 = circuit_mul(g456, g456);
    let g459 = circuit_mul(g457, g457);
    let g460 = circuit_add(g458, g459);
    let g461 = circuit_inverse(g460);
    let g462 = circuit_mul(g456, g461);
    let g463 = circuit_mul(g457, g461);
    let g464 = circuit_sub(in12, g463);
    let g465 = circuit_mul(g388, g462);
    let g466 = circuit_mul(g389, g464);
    let g467 = circuit_add(g388, g389);
    let g468 = circuit_add(g462, g464);
    let g469 = circuit_mul(g467, g468);
    let g470 = circuit_sub(g465, g466);
    let g471 = circuit_sub(g469, g465);
    let g472 = circuit_sub(g471, g466);
    let g473 = circuit_mul(g408, g462);
    let g474 = circuit_mul(g409, g464);
    let g475 = circuit_add(g408, g409);
    let g476 = circuit_add(g462, g464);
    let g477 = circuit_mul(g475, g476);
    let g478 = circuit_sub(g473, g474);
    let g479 = circuit_sub(g477, g473);
    let g480 = circuit_sub(g479, g474);
    let g481 = circuit_mul(g426, g462);
    let g482 = circuit_mul(g427, g464);
    let g483 = circuit_add(g426, g427);
    let g484 = circuit_add(g462, g464);
    let g485 = circuit_mul(g483, g484);
    let g486 = circuit_sub(g481, g482);
    let g487 = circuit_sub(g485, g481);
    let g488 = circuit_sub(g487, g482);
    let g489 = circuit_mul(in0, g470);
    let g490 = circuit_mul(in1, g472);
    let g491 = circuit_add(in0, in1);
    let g492 = circuit_add(g470, g472);
    let g493 = circuit_mul(g491, g492);
    let g494 = circuit_sub(g489, g490);
    let g495 = circuit_sub(g493, g489);
    let g496 = circuit_sub(g495, g490);
    let g497 = circuit_mul(in0, g478);
    let g498 = circuit_mul(in1, g480);
    let g499 = circuit_add(in0, in1);
    let g500 = circuit_add(g478, g480);
    let g501 = circuit_mul(g499, g500);
    let g502 = circuit_sub(g497, g498);
    let g503 = circuit_sub(g501, g497);
    let g504 = circuit_sub(g503, g498);
    let g505 = circuit_mul(in0, g486);
    let g506 = circuit_mul(in1, g488);
    let g507 = circuit_add(in0, in1);
    let g508 = circuit_add(g486, g488);
    let g509 = circuit_mul(g507, g508);
    let g510 = circuit_sub(g505, g506);
    let g511 = circuit_sub(g509, g505);
    let g512 = circuit_sub(g511, g506);
    let g513 = circuit_mul(g6, g470);
    let g514 = circuit_mul(g7, g472);
    let g515 = circuit_add(g6, g7);
    let g516 = circuit_add(g470, g472);
    let g517 = circuit_mul(g515, g516);
    let g518 = circuit_sub(g513, g514);
    let g519 = circuit_sub(g517, g513);
    let g520 = circuit_sub(g519, g514);
    let g521 = circuit_mul(g6, g478);
    let g522 = circuit_mul(g7, g480);
    let g523 = circuit_add(g6, g7);
    let g524 = circuit_add(g478, g480);
    let g525 = circuit_mul(g523, g524);
    let g526 = circuit_sub(g521, g522);
    let g527 = circuit_sub(g525, g521);
    let g528 = circuit_sub(g527, g522);
    let g529 = circuit_mul(g6, g486);
    let g530 = circuit_mul(g7, g488);
    let g531 = circuit_add(g6, g7);
    let g532 = circuit_add(g486, g488);
    let g533 = circuit_mul(g531, g532);
    let g534 = circuit_sub(g529, g530);
    let g535 = circuit_sub(g533, g529);
    let g536 = circuit_sub(g535, g530);
    let g537 = circuit_mul(in4, g470);
    let g538 = circuit_mul(in5, g472);
    let g539 = circuit_add(in4, in5);
    let g540 = circuit_add(g470, g472);
    let g541 = circuit_mul(g539, g540);
    let g542 = circuit_sub(g537, g538);
    let g543 = circuit_sub(g541, g537);
    let g544 = circuit_sub(g543, g538);
    let g545 = circuit_add(g502, g542);
    let g546 = circuit_add(g504, g544);
    let g547 = circuit_mul(in4, g478);
    let g548 = circuit_mul(in5, g480);
    let g549 = circuit_add(in4, in5);
    let g550 = circuit_add(g478, g480);
    let g551 = circuit_mul(g549, g550);
    let g552 = circuit_sub(g547, g548);
    let g553 = circuit_sub(g551, g547);
    let g554 = circuit_sub(g553, g548);
    let g555 = circuit_add(g510, g552);
    let g556 = circuit_add(g512, g554);
    let g557 = circuit_mul(in4, g486);
    let g558 = circuit_mul(in5, g488);
    let g559 = circuit_add(in4, in5);
    let g560 = circuit_add(g486, g488);
    let g561 = circuit_mul(g559, g560);
    let g562 = circuit_sub(g557, g558);
    let g563 = circuit_sub(g561, g557);
    let g564 = circuit_sub(g563, g558);
    let g565 = circuit_mul(g8, g470);
    let g566 = circuit_mul(g9, g472);
    let g567 = circuit_add(g8, g9);
    let g568 = circuit_add(g470, g472);
    let g569 = circuit_mul(g567, g568);
    let g570 = circuit_sub(g565, g566);
    let g571 = circuit_sub(g569, g565);
    let g572 = circuit_sub(g571, g566);
    let g573 = circuit_add(g526, g570);
    let g574 = circuit_add(g528, g572);
    let g575 = circuit_mul(g8, g478);
    let g576 = circuit_mul(g9, g480);
    let g577 = circuit_add(g8, g9);
    let g578 = circuit_add(g478, g480);
    let g579 = circuit_mul(g577, g578);
    let g580 = circuit_sub(g575, g576);
    let g581 = circuit_sub(g579, g575);
    let g582 = circuit_sub(g581, g576);
    let g583 = circuit_add(g534, g580);
    let g584 = circuit_add(g536, g582);
    let g585 = circuit_mul(g8, g486);
    let g586 = circuit_mul(g9, g488);
    let g587 = circuit_add(g8, g9);
    let g588 = circuit_add(g486, g488);
    let g589 = circuit_mul(g587, g588);
    let g590 = circuit_sub(g585, g586);
    let g591 = circuit_sub(g589, g585);
    let g592 = circuit_sub(g591, g586);
    let g593 = circuit_mul(in8, g470);
    let g594 = circuit_mul(in9, g472);
    let g595 = circuit_add(in8, in9);
    let g596 = circuit_add(g470, g472);
    let g597 = circuit_mul(g595, g596);
    let g598 = circuit_sub(g593, g594);
    let g599 = circuit_sub(g597, g593);
    let g600 = circuit_sub(g599, g594);
    let g601 = circuit_add(g555, g598);
    let g602 = circuit_add(g556, g600);
    let g603 = circuit_mul(in8, g478);
    let g604 = circuit_mul(in9, g480);
    let g605 = circuit_add(in8, in9);
    let g606 = circuit_add(g478, g480);
    let g607 = circuit_mul(g605, g606);
    let g608 = circuit_sub(g603, g604);
    let g609 = circuit_sub(g607, g603);
    let g610 = circuit_sub(g609, g604);
    let g611 = circuit_add(g562, g608);
    let g612 = circuit_add(g564, g610);
    let g613 = circuit_mul(in8, g486);
    let g614 = circuit_mul(in9, g488);
    let g615 = circuit_add(in8, in9);
    let g616 = circuit_add(g486, g488);
    let g617 = circuit_mul(g615, g616);
    let g618 = circuit_sub(g613, g614);
    let g619 = circuit_sub(g617, g613);
    let g620 = circuit_sub(g619, g614);
    let g621 = circuit_mul(g10, g470);
    let g622 = circuit_mul(g11, g472);
    let g623 = circuit_add(g10, g11);
    let g624 = circuit_add(g470, g472);
    let g625 = circuit_mul(g623, g624);
    let g626 = circuit_sub(g621, g622);
    let g627 = circuit_sub(g625, g621);
    let g628 = circuit_sub(g627, g622);
    let g629 = circuit_add(g583, g626);
    let g630 = circuit_add(g584, g628);
    let g631 = circuit_mul(g10, g478);
    let g632 = circuit_mul(g11, g480);
    let g633 = circuit_add(g10, g11);
    let g634 = circuit_add(g478, g480);
    let g635 = circuit_mul(g633, g634);
    let g636 = circuit_sub(g631, g632);
    let g637 = circuit_sub(g635, g631);
    let g638 = circuit_sub(g637, g632);
    let g639 = circuit_add(g590, g636);
    let g640 = circuit_add(g592, g638);
    let g641 = circuit_mul(g10, g486);
    let g642 = circuit_mul(g11, g488);
    let g643 = circuit_add(g10, g11);
    let g644 = circuit_add(g486, g488);
    let g645 = circuit_mul(g643, g644);
    let g646 = circuit_sub(g641, g642);
    let g647 = circuit_sub(g645, g641);
    let g648 = circuit_sub(g647, g642);
    let g649 = circuit_sub(g611, g612);
    let g650 = circuit_add(g611, g612);
    let g651 = circuit_add(g494, g649);
    let g652 = circuit_add(g496, g650);
    let g653 = circuit_sub(g639, g640);
    let g654 = circuit_add(g639, g640);
    let g655 = circuit_add(g518, g653);
    let g656 = circuit_add(g520, g654);
    let g657 = circuit_sub(g618, g620);
    let g658 = circuit_add(g618, g620);
    let g659 = circuit_add(g545, g657);
    let g660 = circuit_add(g546, g658);
    let g661 = circuit_sub(g646, g648);
    let g662 = circuit_add(g646, g648);
    let g663 = circuit_add(g573, g661);
    let g664 = circuit_add(g574, g662);
    let g665 = circuit_mul(in0, g651);
    let g666 = circuit_mul(in1, g652);
    let g667 = circuit_add(in0, in1);
    let g668 = circuit_add(g651, g652);
    let g669 = circuit_mul(g667, g668);
    let g670 = circuit_sub(g665, g666);
    let g671 = circuit_sub(g669, g665);
    let g672 = circuit_sub(g671, g666);
    let g673 = circuit_mul(in0, g655);
    let g674 = circuit_mul(in1, g656);
    let g675 = circuit_add(in0, in1);
    let g676 = circuit_add(g655, g656);
    let g677 = circuit_mul(g675, g676);
    let g678 = circuit_sub(g673, g674);
    let g679 = circuit_sub(g677, g673);
    let g680 = circuit_sub(g679, g674);
    let g681 = circuit_mul(in0, g659);
    let g682 = circuit_mul(in1, g660);
    let g683 = circuit_add(in0, in1);
    let g684 = circuit_add(g659, g660);
    let g685 = circuit_mul(g683, g684);
    let g686 = circuit_sub(g681, g682);
    let g687 = circuit_sub(g685, g681);
    let g688 = circuit_sub(g687, g682);
    let g689 = circuit_mul(in0, g663);
    let g690 = circuit_mul(in1, g664);
    let g691 = circuit_add(in0, in1);
    let g692 = circuit_add(g663, g664);
    let g693 = circuit_mul(g691, g692);
    let g694 = circuit_sub(g689, g690);
    let g695 = circuit_sub(g693, g689);
    let g696 = circuit_sub(g695, g690);
    let g697 = circuit_mul(in0, g601);
    let g698 = circuit_mul(in1, g602);
    let g699 = circuit_add(in0, in1);
    let g700 = circuit_add(g601, g602);
    let g701 = circuit_mul(g699, g700);
    let g702 = circuit_sub(g697, g698);
    let g703 = circuit_sub(g701, g697);
    let g704 = circuit_sub(g703, g698);
    let g705 = circuit_mul(in0, g629);
    let g706 = circuit_mul(in1, g630);
    let g707 = circuit_add(in0, in1);
    let g708 = circuit_add(g629, g630);
    let g709 = circuit_mul(g707, g708);
    let g710 = circuit_sub(g705, g706);
    let g711 = circuit_sub(g709, g705);
    let g712 = circuit_sub(g711, g706);
    let g713 = circuit_mul(g0, g651);
    let g714 = circuit_mul(g1, g652);
    let g715 = circuit_add(g0, g1);
    let g716 = circuit_add(g651, g652);
    let g717 = circuit_mul(g715, g716);
    let g718 = circuit_sub(g713, g714);
    let g719 = circuit_sub(g717, g713);
    let g720 = circuit_sub(g719, g714);
    let g721 = circuit_add(g678, g718);
    let g722 = circuit_add(g680, g720);
    let g723 = circuit_mul(g0, g655);
    let g724 = circuit_mul(g1, g656);
    let g725 = circuit_add(g0, g1);
    let g726 = circuit_add(g655, g656);
    let g727 = circuit_mul(g725, g726);
    let g728 = circuit_sub(g723, g724);
    let g729 = circuit_sub(g727, g723);
    let g730 = circuit_sub(g729, g724);
    let g731 = circuit_add(g686, g728);
    let g732 = circuit_add(g688, g730);
    let g733 = circuit_mul(g0, g659);
    let g734 = circuit_mul(g1, g660);
    let g735 = circuit_add(g0, g1);
    let g736 = circuit_add(g659, g660);
    let g737 = circuit_mul(g735, g736);
    let g738 = circuit_sub(g733, g734);
    let g739 = circuit_sub(g737, g733);
    let g740 = circuit_sub(g739, g734);
    let g741 = circuit_add(g694, g738);
    let g742 = circuit_add(g696, g740);
    let g743 = circuit_mul(g0, g663);
    let g744 = circuit_mul(g1, g664);
    let g745 = circuit_add(g0, g1);
    let g746 = circuit_add(g663, g664);
    let g747 = circuit_mul(g745, g746);
    let g748 = circuit_sub(g743, g744);
    let g749 = circuit_sub(g747, g743);
    let g750 = circuit_sub(g749, g744);
    let g751 = circuit_add(g702, g748);
    let g752 = circuit_add(g704, g750);
    let g753 = circuit_mul(g0, g601);
    let g754 = circuit_mul(g1, g602);
    let g755 = circuit_add(g0, g1);
    let g756 = circuit_add(g601, g602);
    let g757 = circuit_mul(g755, g756);
    let g758 = circuit_sub(g753, g754);
    let g759 = circuit_sub(g757, g753);
    let g760 = circuit_sub(g759, g754);
    let g761 = circuit_add(g710, g758);
    let g762 = circuit_add(g712, g760);
    let g763 = circuit_mul(g0, g629);
    let g764 = circuit_mul(g1, g630);
    let g765 = circuit_add(g0, g1);
    let g766 = circuit_add(g629, g630);
    let g767 = circuit_mul(g765, g766);
    let g768 = circuit_sub(g763, g764);
    let g769 = circuit_sub(g767, g763);
    let g770 = circuit_sub(g769, g764);
    let g771 = circuit_mul(in4, g651);
    let g772 = circuit_mul(in5, g652);
    let g773 = circuit_add(in4, in5);
    let g774 = circuit_add(g651, g652);
    let g775 = circuit_mul(g773, g774);
    let g776 = circuit_sub(g771, g772);
    let g777 = circuit_sub(g775, g771);
    let g778 = circuit_sub(g777, g772);
    let g779 = circuit_add(g731, g776);
    let g780 = circuit_add(g732, g778);
    let g781 = circuit_mul(in4, g655);
    let g782 = circuit_mul(in5, g656);
    let g783 = circuit_add(in4, in5);
    let g784 = circuit_add(g655, g656);
    let g785 = circuit_mul(g783, g784);
    let g786 = circuit_sub(g781, g782);
    let g787 = circuit_sub(g785, g781);
    let g788 = circuit_sub(g787, g782);
    let g789 = circuit_add(g741, g786);
    let g790 = circuit_add(g742, g788);
    let g791 = circuit_mul(in4, g659);
    let g792 = circuit_mul(in5, g660);
    let g793 = circuit_add(in4, in5);
    let g794 = circuit_add(g659, g660);
    let g795 = circuit_mul(g793, g794);
    let g796 = circuit_sub(g791, g792);
    let g797 = circuit_sub(g795, g791);
    let g798 = circuit_sub(g797, g792);
    let g799 = circuit_add(g751, g796);
    let g800 = circuit_add(g752, g798);
    let g801 = circuit_mul(in4, g663);
    let g802 = circuit_mul(in5, g664);
    let g803 = circuit_add(in4, in5);
    let g804 = circuit_add(g663, g664);
    let g805 = circuit_mul(g803, g804);
    let g806 = circuit_sub(g801, g802);
    let g807 = circuit_sub(g805, g801);
    let g808 = circuit_sub(g807, g802);
    let g809 = circuit_add(g761, g806);
    let g810 = circuit_add(g762, g808);
    let g811 = circuit_mul(in4, g601);
    let g812 = circuit_mul(in5, g602);
    let g813 = circuit_add(in4, in5);
    let g814 = circuit_add(g601, g602);
    let g815 = circuit_mul(g813, g814);
    let g816 = circuit_sub(g811, g812);
    let g817 = circuit_sub(g815, g811);
    let g818 = circuit_sub(g817, g812);
    let g819 = circuit_add(g768, g816);
    let g820 = circuit_add(g770, g818);
    let g821 = circuit_mul(in4, g629);
    let g822 = circuit_mul(in5, g630);
    let g823 = circuit_add(in4, in5);
    let g824 = circuit_add(g629, g630);
    let g825 = circuit_mul(g823, g824);
    let g826 = circuit_sub(g821, g822);
    let g827 = circuit_sub(g825, g821);
    let g828 = circuit_sub(g827, g822);
    let g829 = circuit_mul(g2, g651);
    let g830 = circuit_mul(g3, g652);
    let g831 = circuit_add(g2, g3);
    let g832 = circuit_add(g651, g652);
    let g833 = circuit_mul(g831, g832);
    let g834 = circuit_sub(g829, g830);
    let g835 = circuit_sub(g833, g829);
    let g836 = circuit_sub(g835, g830);
    let g837 = circuit_add(g789, g834);
    let g838 = circuit_add(g790, g836);
    let g839 = circuit_mul(g2, g655);
    let g840 = circuit_mul(g3, g656);
    let g841 = circuit_add(g2, g3);
    let g842 = circuit_add(g655, g656);
    let g843 = circuit_mul(g841, g842);
    let g844 = circuit_sub(g839, g840);
    let g845 = circuit_sub(g843, g839);
    let g846 = circuit_sub(g845, g840);
    let g847 = circuit_add(g799, g844);
    let g848 = circuit_add(g800, g846);
    let g849 = circuit_mul(g2, g659);
    let g850 = circuit_mul(g3, g660);
    let g851 = circuit_add(g2, g3);
    let g852 = circuit_add(g659, g660);
    let g853 = circuit_mul(g851, g852);
    let g854 = circuit_sub(g849, g850);
    let g855 = circuit_sub(g853, g849);
    let g856 = circuit_sub(g855, g850);
    let g857 = circuit_add(g809, g854);
    let g858 = circuit_add(g810, g856);
    let g859 = circuit_mul(g2, g663);
    let g860 = circuit_mul(g3, g664);
    let g861 = circuit_add(g2, g3);
    let g862 = circuit_add(g663, g664);
    let g863 = circuit_mul(g861, g862);
    let g864 = circuit_sub(g859, g860);
    let g865 = circuit_sub(g863, g859);
    let g866 = circuit_sub(g865, g860);
    let g867 = circuit_add(g819, g864);
    let g868 = circuit_add(g820, g866);
    let g869 = circuit_mul(g2, g601);
    let g870 = circuit_mul(g3, g602);
    let g871 = circuit_add(g2, g3);
    let g872 = circuit_add(g601, g602);
    let g873 = circuit_mul(g871, g872);
    let g874 = circuit_sub(g869, g870);
    let g875 = circuit_sub(g873, g869);
    let g876 = circuit_sub(g875, g870);
    let g877 = circuit_add(g826, g874);
    let g878 = circuit_add(g828, g876);
    let g879 = circuit_mul(g2, g629);
    let g880 = circuit_mul(g3, g630);
    let g881 = circuit_add(g2, g3);
    let g882 = circuit_add(g629, g630);
    let g883 = circuit_mul(g881, g882);
    let g884 = circuit_sub(g879, g880);
    let g885 = circuit_sub(g883, g879);
    let g886 = circuit_sub(g885, g880);
    let g887 = circuit_mul(in8, g651);
    let g888 = circuit_mul(in9, g652);
    let g889 = circuit_add(in8, in9);
    let g890 = circuit_add(g651, g652);
    let g891 = circuit_mul(g889, g890);
    let g892 = circuit_sub(g887, g888);
    let g893 = circuit_sub(g891, g887);
    let g894 = circuit_sub(g893, g888);
    let g895 = circuit_add(g847, g892);
    let g896 = circuit_add(g848, g894);
    let g897 = circuit_mul(in8, g655);
    let g898 = circuit_mul(in9, g656);
    let g899 = circuit_add(in8, in9);
    let g900 = circuit_add(g655, g656);
    let g901 = circuit_mul(g899, g900);
    let g902 = circuit_sub(g897, g898);
    let g903 = circuit_sub(g901, g897);
    let g904 = circuit_sub(g903, g898);
    let g905 = circuit_add(g857, g902);
    let g906 = circuit_add(g858, g904);
    let g907 = circuit_mul(in8, g659);
    let g908 = circuit_mul(in9, g660);
    let g909 = circuit_add(in8, in9);
    let g910 = circuit_add(g659, g660);
    let g911 = circuit_mul(g909, g910);
    let g912 = circuit_sub(g907, g908);
    let g913 = circuit_sub(g911, g907);
    let g914 = circuit_sub(g913, g908);
    let g915 = circuit_add(g867, g912);
    let g916 = circuit_add(g868, g914);
    let g917 = circuit_mul(in8, g663);
    let g918 = circuit_mul(in9, g664);
    let g919 = circuit_add(in8, in9);
    let g920 = circuit_add(g663, g664);
    let g921 = circuit_mul(g919, g920);
    let g922 = circuit_sub(g917, g918);
    let g923 = circuit_sub(g921, g917);
    let g924 = circuit_sub(g923, g918);
    let g925 = circuit_add(g877, g922);
    let g926 = circuit_add(g878, g924);
    let g927 = circuit_mul(in8, g601);
    let g928 = circuit_mul(in9, g602);
    let g929 = circuit_add(in8, in9);
    let g930 = circuit_add(g601, g602);
    let g931 = circuit_mul(g929, g930);
    let g932 = circuit_sub(g927, g928);
    let g933 = circuit_sub(g931, g927);
    let g934 = circuit_sub(g933, g928);
    let g935 = circuit_add(g884, g932);
    let g936 = circuit_add(g886, g934);
    let g937 = circuit_mul(in8, g629);
    let g938 = circuit_mul(in9, g630);
    let g939 = circuit_add(in8, in9);
    let g940 = circuit_add(g629, g630);
    let g941 = circuit_mul(g939, g940);
    let g942 = circuit_sub(g937, g938);
    let g943 = circuit_sub(g941, g937);
    let g944 = circuit_sub(g943, g938);
    let g945 = circuit_mul(g4, g651);
    let g946 = circuit_mul(g5, g652);
    let g947 = circuit_add(g4, g5);
    let g948 = circuit_add(g651, g652);
    let g949 = circuit_mul(g947, g948);
    let g950 = circuit_sub(g945, g946);
    let g951 = circuit_sub(g949, g945);
    let g952 = circuit_sub(g951, g946);
    let g953 = circuit_add(g905, g950);
    let g954 = circuit_add(g906, g952);
    let g955 = circuit_mul(g4, g655);
    let g956 = circuit_mul(g5, g656);
    let g957 = circuit_add(g4, g5);
    let g958 = circuit_add(g655, g656);
    let g959 = circuit_mul(g957, g958);
    let g960 = circuit_sub(g955, g956);
    let g961 = circuit_sub(g959, g955);
    let g962 = circuit_sub(g961, g956);
    let g963 = circuit_add(g915, g960);
    let g964 = circuit_add(g916, g962);
    let g965 = circuit_mul(g4, g659);
    let g966 = circuit_mul(g5, g660);
    let g967 = circuit_add(g4, g5);
    let g968 = circuit_add(g659, g660);
    let g969 = circuit_mul(g967, g968);
    let g970 = circuit_sub(g965, g966);
    let g971 = circuit_sub(g969, g965);
    let g972 = circuit_sub(g971, g966);
    let g973 = circuit_add(g925, g970);
    let g974 = circuit_add(g926, g972);
    let g975 = circuit_mul(g4, g663);
    let g976 = circuit_mul(g5, g664);
    let g977 = circuit_add(g4, g5);
    let g978 = circuit_add(g663, g664);
    let g979 = circuit_mul(g977, g978);
    let g980 = circuit_sub(g975, g976);
    let g981 = circuit_sub(g979, g975);
    let g982 = circuit_sub(g981, g976);
    let g983 = circuit_add(g935, g980);
    let g984 = circuit_add(g936, g982);
    let g985 = circuit_mul(g4, g601);
    let g986 = circuit_mul(g5, g602);
    let g987 = circuit_add(g4, g5);
    let g988 = circuit_add(g601, g602);
    let g989 = circuit_mul(g987, g988);
    let g990 = circuit_sub(g985, g986);
    let g991 = circuit_sub(g989, g985);
    let g992 = circuit_sub(g991, g986);
    let g993 = circuit_add(g942, g990);
    let g994 = circuit_add(g944, g992);
    let g995 = circuit_mul(g4, g629);
    let g996 = circuit_mul(g5, g630);
    let g997 = circuit_add(g4, g5);
    let g998 = circuit_add(g629, g630);
    let g999 = circuit_mul(g997, g998);
    let g1000 = circuit_sub(g995, g996);
    let g1001 = circuit_sub(g999, g995);
    let g1002 = circuit_sub(g1001, g996);
    let g1003 = circuit_sub(g963, g964);
    let g1004 = circuit_add(g963, g964);
    let g1005 = circuit_add(g670, g1003);
    let g1006 = circuit_add(g672, g1004);
    let g1007 = circuit_sub(g973, g974);
    let g1008 = circuit_add(g973, g974);
    let g1009 = circuit_add(g721, g1007);
    let g1010 = circuit_add(g722, g1008);
    let g1011 = circuit_sub(g983, g984);
    let g1012 = circuit_add(g983, g984);
    let g1013 = circuit_add(g779, g1011);
    let g1014 = circuit_add(g780, g1012);
    let g1015 = circuit_sub(g993, g994);
    let g1016 = circuit_add(g993, g994);
    let g1017 = circuit_add(g837, g1015);
    let g1018 = circuit_add(g838, g1016);
    let g1019 = circuit_sub(g1000, g1002);
    let g1020 = circuit_add(g1000, g1002);
    let g1021 = circuit_add(g895, g1019);
    let g1022 = circuit_add(g896, g1020);
    let g1023 = circuit_sub(in12, g1006);
    let g1024 = circuit_sub(in12, g1010);
    let g1025 = circuit_mul(g1009, in13);
    let g1026 = circuit_mul(g1024, in14);
    let g1027 = circuit_add(g1009, g1024);
    let g1028 = circuit_add(in13, in14);
    let g1029 = circuit_mul(g1027, g1028);
    let g1030 = circuit_sub(g1025, g1026);
    let g1031 = circuit_sub(g1029, g1025);
    let g1032 = circuit_sub(g1031, g1026);
    let g1033 = circuit_sub(in12, g1014);
    let g1034 = circuit_mul(g1013, in12);
    let g1035 = circuit_mul(g1033, in15);
    let g1036 = circuit_add(g1013, g1033);
    let g1037 = circuit_add(in12, in15);
    let g1038 = circuit_mul(g1036, g1037);
    let g1039 = circuit_sub(g1034, g1035);
    let g1040 = circuit_sub(g1038, g1034);
    let g1041 = circuit_sub(g1040, g1035);
    let g1042 = circuit_sub(in12, g1018);
    let g1043 = circuit_mul(g1017, in16);
    let g1044 = circuit_mul(g1042, in16);
    let g1045 = circuit_add(g1017, g1042);
    let g1046 = circuit_add(in16, in16);
    let g1047 = circuit_mul(g1045, g1046);
    let g1048 = circuit_sub(g1043, g1044);
    let g1049 = circuit_sub(g1047, g1043);
    let g1050 = circuit_sub(g1049, g1044);
    let g1051 = circuit_sub(in12, g1022);
    let g1052 = circuit_mul(g1021, in17);
    let g1053 = circuit_mul(g1051, in12);
    let g1054 = circuit_add(g1021, g1051);
    let g1055 = circuit_add(in17, in12);
    let g1056 = circuit_mul(g1054, g1055);
    let g1057 = circuit_sub(g1052, g1053);
    let g1058 = circuit_sub(g1056, g1052);
    let g1059 = circuit_sub(g1058, g1053);
    let g1060 = circuit_sub(in12, g954);
    let g1061 = circuit_mul(g953, in18);
    let g1062 = circuit_mul(g1060, in19);
    let g1063 = circuit_add(g953, g1060);
    let g1064 = circuit_add(in18, in19);
    let g1065 = circuit_mul(g1063, g1064);
    let g1066 = circuit_sub(g1061, g1062);
    let g1067 = circuit_sub(g1065, g1061);
    let g1068 = circuit_sub(g1067, g1062);
    let g1069 = circuit_sub(in12, g1023);
    let g1070 = circuit_sub(in12, g1032);
    let g1071 = circuit_mul(g1030, in13);
    let g1072 = circuit_mul(g1070, in14);
    let g1073 = circuit_add(g1030, g1070);
    let g1074 = circuit_add(in13, in14);
    let g1075 = circuit_mul(g1073, g1074);
    let g1076 = circuit_sub(g1071, g1072);
    let g1077 = circuit_sub(g1075, g1071);
    let g1078 = circuit_sub(g1077, g1072);
    let g1079 = circuit_sub(in12, g1041);
    let g1080 = circuit_mul(g1039, in12);
    let g1081 = circuit_mul(g1079, in15);
    let g1082 = circuit_add(g1039, g1079);
    let g1083 = circuit_add(in12, in15);
    let g1084 = circuit_mul(g1082, g1083);
    let g1085 = circuit_sub(g1080, g1081);
    let g1086 = circuit_sub(g1084, g1080);
    let g1087 = circuit_sub(g1086, g1081);
    let g1088 = circuit_sub(in12, g1050);
    let g1089 = circuit_mul(g1048, in16);
    let g1090 = circuit_mul(g1088, in16);
    let g1091 = circuit_add(g1048, g1088);
    let g1092 = circuit_add(in16, in16);
    let g1093 = circuit_mul(g1091, g1092);
    let g1094 = circuit_sub(g1089, g1090);
    let g1095 = circuit_sub(g1093, g1089);
    let g1096 = circuit_sub(g1095, g1090);
    let g1097 = circuit_sub(in12, g1059);
    let g1098 = circuit_mul(g1057, in17);
    let g1099 = circuit_mul(g1097, in12);
    let g1100 = circuit_add(g1057, g1097);
    let g1101 = circuit_add(in17, in12);
    let g1102 = circuit_mul(g1100, g1101);
    let g1103 = circuit_sub(g1098, g1099);
    let g1104 = circuit_sub(g1102, g1098);
    let g1105 = circuit_sub(g1104, g1099);
    let g1106 = circuit_sub(in12, g1068);
    let g1107 = circuit_mul(g1066, in18);
    let g1108 = circuit_mul(g1106, in19);
    let g1109 = circuit_add(g1066, g1106);
    let g1110 = circuit_add(in18, in19);
    let g1111 = circuit_mul(g1109, g1110);
    let g1112 = circuit_sub(g1107, g1108);
    let g1113 = circuit_sub(g1111, g1107);
    let g1114 = circuit_sub(g1113, g1108);
    let g1115 = circuit_mul(g1005, g1005);
    let g1116 = circuit_mul(g1069, g1006);
    let g1117 = circuit_add(g1005, g1069);
    let g1118 = circuit_add(g1005, g1006);
    let g1119 = circuit_mul(g1117, g1118);
    let g1120 = circuit_sub(g1115, g1116);
    let g1121 = circuit_sub(g1119, g1115);
    let g1122 = circuit_sub(g1121, g1116);
    let g1123 = circuit_mul(g1005, g1009);
    let g1124 = circuit_mul(g1069, g1010);
    let g1125 = circuit_add(g1005, g1069);
    let g1126 = circuit_add(g1009, g1010);
    let g1127 = circuit_mul(g1125, g1126);
    let g1128 = circuit_sub(g1123, g1124);
    let g1129 = circuit_sub(g1127, g1123);
    let g1130 = circuit_sub(g1129, g1124);
    let g1131 = circuit_mul(g1005, g1013);
    let g1132 = circuit_mul(g1069, g1014);
    let g1133 = circuit_add(g1005, g1069);
    let g1134 = circuit_add(g1013, g1014);
    let g1135 = circuit_mul(g1133, g1134);
    let g1136 = circuit_sub(g1131, g1132);
    let g1137 = circuit_sub(g1135, g1131);
    let g1138 = circuit_sub(g1137, g1132);
    let g1139 = circuit_mul(g1005, g1017);
    let g1140 = circuit_mul(g1069, g1018);
    let g1141 = circuit_add(g1005, g1069);
    let g1142 = circuit_add(g1017, g1018);
    let g1143 = circuit_mul(g1141, g1142);
    let g1144 = circuit_sub(g1139, g1140);
    let g1145 = circuit_sub(g1143, g1139);
    let g1146 = circuit_sub(g1145, g1140);
    let g1147 = circuit_mul(g1005, g1021);
    let g1148 = circuit_mul(g1069, g1022);
    let g1149 = circuit_add(g1005, g1069);
    let g1150 = circuit_add(g1021, g1022);
    let g1151 = circuit_mul(g1149, g1150);
    let g1152 = circuit_sub(g1147, g1148);
    let g1153 = circuit_sub(g1151, g1147);
    let g1154 = circuit_sub(g1153, g1148);
    let g1155 = circuit_mul(g1005, g953);
    let g1156 = circuit_mul(g1069, g954);
    let g1157 = circuit_add(g1005, g1069);
    let g1158 = circuit_add(g953, g954);
    let g1159 = circuit_mul(g1157, g1158);
    let g1160 = circuit_sub(g1155, g1156);
    let g1161 = circuit_sub(g1159, g1155);
    let g1162 = circuit_sub(g1161, g1156);
    let g1163 = circuit_mul(g1076, g1005);
    let g1164 = circuit_mul(g1078, g1006);
    let g1165 = circuit_add(g1076, g1078);
    let g1166 = circuit_add(g1005, g1006);
    let g1167 = circuit_mul(g1165, g1166);
    let g1168 = circuit_sub(g1163, g1164);
    let g1169 = circuit_sub(g1167, g1163);
    let g1170 = circuit_sub(g1169, g1164);
    let g1171 = circuit_add(g1128, g1168);
    let g1172 = circuit_add(g1130, g1170);
    let g1173 = circuit_mul(g1076, g1009);
    let g1174 = circuit_mul(g1078, g1010);
    let g1175 = circuit_add(g1076, g1078);
    let g1176 = circuit_add(g1009, g1010);
    let g1177 = circuit_mul(g1175, g1176);
    let g1178 = circuit_sub(g1173, g1174);
    let g1179 = circuit_sub(g1177, g1173);
    let g1180 = circuit_sub(g1179, g1174);
    let g1181 = circuit_add(g1136, g1178);
    let g1182 = circuit_add(g1138, g1180);
    let g1183 = circuit_mul(g1076, g1013);
    let g1184 = circuit_mul(g1078, g1014);
    let g1185 = circuit_add(g1076, g1078);
    let g1186 = circuit_add(g1013, g1014);
    let g1187 = circuit_mul(g1185, g1186);
    let g1188 = circuit_sub(g1183, g1184);
    let g1189 = circuit_sub(g1187, g1183);
    let g1190 = circuit_sub(g1189, g1184);
    let g1191 = circuit_add(g1144, g1188);
    let g1192 = circuit_add(g1146, g1190);
    let g1193 = circuit_mul(g1076, g1017);
    let g1194 = circuit_mul(g1078, g1018);
    let g1195 = circuit_add(g1076, g1078);
    let g1196 = circuit_add(g1017, g1018);
    let g1197 = circuit_mul(g1195, g1196);
    let g1198 = circuit_sub(g1193, g1194);
    let g1199 = circuit_sub(g1197, g1193);
    let g1200 = circuit_sub(g1199, g1194);
    let g1201 = circuit_add(g1152, g1198);
    let g1202 = circuit_add(g1154, g1200);
    let g1203 = circuit_mul(g1076, g1021);
    let g1204 = circuit_mul(g1078, g1022);
    let g1205 = circuit_add(g1076, g1078);
    let g1206 = circuit_add(g1021, g1022);
    let g1207 = circuit_mul(g1205, g1206);
    let g1208 = circuit_sub(g1203, g1204);
    let g1209 = circuit_sub(g1207, g1203);
    let g1210 = circuit_sub(g1209, g1204);
    let g1211 = circuit_add(g1160, g1208);
    let g1212 = circuit_add(g1162, g1210);
    let g1213 = circuit_mul(g1076, g953);
    let g1214 = circuit_mul(g1078, g954);
    let g1215 = circuit_add(g1076, g1078);
    let g1216 = circuit_add(g953, g954);
    let g1217 = circuit_mul(g1215, g1216);
    let g1218 = circuit_sub(g1213, g1214);
    let g1219 = circuit_sub(g1217, g1213);
    let g1220 = circuit_sub(g1219, g1214);
    let g1221 = circuit_mul(g1085, g1005);
    let g1222 = circuit_mul(g1087, g1006);
    let g1223 = circuit_add(g1085, g1087);
    let g1224 = circuit_add(g1005, g1006);
    let g1225 = circuit_mul(g1223, g1224);
    let g1226 = circuit_sub(g1221, g1222);
    let g1227 = circuit_sub(g1225, g1221);
    let g1228 = circuit_sub(g1227, g1222);
    let g1229 = circuit_add(g1181, g1226);
    let g1230 = circuit_add(g1182, g1228);
    let g1231 = circuit_mul(g1085, g1009);
    let g1232 = circuit_mul(g1087, g1010);
    let g1233 = circuit_add(g1085, g1087);
    let g1234 = circuit_add(g1009, g1010);
    let g1235 = circuit_mul(g1233, g1234);
    let g1236 = circuit_sub(g1231, g1232);
    let g1237 = circuit_sub(g1235, g1231);
    let g1238 = circuit_sub(g1237, g1232);
    let g1239 = circuit_add(g1191, g1236);
    let g1240 = circuit_add(g1192, g1238);
    let g1241 = circuit_mul(g1085, g1013);
    let g1242 = circuit_mul(g1087, g1014);
    let g1243 = circuit_add(g1085, g1087);
    let g1244 = circuit_add(g1013, g1014);
    let g1245 = circuit_mul(g1243, g1244);
    let g1246 = circuit_sub(g1241, g1242);
    let g1247 = circuit_sub(g1245, g1241);
    let g1248 = circuit_sub(g1247, g1242);
    let g1249 = circuit_add(g1201, g1246);
    let g1250 = circuit_add(g1202, g1248);
    let g1251 = circuit_mul(g1085, g1017);
    let g1252 = circuit_mul(g1087, g1018);
    let g1253 = circuit_add(g1085, g1087);
    let g1254 = circuit_add(g1017, g1018);
    let g1255 = circuit_mul(g1253, g1254);
    let g1256 = circuit_sub(g1251, g1252);
    let g1257 = circuit_sub(g1255, g1251);
    let g1258 = circuit_sub(g1257, g1252);
    let g1259 = circuit_add(g1211, g1256);
    let g1260 = circuit_add(g1212, g1258);
    let g1261 = circuit_mul(g1085, g1021);
    let g1262 = circuit_mul(g1087, g1022);
    let g1263 = circuit_add(g1085, g1087);
    let g1264 = circuit_add(g1021, g1022);
    let g1265 = circuit_mul(g1263, g1264);
    let g1266 = circuit_sub(g1261, g1262);
    let g1267 = circuit_sub(g1265, g1261);
    let g1268 = circuit_sub(g1267, g1262);
    let g1269 = circuit_add(g1218, g1266);
    let g1270 = circuit_add(g1220, g1268);
    let g1271 = circuit_mul(g1085, g953);
    let g1272 = circuit_mul(g1087, g954);
    let g1273 = circuit_add(g1085, g1087);
    let g1274 = circuit_add(g953, g954);
    let g1275 = circuit_mul(g1273, g1274);
    let g1276 = circuit_sub(g1271, g1272);
    let g1277 = circuit_sub(g1275, g1271);
    let g1278 = circuit_sub(g1277, g1272);
    let g1279 = circuit_mul(g1094, g1005);
    let g1280 = circuit_mul(g1096, g1006);
    let g1281 = circuit_add(g1094, g1096);
    let g1282 = circuit_add(g1005, g1006);
    let g1283 = circuit_mul(g1281, g1282);
    let g1284 = circuit_sub(g1279, g1280);
    let g1285 = circuit_sub(g1283, g1279);
    let g1286 = circuit_sub(g1285, g1280);
    let g1287 = circuit_add(g1239, g1284);
    let g1288 = circuit_add(g1240, g1286);
    let g1289 = circuit_mul(g1094, g1009);
    let g1290 = circuit_mul(g1096, g1010);
    let g1291 = circuit_add(g1094, g1096);
    let g1292 = circuit_add(g1009, g1010);
    let g1293 = circuit_mul(g1291, g1292);
    let g1294 = circuit_sub(g1289, g1290);
    let g1295 = circuit_sub(g1293, g1289);
    let g1296 = circuit_sub(g1295, g1290);
    let g1297 = circuit_add(g1249, g1294);
    let g1298 = circuit_add(g1250, g1296);
    let g1299 = circuit_mul(g1094, g1013);
    let g1300 = circuit_mul(g1096, g1014);
    let g1301 = circuit_add(g1094, g1096);
    let g1302 = circuit_add(g1013, g1014);
    let g1303 = circuit_mul(g1301, g1302);
    let g1304 = circuit_sub(g1299, g1300);
    let g1305 = circuit_sub(g1303, g1299);
    let g1306 = circuit_sub(g1305, g1300);
    let g1307 = circuit_add(g1259, g1304);
    let g1308 = circuit_add(g1260, g1306);
    let g1309 = circuit_mul(g1094, g1017);
    let g1310 = circuit_mul(g1096, g1018);
    let g1311 = circuit_add(g1094, g1096);
    let g1312 = circuit_add(g1017, g1018);
    let g1313 = circuit_mul(g1311, g1312);
    let g1314 = circuit_sub(g1309, g1310);
    let g1315 = circuit_sub(g1313, g1309);
    let g1316 = circuit_sub(g1315, g1310);
    let g1317 = circuit_add(g1269, g1314);
    let g1318 = circuit_add(g1270, g1316);
    let g1319 = circuit_mul(g1094, g1021);
    let g1320 = circuit_mul(g1096, g1022);
    let g1321 = circuit_add(g1094, g1096);
    let g1322 = circuit_add(g1021, g1022);
    let g1323 = circuit_mul(g1321, g1322);
    let g1324 = circuit_sub(g1319, g1320);
    let g1325 = circuit_sub(g1323, g1319);
    let g1326 = circuit_sub(g1325, g1320);
    let g1327 = circuit_add(g1276, g1324);
    let g1328 = circuit_add(g1278, g1326);
    let g1329 = circuit_mul(g1094, g953);
    let g1330 = circuit_mul(g1096, g954);
    let g1331 = circuit_add(g1094, g1096);
    let g1332 = circuit_add(g953, g954);
    let g1333 = circuit_mul(g1331, g1332);
    let g1334 = circuit_sub(g1329, g1330);
    let g1335 = circuit_sub(g1333, g1329);
    let g1336 = circuit_sub(g1335, g1330);
    let g1337 = circuit_mul(g1103, g1005);
    let g1338 = circuit_mul(g1105, g1006);
    let g1339 = circuit_add(g1103, g1105);
    let g1340 = circuit_add(g1005, g1006);
    let g1341 = circuit_mul(g1339, g1340);
    let g1342 = circuit_sub(g1337, g1338);
    let g1343 = circuit_sub(g1341, g1337);
    let g1344 = circuit_sub(g1343, g1338);
    let g1345 = circuit_add(g1297, g1342);
    let g1346 = circuit_add(g1298, g1344);
    let g1347 = circuit_mul(g1103, g1009);
    let g1348 = circuit_mul(g1105, g1010);
    let g1349 = circuit_add(g1103, g1105);
    let g1350 = circuit_add(g1009, g1010);
    let g1351 = circuit_mul(g1349, g1350);
    let g1352 = circuit_sub(g1347, g1348);
    let g1353 = circuit_sub(g1351, g1347);
    let g1354 = circuit_sub(g1353, g1348);
    let g1355 = circuit_add(g1307, g1352);
    let g1356 = circuit_add(g1308, g1354);
    let g1357 = circuit_mul(g1103, g1013);
    let g1358 = circuit_mul(g1105, g1014);
    let g1359 = circuit_add(g1103, g1105);
    let g1360 = circuit_add(g1013, g1014);
    let g1361 = circuit_mul(g1359, g1360);
    let g1362 = circuit_sub(g1357, g1358);
    let g1363 = circuit_sub(g1361, g1357);
    let g1364 = circuit_sub(g1363, g1358);
    let g1365 = circuit_add(g1317, g1362);
    let g1366 = circuit_add(g1318, g1364);
    let g1367 = circuit_mul(g1103, g1017);
    let g1368 = circuit_mul(g1105, g1018);
    let g1369 = circuit_add(g1103, g1105);
    let g1370 = circuit_add(g1017, g1018);
    let g1371 = circuit_mul(g1369, g1370);
    let g1372 = circuit_sub(g1367, g1368);
    let g1373 = circuit_sub(g1371, g1367);
    let g1374 = circuit_sub(g1373, g1368);
    let g1375 = circuit_add(g1327, g1372);
    let g1376 = circuit_add(g1328, g1374);
    let g1377 = circuit_mul(g1103, g1021);
    let g1378 = circuit_mul(g1105, g1022);
    let g1379 = circuit_add(g1103, g1105);
    let g1380 = circuit_add(g1021, g1022);
    let g1381 = circuit_mul(g1379, g1380);
    let g1382 = circuit_sub(g1377, g1378);
    let g1383 = circuit_sub(g1381, g1377);
    let g1384 = circuit_sub(g1383, g1378);
    let g1385 = circuit_add(g1334, g1382);
    let g1386 = circuit_add(g1336, g1384);
    let g1387 = circuit_mul(g1103, g953);
    let g1388 = circuit_mul(g1105, g954);
    let g1389 = circuit_add(g1103, g1105);
    let g1390 = circuit_add(g953, g954);
    let g1391 = circuit_mul(g1389, g1390);
    let g1392 = circuit_sub(g1387, g1388);
    let g1393 = circuit_sub(g1391, g1387);
    let g1394 = circuit_sub(g1393, g1388);
    let g1395 = circuit_mul(g1112, g1005);
    let g1396 = circuit_mul(g1114, g1006);
    let g1397 = circuit_add(g1112, g1114);
    let g1398 = circuit_add(g1005, g1006);
    let g1399 = circuit_mul(g1397, g1398);
    let g1400 = circuit_sub(g1395, g1396);
    let g1401 = circuit_sub(g1399, g1395);
    let g1402 = circuit_sub(g1401, g1396);
    let g1403 = circuit_add(g1355, g1400);
    let g1404 = circuit_add(g1356, g1402);
    let g1405 = circuit_mul(g1112, g1009);
    let g1406 = circuit_mul(g1114, g1010);
    let g1407 = circuit_add(g1112, g1114);
    let g1408 = circuit_add(g1009, g1010);
    let g1409 = circuit_mul(g1407, g1408);
    let g1410 = circuit_sub(g1405, g1406);
    let g1411 = circuit_sub(g1409, g1405);
    let g1412 = circuit_sub(g1411, g1406);
    let g1413 = circuit_add(g1365, g1410);
    let g1414 = circuit_add(g1366, g1412);
    let g1415 = circuit_mul(g1112, g1013);
    let g1416 = circuit_mul(g1114, g1014);
    let g1417 = circuit_add(g1112, g1114);
    let g1418 = circuit_add(g1013, g1014);
    let g1419 = circuit_mul(g1417, g1418);
    let g1420 = circuit_sub(g1415, g1416);
    let g1421 = circuit_sub(g1419, g1415);
    let g1422 = circuit_sub(g1421, g1416);
    let g1423 = circuit_add(g1375, g1420);
    let g1424 = circuit_add(g1376, g1422);
    let g1425 = circuit_mul(g1112, g1017);
    let g1426 = circuit_mul(g1114, g1018);
    let g1427 = circuit_add(g1112, g1114);
    let g1428 = circuit_add(g1017, g1018);
    let g1429 = circuit_mul(g1427, g1428);
    let g1430 = circuit_sub(g1425, g1426);
    let g1431 = circuit_sub(g1429, g1425);
    let g1432 = circuit_sub(g1431, g1426);
    let g1433 = circuit_add(g1385, g1430);
    let g1434 = circuit_add(g1386, g1432);
    let g1435 = circuit_mul(g1112, g1021);
    let g1436 = circuit_mul(g1114, g1022);
    let g1437 = circuit_add(g1112, g1114);
    let g1438 = circuit_add(g1021, g1022);
    let g1439 = circuit_mul(g1437, g1438);
    let g1440 = circuit_sub(g1435, g1436);
    let g1441 = circuit_sub(g1439, g1435);
    let g1442 = circuit_sub(g1441, g1436);
    let g1443 = circuit_add(g1392, g1440);
    let g1444 = circuit_add(g1394, g1442);
    let g1445 = circuit_mul(g1112, g953);
    let g1446 = circuit_mul(g1114, g954);
    let g1447 = circuit_add(g1112, g1114);
    let g1448 = circuit_add(g953, g954);
    let g1449 = circuit_mul(g1447, g1448);
    let g1450 = circuit_sub(g1445, g1446);
    let g1451 = circuit_sub(g1449, g1445);
    let g1452 = circuit_sub(g1451, g1446);
    let g1453 = circuit_sub(g1413, g1414);
    let g1454 = circuit_add(g1413, g1414);
    let g1455 = circuit_add(g1120, g1453);
    let g1456 = circuit_add(g1122, g1454);
    let g1457 = circuit_sub(g1423, g1424);
    let g1458 = circuit_add(g1423, g1424);
    let g1459 = circuit_add(g1171, g1457);
    let g1460 = circuit_add(g1172, g1458);
    let g1461 = circuit_sub(g1433, g1434);
    let g1462 = circuit_add(g1433, g1434);
    let g1463 = circuit_add(g1229, g1461);
    let g1464 = circuit_add(g1230, g1462);
    let g1465 = circuit_sub(g1443, g1444);
    let g1466 = circuit_add(g1443, g1444);
    let g1467 = circuit_add(g1287, g1465);
    let g1468 = circuit_add(g1288, g1466);
    let g1469 = circuit_sub(g1450, g1452);
    let g1470 = circuit_add(g1450, g1452);
    let g1471 = circuit_add(g1345, g1469);
    let g1472 = circuit_add(g1346, g1470);
    let outputs = (g1455, g1456, g1459, g1460, g1463, g1464, g1467, g1468, g1471, g1472, g1403, g1404)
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
    let o0 = outputs.get_output(g1455);
    let o1 = outputs.get_output(g1456);
    let o2 = outputs.get_output(g1459);
    let o3 = outputs.get_output(g1460);
    let o4 = outputs.get_output(g1463);
    let o5 = outputs.get_output(g1464);
    let o6 = outputs.get_output(g1467);
    let o7 = outputs.get_output(g1468);
    let o8 = outputs.get_output(g1471);
    let o9 = outputs.get_output(g1472);
    let o10 = outputs.get_output(g1403);
    let o11 = outputs.get_output(g1404);
    F12 { c0: F2 { a: o0, b: o1 }, c1: F2 { a: o2, b: o3 }, c2: F2 { a: o4, b: o5 }, c3: F2 { a: o6, b: o7 }, c4: F2 { a: o8, b: o9 }, c5: F2 { a: o10, b: o11 } }
}
#[inline(never)]
fn miller_dbl(f: F12, t: G2, p: G1) -> (F12, G2) {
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
    let g18 = circuit_add(g5, g6);
    let g19 = circuit_add(g13, g15);
    let g20 = circuit_mul(g18, g19);
    let g21 = circuit_sub(g16, g17);
    let g22 = circuit_sub(g20, g16);
    let g23 = circuit_sub(g22, g17);
    let g24 = circuit_mul(g21, g23);
    let g25 = circuit_add(g21, g23);
    let g26 = circuit_sub(g21, g23);
    let g27 = circuit_mul(g25, g26);
    let g28 = circuit_add(g24, g24);
    let g29 = circuit_sub(g27, in12);
    let g30 = circuit_sub(g28, in13);
    let g31 = circuit_sub(g29, in12);
    let g32 = circuit_sub(g30, in13);
    let g33 = circuit_sub(in12, g31);
    let g34 = circuit_sub(in13, g32);
    let g35 = circuit_mul(g21, g33);
    let g36 = circuit_mul(g23, g34);
    let g37 = circuit_add(g21, g23);
    let g38 = circuit_add(g33, g34);
    let g39 = circuit_mul(g37, g38);
    let g40 = circuit_sub(g35, g36);
    let g41 = circuit_sub(g39, g35);
    let g42 = circuit_sub(g41, g36);
    let g43 = circuit_sub(g40, in14);
    let g44 = circuit_sub(g42, in15);
    let g45 = circuit_mul(in0, in1);
    let g46 = circuit_add(in0, in1);
    let g47 = circuit_sub(in0, in1);
    let g48 = circuit_mul(g46, g47);
    let g49 = circuit_add(g45, g45);
    let g50 = circuit_mul(in0, in2);
    let g51 = circuit_mul(in1, in3);
    let g52 = circuit_add(in0, in1);
    let g53 = circuit_add(in2, in3);
    let g54 = circuit_mul(g52, g53);
    let g55 = circuit_sub(g50, g51);
    let g56 = circuit_sub(g54, g50);
    let g57 = circuit_sub(g56, g51);
    let g58 = circuit_add(g55, g55);
    let g59 = circuit_add(g57, g57);
    let g60 = circuit_mul(in0, in4);
    let g61 = circuit_mul(in1, in5);
    let g62 = circuit_add(in0, in1);
    let g63 = circuit_add(in4, in5);
    let g64 = circuit_mul(g62, g63);
    let g65 = circuit_sub(g60, g61);
    let g66 = circuit_sub(g64, g60);
    let g67 = circuit_sub(g66, g61);
    let g68 = circuit_add(g65, g65);
    let g69 = circuit_add(g67, g67);
    let g70 = circuit_mul(in0, in6);
    let g71 = circuit_mul(in1, in7);
    let g72 = circuit_add(in0, in1);
    let g73 = circuit_add(in6, in7);
    let g74 = circuit_mul(g72, g73);
    let g75 = circuit_sub(g70, g71);
    let g76 = circuit_sub(g74, g70);
    let g77 = circuit_sub(g76, g71);
    let g78 = circuit_add(g75, g75);
    let g79 = circuit_add(g77, g77);
    let g80 = circuit_mul(in0, in8);
    let g81 = circuit_mul(in1, in9);
    let g82 = circuit_add(in0, in1);
    let g83 = circuit_add(in8, in9);
    let g84 = circuit_mul(g82, g83);
    let g85 = circuit_sub(g80, g81);
    let g86 = circuit_sub(g84, g80);
    let g87 = circuit_sub(g86, g81);
    let g88 = circuit_add(g85, g85);
    let g89 = circuit_add(g87, g87);
    let g90 = circuit_mul(in0, in10);
    let g91 = circuit_mul(in1, in11);
    let g92 = circuit_add(in0, in1);
    let g93 = circuit_add(in10, in11);
    let g94 = circuit_mul(g92, g93);
    let g95 = circuit_sub(g90, g91);
    let g96 = circuit_sub(g94, g90);
    let g97 = circuit_sub(g96, g91);
    let g98 = circuit_add(g95, g95);
    let g99 = circuit_add(g97, g97);
    let g100 = circuit_mul(in2, in3);
    let g101 = circuit_add(in2, in3);
    let g102 = circuit_sub(in2, in3);
    let g103 = circuit_mul(g101, g102);
    let g104 = circuit_add(g100, g100);
    let g105 = circuit_add(g68, g103);
    let g106 = circuit_add(g69, g104);
    let g107 = circuit_mul(in2, in4);
    let g108 = circuit_mul(in3, in5);
    let g109 = circuit_add(in2, in3);
    let g110 = circuit_add(in4, in5);
    let g111 = circuit_mul(g109, g110);
    let g112 = circuit_sub(g107, g108);
    let g113 = circuit_sub(g111, g107);
    let g114 = circuit_sub(g113, g108);
    let g115 = circuit_add(g112, g112);
    let g116 = circuit_add(g114, g114);
    let g117 = circuit_add(g78, g115);
    let g118 = circuit_add(g79, g116);
    let g119 = circuit_mul(in2, in6);
    let g120 = circuit_mul(in3, in7);
    let g121 = circuit_add(in2, in3);
    let g122 = circuit_add(in6, in7);
    let g123 = circuit_mul(g121, g122);
    let g124 = circuit_sub(g119, g120);
    let g125 = circuit_sub(g123, g119);
    let g126 = circuit_sub(g125, g120);
    let g127 = circuit_add(g124, g124);
    let g128 = circuit_add(g126, g126);
    let g129 = circuit_add(g88, g127);
    let g130 = circuit_add(g89, g128);
    let g131 = circuit_mul(in2, in8);
    let g132 = circuit_mul(in3, in9);
    let g133 = circuit_add(in2, in3);
    let g134 = circuit_add(in8, in9);
    let g135 = circuit_mul(g133, g134);
    let g136 = circuit_sub(g131, g132);
    let g137 = circuit_sub(g135, g131);
    let g138 = circuit_sub(g137, g132);
    let g139 = circuit_add(g136, g136);
    let g140 = circuit_add(g138, g138);
    let g141 = circuit_add(g98, g139);
    let g142 = circuit_add(g99, g140);
    let g143 = circuit_mul(in2, in10);
    let g144 = circuit_mul(in3, in11);
    let g145 = circuit_add(in2, in3);
    let g146 = circuit_add(in10, in11);
    let g147 = circuit_mul(g145, g146);
    let g148 = circuit_sub(g143, g144);
    let g149 = circuit_sub(g147, g143);
    let g150 = circuit_sub(g149, g144);
    let g151 = circuit_add(g148, g148);
    let g152 = circuit_add(g150, g150);
    let g153 = circuit_mul(in4, in5);
    let g154 = circuit_add(in4, in5);
    let g155 = circuit_sub(in4, in5);
    let g156 = circuit_mul(g154, g155);
    let g157 = circuit_add(g153, g153);
    let g158 = circuit_add(g129, g156);
    let g159 = circuit_add(g130, g157);
    let g160 = circuit_mul(in4, in6);
    let g161 = circuit_mul(in5, in7);
    let g162 = circuit_add(in4, in5);
    let g163 = circuit_add(in6, in7);
    let g164 = circuit_mul(g162, g163);
    let g165 = circuit_sub(g160, g161);
    let g166 = circuit_sub(g164, g160);
    let g167 = circuit_sub(g166, g161);
    let g168 = circuit_add(g165, g165);
    let g169 = circuit_add(g167, g167);
    let g170 = circuit_add(g141, g168);
    let g171 = circuit_add(g142, g169);
    let g172 = circuit_mul(in4, in8);
    let g173 = circuit_mul(in5, in9);
    let g174 = circuit_add(in4, in5);
    let g175 = circuit_add(in8, in9);
    let g176 = circuit_mul(g174, g175);
    let g177 = circuit_sub(g172, g173);
    let g178 = circuit_sub(g176, g172);
    let g179 = circuit_sub(g178, g173);
    let g180 = circuit_add(g177, g177);
    let g181 = circuit_add(g179, g179);
    let g182 = circuit_add(g151, g180);
    let g183 = circuit_add(g152, g181);
    let g184 = circuit_mul(in4, in10);
    let g185 = circuit_mul(in5, in11);
    let g186 = circuit_add(in4, in5);
    let g187 = circuit_add(in10, in11);
    let g188 = circuit_mul(g186, g187);
    let g189 = circuit_sub(g184, g185);
    let g190 = circuit_sub(g188, g184);
    let g191 = circuit_sub(g190, g185);
    let g192 = circuit_add(g189, g189);
    let g193 = circuit_add(g191, g191);
    let g194 = circuit_mul(in6, in7);
    let g195 = circuit_add(in6, in7);
    let g196 = circuit_sub(in6, in7);
    let g197 = circuit_mul(g195, g196);
    let g198 = circuit_add(g194, g194);
    let g199 = circuit_add(g182, g197);
    let g200 = circuit_add(g183, g198);
    let g201 = circuit_mul(in6, in8);
    let g202 = circuit_mul(in7, in9);
    let g203 = circuit_add(in6, in7);
    let g204 = circuit_add(in8, in9);
    let g205 = circuit_mul(g203, g204);
    let g206 = circuit_sub(g201, g202);
    let g207 = circuit_sub(g205, g201);
    let g208 = circuit_sub(g207, g202);
    let g209 = circuit_add(g206, g206);
    let g210 = circuit_add(g208, g208);
    let g211 = circuit_add(g192, g209);
    let g212 = circuit_add(g193, g210);
    let g213 = circuit_mul(in6, in10);
    let g214 = circuit_mul(in7, in11);
    let g215 = circuit_add(in6, in7);
    let g216 = circuit_add(in10, in11);
    let g217 = circuit_mul(g215, g216);
    let g218 = circuit_sub(g213, g214);
    let g219 = circuit_sub(g217, g213);
    let g220 = circuit_sub(g219, g214);
    let g221 = circuit_add(g218, g218);
    let g222 = circuit_add(g220, g220);
    let g223 = circuit_mul(in8, in9);
    let g224 = circuit_add(in8, in9);
    let g225 = circuit_sub(in8, in9);
    let g226 = circuit_mul(g224, g225);
    let g227 = circuit_add(g223, g223);
    let g228 = circuit_add(g221, g226);
    let g229 = circuit_add(g222, g227);
    let g230 = circuit_mul(in8, in10);
    let g231 = circuit_mul(in9, in11);
    let g232 = circuit_add(in8, in9);
    let g233 = circuit_add(in10, in11);
    let g234 = circuit_mul(g232, g233);
    let g235 = circuit_sub(g230, g231);
    let g236 = circuit_sub(g234, g230);
    let g237 = circuit_sub(g236, g231);
    let g238 = circuit_add(g235, g235);
    let g239 = circuit_add(g237, g237);
    let g240 = circuit_mul(in10, in11);
    let g241 = circuit_add(in10, in11);
    let g242 = circuit_sub(in10, in11);
    let g243 = circuit_mul(g241, g242);
    let g244 = circuit_add(g240, g240);
    let g245 = circuit_sub(g199, g200);
    let g246 = circuit_add(g199, g200);
    let g247 = circuit_add(g48, g245);
    let g248 = circuit_add(g49, g246);
    let g249 = circuit_sub(g211, g212);
    let g250 = circuit_add(g211, g212);
    let g251 = circuit_add(g58, g249);
    let g252 = circuit_add(g59, g250);
    let g253 = circuit_sub(g228, g229);
    let g254 = circuit_add(g228, g229);
    let g255 = circuit_add(g105, g253);
    let g256 = circuit_add(g106, g254);
    let g257 = circuit_sub(g238, g239);
    let g258 = circuit_add(g238, g239);
    let g259 = circuit_add(g117, g257);
    let g260 = circuit_add(g118, g258);
    let g261 = circuit_sub(g243, g244);
    let g262 = circuit_add(g243, g244);
    let g263 = circuit_add(g158, g261);
    let g264 = circuit_add(g159, g262);
    let g265 = circuit_mul(g21, in12);
    let g266 = circuit_mul(g23, in13);
    let g267 = circuit_add(g21, g23);
    let g268 = circuit_add(in12, in13);
    let g269 = circuit_mul(g267, g268);
    let g270 = circuit_sub(g265, g266);
    let g271 = circuit_sub(g269, g265);
    let g272 = circuit_sub(g271, g266);
    let g273 = circuit_sub(g270, in14);
    let g274 = circuit_sub(g272, in15);
    let g275 = circuit_mul(g21, in16);
    let g276 = circuit_mul(g23, in16);
    let g277 = circuit_sub(in19, g275);
    let g278 = circuit_sub(in19, g276);
    let g279 = circuit_mul(g247, g273);
    let g280 = circuit_mul(g248, g274);
    let g281 = circuit_add(g247, g248);
    let g282 = circuit_add(g273, g274);
    let g283 = circuit_mul(g281, g282);
    let g284 = circuit_sub(g279, g280);
    let g285 = circuit_sub(g283, g279);
    let g286 = circuit_sub(g285, g280);
    let g287 = circuit_mul(g247, g277);
    let g288 = circuit_mul(g248, g278);
    let g289 = circuit_add(g247, g248);
    let g290 = circuit_add(g277, g278);
    let g291 = circuit_mul(g289, g290);
    let g292 = circuit_sub(g287, g288);
    let g293 = circuit_sub(g291, g287);
    let g294 = circuit_sub(g293, g288);
    let g295 = circuit_mul(g247, in17);
    let g296 = circuit_mul(g248, in19);
    let g297 = circuit_add(g247, g248);
    let g298 = circuit_add(in17, in19);
    let g299 = circuit_mul(g297, g298);
    let g300 = circuit_sub(g295, g296);
    let g301 = circuit_sub(g299, g295);
    let g302 = circuit_sub(g301, g296);
    let g303 = circuit_mul(g251, g273);
    let g304 = circuit_mul(g252, g274);
    let g305 = circuit_add(g251, g252);
    let g306 = circuit_add(g273, g274);
    let g307 = circuit_mul(g305, g306);
    let g308 = circuit_sub(g303, g304);
    let g309 = circuit_sub(g307, g303);
    let g310 = circuit_sub(g309, g304);
    let g311 = circuit_mul(g251, g277);
    let g312 = circuit_mul(g252, g278);
    let g313 = circuit_add(g251, g252);
    let g314 = circuit_add(g277, g278);
    let g315 = circuit_mul(g313, g314);
    let g316 = circuit_sub(g311, g312);
    let g317 = circuit_sub(g315, g311);
    let g318 = circuit_sub(g317, g312);
    let g319 = circuit_add(g300, g316);
    let g320 = circuit_add(g302, g318);
    let g321 = circuit_mul(g251, in17);
    let g322 = circuit_mul(g252, in19);
    let g323 = circuit_add(g251, g252);
    let g324 = circuit_add(in17, in19);
    let g325 = circuit_mul(g323, g324);
    let g326 = circuit_sub(g321, g322);
    let g327 = circuit_sub(g325, g321);
    let g328 = circuit_sub(g327, g322);
    let g329 = circuit_mul(g255, g273);
    let g330 = circuit_mul(g256, g274);
    let g331 = circuit_add(g255, g256);
    let g332 = circuit_add(g273, g274);
    let g333 = circuit_mul(g331, g332);
    let g334 = circuit_sub(g329, g330);
    let g335 = circuit_sub(g333, g329);
    let g336 = circuit_sub(g335, g330);
    let g337 = circuit_add(g292, g334);
    let g338 = circuit_add(g294, g336);
    let g339 = circuit_mul(g255, g277);
    let g340 = circuit_mul(g256, g278);
    let g341 = circuit_add(g255, g256);
    let g342 = circuit_add(g277, g278);
    let g343 = circuit_mul(g341, g342);
    let g344 = circuit_sub(g339, g340);
    let g345 = circuit_sub(g343, g339);
    let g346 = circuit_sub(g345, g340);
    let g347 = circuit_add(g326, g344);
    let g348 = circuit_add(g328, g346);
    let g349 = circuit_mul(g255, in17);
    let g350 = circuit_mul(g256, in19);
    let g351 = circuit_add(g255, g256);
    let g352 = circuit_add(in17, in19);
    let g353 = circuit_mul(g351, g352);
    let g354 = circuit_sub(g349, g350);
    let g355 = circuit_sub(g353, g349);
    let g356 = circuit_sub(g355, g350);
    let g357 = circuit_mul(g259, g273);
    let g358 = circuit_mul(g260, g274);
    let g359 = circuit_add(g259, g260);
    let g360 = circuit_add(g273, g274);
    let g361 = circuit_mul(g359, g360);
    let g362 = circuit_sub(g357, g358);
    let g363 = circuit_sub(g361, g357);
    let g364 = circuit_sub(g363, g358);
    let g365 = circuit_add(g319, g362);
    let g366 = circuit_add(g320, g364);
    let g367 = circuit_mul(g259, g277);
    let g368 = circuit_mul(g260, g278);
    let g369 = circuit_add(g259, g260);
    let g370 = circuit_add(g277, g278);
    let g371 = circuit_mul(g369, g370);
    let g372 = circuit_sub(g367, g368);
    let g373 = circuit_sub(g371, g367);
    let g374 = circuit_sub(g373, g368);
    let g375 = circuit_add(g354, g372);
    let g376 = circuit_add(g356, g374);
    let g377 = circuit_mul(g259, in17);
    let g378 = circuit_mul(g260, in19);
    let g379 = circuit_add(g259, g260);
    let g380 = circuit_add(in17, in19);
    let g381 = circuit_mul(g379, g380);
    let g382 = circuit_sub(g377, g378);
    let g383 = circuit_sub(g381, g377);
    let g384 = circuit_sub(g383, g378);
    let g385 = circuit_mul(g263, g273);
    let g386 = circuit_mul(g264, g274);
    let g387 = circuit_add(g263, g264);
    let g388 = circuit_add(g273, g274);
    let g389 = circuit_mul(g387, g388);
    let g390 = circuit_sub(g385, g386);
    let g391 = circuit_sub(g389, g385);
    let g392 = circuit_sub(g391, g386);
    let g393 = circuit_add(g347, g390);
    let g394 = circuit_add(g348, g392);
    let g395 = circuit_mul(g263, g277);
    let g396 = circuit_mul(g264, g278);
    let g397 = circuit_add(g263, g264);
    let g398 = circuit_add(g277, g278);
    let g399 = circuit_mul(g397, g398);
    let g400 = circuit_sub(g395, g396);
    let g401 = circuit_sub(g399, g395);
    let g402 = circuit_sub(g401, g396);
    let g403 = circuit_add(g382, g400);
    let g404 = circuit_add(g384, g402);
    let g405 = circuit_mul(g263, in17);
    let g406 = circuit_mul(g264, in19);
    let g407 = circuit_add(g263, g264);
    let g408 = circuit_add(in17, in19);
    let g409 = circuit_mul(g407, g408);
    let g410 = circuit_sub(g405, g406);
    let g411 = circuit_sub(g409, g405);
    let g412 = circuit_sub(g411, g406);
    let g413 = circuit_mul(g170, g273);
    let g414 = circuit_mul(g171, g274);
    let g415 = circuit_add(g170, g171);
    let g416 = circuit_add(g273, g274);
    let g417 = circuit_mul(g415, g416);
    let g418 = circuit_sub(g413, g414);
    let g419 = circuit_sub(g417, g413);
    let g420 = circuit_sub(g419, g414);
    let g421 = circuit_add(g375, g418);
    let g422 = circuit_add(g376, g420);
    let g423 = circuit_mul(g170, g277);
    let g424 = circuit_mul(g171, g278);
    let g425 = circuit_add(g170, g171);
    let g426 = circuit_add(g277, g278);
    let g427 = circuit_mul(g425, g426);
    let g428 = circuit_sub(g423, g424);
    let g429 = circuit_sub(g427, g423);
    let g430 = circuit_sub(g429, g424);
    let g431 = circuit_add(g410, g428);
    let g432 = circuit_add(g412, g430);
    let g433 = circuit_mul(g170, in17);
    let g434 = circuit_mul(g171, in19);
    let g435 = circuit_add(g170, g171);
    let g436 = circuit_add(in17, in19);
    let g437 = circuit_mul(g435, g436);
    let g438 = circuit_sub(g433, g434);
    let g439 = circuit_sub(g437, g433);
    let g440 = circuit_sub(g439, g434);
    let g441 = circuit_sub(g403, g404);
    let g442 = circuit_add(g403, g404);
    let g443 = circuit_add(g284, g441);
    let g444 = circuit_add(g286, g442);
    let g445 = circuit_sub(g431, g432);
    let g446 = circuit_add(g431, g432);
    let g447 = circuit_add(g308, g445);
    let g448 = circuit_add(g310, g446);
    let g449 = circuit_sub(g438, g440);
    let g450 = circuit_add(g438, g440);
    let g451 = circuit_add(g337, g449);
    let g452 = circuit_add(g338, g450);
    let outputs = (g443, g444, g447, g448, g451, g452, g365, g366, g393, g394, g421, g422, g31, g32, g43, g44)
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
    let o0 = outputs.get_output(g443);
    let o1 = outputs.get_output(g444);
    let o2 = outputs.get_output(g447);
    let o3 = outputs.get_output(g448);
    let o4 = outputs.get_output(g451);
    let o5 = outputs.get_output(g452);
    let o6 = outputs.get_output(g365);
    let o7 = outputs.get_output(g366);
    let o8 = outputs.get_output(g393);
    let o9 = outputs.get_output(g394);
    let o10 = outputs.get_output(g421);
    let o11 = outputs.get_output(g422);
    let o12 = outputs.get_output(g31);
    let o13 = outputs.get_output(g32);
    let o14 = outputs.get_output(g43);
    let o15 = outputs.get_output(g44);
    (F12 { c0: F2 { a: o0, b: o1 }, c1: F2 { a: o2, b: o3 }, c2: F2 { a: o4, b: o5 }, c3: F2 { a: o6, b: o7 }, c4: F2 { a: o8, b: o9 }, c5: F2 { a: o10, b: o11 } }, G2 { x: F2 { a: o12, b: o13 }, y: F2 { a: o14, b: o15 } })
}
#[inline(never)]
fn miller_add(f: F12, t: G2, q: G2, p: G1) -> (F12, G2) {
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
    let g13 = circuit_add(g0, g1);
    let g14 = circuit_add(g8, g10);
    let g15 = circuit_mul(g13, g14);
    let g16 = circuit_sub(g11, g12);
    let g17 = circuit_sub(g15, g11);
    let g18 = circuit_sub(g17, g12);
    let g19 = circuit_mul(g16, g18);
    let g20 = circuit_add(g16, g18);
    let g21 = circuit_sub(g16, g18);
    let g22 = circuit_mul(g20, g21);
    let g23 = circuit_add(g19, g19);
    let g24 = circuit_sub(g22, in12);
    let g25 = circuit_sub(g23, in13);
    let g26 = circuit_sub(g24, in16);
    let g27 = circuit_sub(g25, in17);
    let g28 = circuit_sub(in12, g26);
    let g29 = circuit_sub(in13, g27);
    let g30 = circuit_mul(g16, g28);
    let g31 = circuit_mul(g18, g29);
    let g32 = circuit_add(g16, g18);
    let g33 = circuit_add(g28, g29);
    let g34 = circuit_mul(g32, g33);
    let g35 = circuit_sub(g30, g31);
    let g36 = circuit_sub(g34, g30);
    let g37 = circuit_sub(g36, g31);
    let g38 = circuit_sub(g35, in14);
    let g39 = circuit_sub(g37, in15);
    let g40 = circuit_mul(g16, in12);
    let g41 = circuit_mul(g18, in13);
    let g42 = circuit_add(g16, g18);
    let g43 = circuit_add(in12, in13);
    let g44 = circuit_mul(g42, g43);
    let g45 = circuit_sub(g40, g41);
    let g46 = circuit_sub(g44, g40);
    let g47 = circuit_sub(g46, g41);
    let g48 = circuit_sub(g45, in14);
    let g49 = circuit_sub(g47, in15);
    let g50 = circuit_mul(g16, in20);
    let g51 = circuit_mul(g18, in20);
    let g52 = circuit_sub(in22, g50);
    let g53 = circuit_sub(in22, g51);
    let g54 = circuit_mul(in0, g48);
    let g55 = circuit_mul(in1, g49);
    let g56 = circuit_add(in0, in1);
    let g57 = circuit_add(g48, g49);
    let g58 = circuit_mul(g56, g57);
    let g59 = circuit_sub(g54, g55);
    let g60 = circuit_sub(g58, g54);
    let g61 = circuit_sub(g60, g55);
    let g62 = circuit_mul(in0, g52);
    let g63 = circuit_mul(in1, g53);
    let g64 = circuit_add(in0, in1);
    let g65 = circuit_add(g52, g53);
    let g66 = circuit_mul(g64, g65);
    let g67 = circuit_sub(g62, g63);
    let g68 = circuit_sub(g66, g62);
    let g69 = circuit_sub(g68, g63);
    let g70 = circuit_mul(in0, in21);
    let g71 = circuit_mul(in1, in22);
    let g72 = circuit_add(in0, in1);
    let g73 = circuit_add(in21, in22);
    let g74 = circuit_mul(g72, g73);
    let g75 = circuit_sub(g70, g71);
    let g76 = circuit_sub(g74, g70);
    let g77 = circuit_sub(g76, g71);
    let g78 = circuit_mul(in2, g48);
    let g79 = circuit_mul(in3, g49);
    let g80 = circuit_add(in2, in3);
    let g81 = circuit_add(g48, g49);
    let g82 = circuit_mul(g80, g81);
    let g83 = circuit_sub(g78, g79);
    let g84 = circuit_sub(g82, g78);
    let g85 = circuit_sub(g84, g79);
    let g86 = circuit_mul(in2, g52);
    let g87 = circuit_mul(in3, g53);
    let g88 = circuit_add(in2, in3);
    let g89 = circuit_add(g52, g53);
    let g90 = circuit_mul(g88, g89);
    let g91 = circuit_sub(g86, g87);
    let g92 = circuit_sub(g90, g86);
    let g93 = circuit_sub(g92, g87);
    let g94 = circuit_add(g75, g91);
    let g95 = circuit_add(g77, g93);
    let g96 = circuit_mul(in2, in21);
    let g97 = circuit_mul(in3, in22);
    let g98 = circuit_add(in2, in3);
    let g99 = circuit_add(in21, in22);
    let g100 = circuit_mul(g98, g99);
    let g101 = circuit_sub(g96, g97);
    let g102 = circuit_sub(g100, g96);
    let g103 = circuit_sub(g102, g97);
    let g104 = circuit_mul(in4, g48);
    let g105 = circuit_mul(in5, g49);
    let g106 = circuit_add(in4, in5);
    let g107 = circuit_add(g48, g49);
    let g108 = circuit_mul(g106, g107);
    let g109 = circuit_sub(g104, g105);
    let g110 = circuit_sub(g108, g104);
    let g111 = circuit_sub(g110, g105);
    let g112 = circuit_add(g67, g109);
    let g113 = circuit_add(g69, g111);
    let g114 = circuit_mul(in4, g52);
    let g115 = circuit_mul(in5, g53);
    let g116 = circuit_add(in4, in5);
    let g117 = circuit_add(g52, g53);
    let g118 = circuit_mul(g116, g117);
    let g119 = circuit_sub(g114, g115);
    let g120 = circuit_sub(g118, g114);
    let g121 = circuit_sub(g120, g115);
    let g122 = circuit_add(g101, g119);
    let g123 = circuit_add(g103, g121);
    let g124 = circuit_mul(in4, in21);
    let g125 = circuit_mul(in5, in22);
    let g126 = circuit_add(in4, in5);
    let g127 = circuit_add(in21, in22);
    let g128 = circuit_mul(g126, g127);
    let g129 = circuit_sub(g124, g125);
    let g130 = circuit_sub(g128, g124);
    let g131 = circuit_sub(g130, g125);
    let g132 = circuit_mul(in6, g48);
    let g133 = circuit_mul(in7, g49);
    let g134 = circuit_add(in6, in7);
    let g135 = circuit_add(g48, g49);
    let g136 = circuit_mul(g134, g135);
    let g137 = circuit_sub(g132, g133);
    let g138 = circuit_sub(g136, g132);
    let g139 = circuit_sub(g138, g133);
    let g140 = circuit_add(g94, g137);
    let g141 = circuit_add(g95, g139);
    let g142 = circuit_mul(in6, g52);
    let g143 = circuit_mul(in7, g53);
    let g144 = circuit_add(in6, in7);
    let g145 = circuit_add(g52, g53);
    let g146 = circuit_mul(g144, g145);
    let g147 = circuit_sub(g142, g143);
    let g148 = circuit_sub(g146, g142);
    let g149 = circuit_sub(g148, g143);
    let g150 = circuit_add(g129, g147);
    let g151 = circuit_add(g131, g149);
    let g152 = circuit_mul(in6, in21);
    let g153 = circuit_mul(in7, in22);
    let g154 = circuit_add(in6, in7);
    let g155 = circuit_add(in21, in22);
    let g156 = circuit_mul(g154, g155);
    let g157 = circuit_sub(g152, g153);
    let g158 = circuit_sub(g156, g152);
    let g159 = circuit_sub(g158, g153);
    let g160 = circuit_mul(in8, g48);
    let g161 = circuit_mul(in9, g49);
    let g162 = circuit_add(in8, in9);
    let g163 = circuit_add(g48, g49);
    let g164 = circuit_mul(g162, g163);
    let g165 = circuit_sub(g160, g161);
    let g166 = circuit_sub(g164, g160);
    let g167 = circuit_sub(g166, g161);
    let g168 = circuit_add(g122, g165);
    let g169 = circuit_add(g123, g167);
    let g170 = circuit_mul(in8, g52);
    let g171 = circuit_mul(in9, g53);
    let g172 = circuit_add(in8, in9);
    let g173 = circuit_add(g52, g53);
    let g174 = circuit_mul(g172, g173);
    let g175 = circuit_sub(g170, g171);
    let g176 = circuit_sub(g174, g170);
    let g177 = circuit_sub(g176, g171);
    let g178 = circuit_add(g157, g175);
    let g179 = circuit_add(g159, g177);
    let g180 = circuit_mul(in8, in21);
    let g181 = circuit_mul(in9, in22);
    let g182 = circuit_add(in8, in9);
    let g183 = circuit_add(in21, in22);
    let g184 = circuit_mul(g182, g183);
    let g185 = circuit_sub(g180, g181);
    let g186 = circuit_sub(g184, g180);
    let g187 = circuit_sub(g186, g181);
    let g188 = circuit_mul(in10, g48);
    let g189 = circuit_mul(in11, g49);
    let g190 = circuit_add(in10, in11);
    let g191 = circuit_add(g48, g49);
    let g192 = circuit_mul(g190, g191);
    let g193 = circuit_sub(g188, g189);
    let g194 = circuit_sub(g192, g188);
    let g195 = circuit_sub(g194, g189);
    let g196 = circuit_add(g150, g193);
    let g197 = circuit_add(g151, g195);
    let g198 = circuit_mul(in10, g52);
    let g199 = circuit_mul(in11, g53);
    let g200 = circuit_add(in10, in11);
    let g201 = circuit_add(g52, g53);
    let g202 = circuit_mul(g200, g201);
    let g203 = circuit_sub(g198, g199);
    let g204 = circuit_sub(g202, g198);
    let g205 = circuit_sub(g204, g199);
    let g206 = circuit_add(g185, g203);
    let g207 = circuit_add(g187, g205);
    let g208 = circuit_mul(in10, in21);
    let g209 = circuit_mul(in11, in22);
    let g210 = circuit_add(in10, in11);
    let g211 = circuit_add(in21, in22);
    let g212 = circuit_mul(g210, g211);
    let g213 = circuit_sub(g208, g209);
    let g214 = circuit_sub(g212, g208);
    let g215 = circuit_sub(g214, g209);
    let g216 = circuit_sub(g178, g179);
    let g217 = circuit_add(g178, g179);
    let g218 = circuit_add(g59, g216);
    let g219 = circuit_add(g61, g217);
    let g220 = circuit_sub(g206, g207);
    let g221 = circuit_add(g206, g207);
    let g222 = circuit_add(g83, g220);
    let g223 = circuit_add(g85, g221);
    let g224 = circuit_sub(g213, g215);
    let g225 = circuit_add(g213, g215);
    let g226 = circuit_add(g112, g224);
    let g227 = circuit_add(g113, g225);
    let outputs = (g218, g219, g222, g223, g226, g227, g140, g141, g168, g169, g196, g197, g26, g27, g38, g39)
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
    let o0 = outputs.get_output(g218);
    let o1 = outputs.get_output(g219);
    let o2 = outputs.get_output(g222);
    let o3 = outputs.get_output(g223);
    let o4 = outputs.get_output(g226);
    let o5 = outputs.get_output(g227);
    let o6 = outputs.get_output(g140);
    let o7 = outputs.get_output(g141);
    let o8 = outputs.get_output(g168);
    let o9 = outputs.get_output(g169);
    let o10 = outputs.get_output(g196);
    let o11 = outputs.get_output(g197);
    let o12 = outputs.get_output(g26);
    let o13 = outputs.get_output(g27);
    let o14 = outputs.get_output(g38);
    let o15 = outputs.get_output(g39);
    (F12 { c0: F2 { a: o0, b: o1 }, c1: F2 { a: o2, b: o3 }, c2: F2 { a: o4, b: o5 }, c3: F2 { a: o6, b: o7 }, c4: F2 { a: o8, b: o9 }, c5: F2 { a: o10, b: o11 } }, G2 { x: F2 { a: o12, b: o13 }, y: F2 { a: o14, b: o15 } })
}
#[inline(never)]
fn g2_dbl(t: G2) -> G2 {
    core::internal::revoke_ap_tracking();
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
    let g18 = circuit_add(g5, g6);
    let g19 = circuit_add(g13, g15);
    let g20 = circuit_mul(g18, g19);
    let g21 = circuit_sub(g16, g17);
    let g22 = circuit_sub(g20, g16);
    let g23 = circuit_sub(g22, g17);
    let g24 = circuit_mul(g21, g23);
    let g25 = circuit_add(g21, g23);
    let g26 = circuit_sub(g21, g23);
    let g27 = circuit_mul(g25, g26);
    let g28 = circuit_add(g24, g24);
    let g29 = circuit_sub(g27, in0);
    let g30 = circuit_sub(g28, in1);
    let g31 = circuit_sub(g29, in0);
    let g32 = circuit_sub(g30, in1);
    let g33 = circuit_sub(in0, g31);
    let g34 = circuit_sub(in1, g32);
    let g35 = circuit_mul(g21, g33);
    let g36 = circuit_mul(g23, g34);
    let g37 = circuit_add(g21, g23);
    let g38 = circuit_add(g33, g34);
    let g39 = circuit_mul(g37, g38);
    let g40 = circuit_sub(g35, g36);
    let g41 = circuit_sub(g39, g35);
    let g42 = circuit_sub(g41, g36);
    let g43 = circuit_sub(g40, in2);
    let g44 = circuit_sub(g42, in3);
    let outputs = (g31, g32, g43, g44)
        .new_inputs()
        .next(t.x.a)
        .next(t.x.b)
        .next(t.y.a)
        .next(t.y.b)
        .next(u384 { limb0: 0x3, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .next(u384 { limb0: 0x0, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g31);
    let o1 = outputs.get_output(g32);
    let o2 = outputs.get_output(g43);
    let o3 = outputs.get_output(g44);
    G2 { x: F2 { a: o0, b: o1 }, y: F2 { a: o2, b: o3 } }
}
#[inline(never)]
fn g2_add_distinct(t: G2, q: G2) -> G2 {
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
    let g13 = circuit_add(g0, g1);
    let g14 = circuit_add(g8, g10);
    let g15 = circuit_mul(g13, g14);
    let g16 = circuit_sub(g11, g12);
    let g17 = circuit_sub(g15, g11);
    let g18 = circuit_sub(g17, g12);
    let g19 = circuit_mul(g16, g18);
    let g20 = circuit_add(g16, g18);
    let g21 = circuit_sub(g16, g18);
    let g22 = circuit_mul(g20, g21);
    let g23 = circuit_add(g19, g19);
    let g24 = circuit_sub(g22, in0);
    let g25 = circuit_sub(g23, in1);
    let g26 = circuit_sub(g24, in4);
    let g27 = circuit_sub(g25, in5);
    let g28 = circuit_sub(in0, g26);
    let g29 = circuit_sub(in1, g27);
    let g30 = circuit_mul(g16, g28);
    let g31 = circuit_mul(g18, g29);
    let g32 = circuit_add(g16, g18);
    let g33 = circuit_add(g28, g29);
    let g34 = circuit_mul(g32, g33);
    let g35 = circuit_sub(g30, g31);
    let g36 = circuit_sub(g34, g30);
    let g37 = circuit_sub(g36, g31);
    let g38 = circuit_sub(g35, in2);
    let g39 = circuit_sub(g37, in3);
    let outputs = (g26, g27, g38, g39)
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
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g26);
    let o1 = outputs.get_output(g27);
    let o2 = outputs.get_output(g38);
    let o3 = outputs.get_output(g39);
    G2 { x: F2 { a: o0, b: o1 }, y: F2 { a: o2, b: o3 } }
}
#[inline(never)]
fn g1_dbl(t: G1) -> G1 {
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
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g7);
    let o1 = outputs.get_output(g10);
    G1 { x: o0, y: o1 }
}
#[inline(never)]
fn g1_add_distinct(t: G1, q: G1) -> G1 {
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
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g6);
    let o1 = outputs.get_output(g9);
    G1 { x: o0, y: o1 }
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
    let g12 = circuit_add(g8, g9);
    let g13 = circuit_add(in0, in1);
    let g14 = circuit_mul(g12, g13);
    let g15 = circuit_sub(g10, g11);
    let g16 = circuit_sub(g14, g10);
    let g17 = circuit_sub(g16, g11);
    let g18 = circuit_sub(g3, g15);
    let g19 = circuit_sub(g4, g17);
    let g20 = circuit_sub(g18, in4);
    let g21 = circuit_sub(g19, in4);
    let outputs = (g20, g21)
        .new_inputs()
        .next(q.x.a)
        .next(q.x.b)
        .next(q.y.a)
        .next(q.y.b)
        .next(u384 { limb0: 0x4, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g20);
    let o1 = outputs.get_output(g21);
    F2 { a: o0, b: o1 }
}
#[inline(never)]
fn decompress(x: u384) -> (u384, u384) {
    core::internal::revoke_ap_tracking();
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let g0 = circuit_mul(in0, in0);
    let g1 = circuit_mul(g0, in0);
    let g2 = circuit_add(g1, in1);
    let g3 = circuit_mul(g2, g2);
    let g4 = circuit_mul(g3, g2);
    let g5 = circuit_mul(g4, g4);
    let g6 = circuit_mul(g5, g5);
    let g7 = circuit_mul(g6, g2);
    let g8 = circuit_mul(g7, g7);
    let g9 = circuit_mul(g8, g8);
    let g10 = circuit_mul(g9, g9);
    let g11 = circuit_mul(g10, g10);
    let g12 = circuit_mul(g11, g11);
    let g13 = circuit_mul(g12, g12);
    let g14 = circuit_mul(g13, g13);
    let g15 = circuit_mul(g14, g14);
    let g16 = circuit_mul(g15, g15);
    let g17 = circuit_mul(g16, g2);
    let g18 = circuit_mul(g17, g17);
    let g19 = circuit_mul(g18, g18);
    let g20 = circuit_mul(g19, g19);
    let g21 = circuit_mul(g20, g20);
    let g22 = circuit_mul(g21, g2);
    let g23 = circuit_mul(g22, g22);
    let g24 = circuit_mul(g23, g23);
    let g25 = circuit_mul(g24, g24);
    let g26 = circuit_mul(g25, g25);
    let g27 = circuit_mul(g26, g2);
    let g28 = circuit_mul(g27, g27);
    let g29 = circuit_mul(g28, g2);
    let g30 = circuit_mul(g29, g29);
    let g31 = circuit_mul(g30, g2);
    let g32 = circuit_mul(g31, g31);
    let g33 = circuit_mul(g32, g2);
    let g34 = circuit_mul(g33, g33);
    let g35 = circuit_mul(g34, g34);
    let g36 = circuit_mul(g35, g2);
    let g37 = circuit_mul(g36, g36);
    let g38 = circuit_mul(g37, g37);
    let g39 = circuit_mul(g38, g2);
    let g40 = circuit_mul(g39, g39);
    let g41 = circuit_mul(g40, g40);
    let g42 = circuit_mul(g41, g41);
    let g43 = circuit_mul(g42, g42);
    let g44 = circuit_mul(g43, g2);
    let g45 = circuit_mul(g44, g44);
    let g46 = circuit_mul(g45, g2);
    let g47 = circuit_mul(g46, g46);
    let g48 = circuit_mul(g47, g2);
    let g49 = circuit_mul(g48, g48);
    let g50 = circuit_mul(g49, g49);
    let g51 = circuit_mul(g50, g50);
    let g52 = circuit_mul(g51, g2);
    let g53 = circuit_mul(g52, g52);
    let g54 = circuit_mul(g53, g53);
    let g55 = circuit_mul(g54, g2);
    let g56 = circuit_mul(g55, g55);
    let g57 = circuit_mul(g56, g2);
    let g58 = circuit_mul(g57, g57);
    let g59 = circuit_mul(g58, g2);
    let g60 = circuit_mul(g59, g59);
    let g61 = circuit_mul(g60, g2);
    let g62 = circuit_mul(g61, g61);
    let g63 = circuit_mul(g62, g2);
    let g64 = circuit_mul(g63, g63);
    let g65 = circuit_mul(g64, g2);
    let g66 = circuit_mul(g65, g65);
    let g67 = circuit_mul(g66, g2);
    let g68 = circuit_mul(g67, g67);
    let g69 = circuit_mul(g68, g2);
    let g70 = circuit_mul(g69, g69);
    let g71 = circuit_mul(g70, g2);
    let g72 = circuit_mul(g71, g71);
    let g73 = circuit_mul(g72, g2);
    let g74 = circuit_mul(g73, g73);
    let g75 = circuit_mul(g74, g74);
    let g76 = circuit_mul(g75, g75);
    let g77 = circuit_mul(g76, g2);
    let g78 = circuit_mul(g77, g77);
    let g79 = circuit_mul(g78, g2);
    let g80 = circuit_mul(g79, g79);
    let g81 = circuit_mul(g80, g80);
    let g82 = circuit_mul(g81, g2);
    let g83 = circuit_mul(g82, g82);
    let g84 = circuit_mul(g83, g83);
    let g85 = circuit_mul(g84, g84);
    let g86 = circuit_mul(g85, g2);
    let g87 = circuit_mul(g86, g86);
    let g88 = circuit_mul(g87, g2);
    let g89 = circuit_mul(g88, g88);
    let g90 = circuit_mul(g89, g89);
    let g91 = circuit_mul(g90, g2);
    let g92 = circuit_mul(g91, g91);
    let g93 = circuit_mul(g92, g92);
    let g94 = circuit_mul(g93, g93);
    let g95 = circuit_mul(g94, g2);
    let g96 = circuit_mul(g95, g95);
    let g97 = circuit_mul(g96, g96);
    let g98 = circuit_mul(g97, g97);
    let g99 = circuit_mul(g98, g2);
    let g100 = circuit_mul(g99, g99);
    let g101 = circuit_mul(g100, g100);
    let g102 = circuit_mul(g101, g2);
    let g103 = circuit_mul(g102, g102);
    let g104 = circuit_mul(g103, g2);
    let g105 = circuit_mul(g104, g104);
    let g106 = circuit_mul(g105, g105);
    let g107 = circuit_mul(g106, g106);
    let g108 = circuit_mul(g107, g107);
    let g109 = circuit_mul(g108, g2);
    let g110 = circuit_mul(g109, g109);
    let g111 = circuit_mul(g110, g2);
    let g112 = circuit_mul(g111, g111);
    let g113 = circuit_mul(g112, g112);
    let g114 = circuit_mul(g113, g2);
    let g115 = circuit_mul(g114, g114);
    let g116 = circuit_mul(g115, g2);
    let g117 = circuit_mul(g116, g116);
    let g118 = circuit_mul(g117, g2);
    let g119 = circuit_mul(g118, g118);
    let g120 = circuit_mul(g119, g119);
    let g121 = circuit_mul(g120, g2);
    let g122 = circuit_mul(g121, g121);
    let g123 = circuit_mul(g122, g122);
    let g124 = circuit_mul(g123, g123);
    let g125 = circuit_mul(g124, g2);
    let g126 = circuit_mul(g125, g125);
    let g127 = circuit_mul(g126, g2);
    let g128 = circuit_mul(g127, g127);
    let g129 = circuit_mul(g128, g2);
    let g130 = circuit_mul(g129, g129);
    let g131 = circuit_mul(g130, g2);
    let g132 = circuit_mul(g131, g131);
    let g133 = circuit_mul(g132, g132);
    let g134 = circuit_mul(g133, g2);
    let g135 = circuit_mul(g134, g134);
    let g136 = circuit_mul(g135, g2);
    let g137 = circuit_mul(g136, g136);
    let g138 = circuit_mul(g137, g137);
    let g139 = circuit_mul(g138, g2);
    let g140 = circuit_mul(g139, g139);
    let g141 = circuit_mul(g140, g2);
    let g142 = circuit_mul(g141, g141);
    let g143 = circuit_mul(g142, g142);
    let g144 = circuit_mul(g143, g143);
    let g145 = circuit_mul(g144, g2);
    let g146 = circuit_mul(g145, g145);
    let g147 = circuit_mul(g146, g146);
    let g148 = circuit_mul(g147, g147);
    let g149 = circuit_mul(g148, g148);
    let g150 = circuit_mul(g149, g149);
    let g151 = circuit_mul(g150, g2);
    let g152 = circuit_mul(g151, g151);
    let g153 = circuit_mul(g152, g2);
    let g154 = circuit_mul(g153, g153);
    let g155 = circuit_mul(g154, g154);
    let g156 = circuit_mul(g155, g2);
    let g157 = circuit_mul(g156, g156);
    let g158 = circuit_mul(g157, g157);
    let g159 = circuit_mul(g158, g158);
    let g160 = circuit_mul(g159, g2);
    let g161 = circuit_mul(g160, g160);
    let g162 = circuit_mul(g161, g161);
    let g163 = circuit_mul(g162, g2);
    let g164 = circuit_mul(g163, g163);
    let g165 = circuit_mul(g164, g2);
    let g166 = circuit_mul(g165, g165);
    let g167 = circuit_mul(g166, g2);
    let g168 = circuit_mul(g167, g167);
    let g169 = circuit_mul(g168, g168);
    let g170 = circuit_mul(g169, g2);
    let g171 = circuit_mul(g170, g170);
    let g172 = circuit_mul(g171, g171);
    let g173 = circuit_mul(g172, g2);
    let g174 = circuit_mul(g173, g173);
    let g175 = circuit_mul(g174, g2);
    let g176 = circuit_mul(g175, g175);
    let g177 = circuit_mul(g176, g176);
    let g178 = circuit_mul(g177, g177);
    let g179 = circuit_mul(g178, g2);
    let g180 = circuit_mul(g179, g179);
    let g181 = circuit_mul(g180, g2);
    let g182 = circuit_mul(g181, g181);
    let g183 = circuit_mul(g182, g182);
    let g184 = circuit_mul(g183, g2);
    let g185 = circuit_mul(g184, g184);
    let g186 = circuit_mul(g185, g185);
    let g187 = circuit_mul(g186, g2);
    let g188 = circuit_mul(g187, g187);
    let g189 = circuit_mul(g188, g2);
    let g190 = circuit_mul(g189, g189);
    let g191 = circuit_mul(g190, g2);
    let g192 = circuit_mul(g191, g191);
    let g193 = circuit_mul(g192, g192);
    let g194 = circuit_mul(g193, g2);
    let g195 = circuit_mul(g194, g194);
    let g196 = circuit_mul(g195, g2);
    let g197 = circuit_mul(g196, g196);
    let g198 = circuit_mul(g197, g197);
    let g199 = circuit_mul(g198, g198);
    let g200 = circuit_mul(g199, g2);
    let g201 = circuit_mul(g200, g200);
    let g202 = circuit_mul(g201, g201);
    let g203 = circuit_mul(g202, g202);
    let g204 = circuit_mul(g203, g203);
    let g205 = circuit_mul(g204, g2);
    let g206 = circuit_mul(g205, g205);
    let g207 = circuit_mul(g206, g2);
    let g208 = circuit_mul(g207, g207);
    let g209 = circuit_mul(g208, g2);
    let g210 = circuit_mul(g209, g209);
    let g211 = circuit_mul(g210, g210);
    let g212 = circuit_mul(g211, g2);
    let g213 = circuit_mul(g212, g212);
    let g214 = circuit_mul(g213, g2);
    let g215 = circuit_mul(g214, g214);
    let g216 = circuit_mul(g215, g2);
    let g217 = circuit_mul(g216, g216);
    let g218 = circuit_mul(g217, g217);
    let g219 = circuit_mul(g218, g2);
    let g220 = circuit_mul(g219, g219);
    let g221 = circuit_mul(g220, g220);
    let g222 = circuit_mul(g221, g221);
    let g223 = circuit_mul(g222, g2);
    let g224 = circuit_mul(g223, g223);
    let g225 = circuit_mul(g224, g224);
    let g226 = circuit_mul(g225, g2);
    let g227 = circuit_mul(g226, g226);
    let g228 = circuit_mul(g227, g2);
    let g229 = circuit_mul(g228, g228);
    let g230 = circuit_mul(g229, g2);
    let g231 = circuit_mul(g230, g230);
    let g232 = circuit_mul(g231, g231);
    let g233 = circuit_mul(g232, g232);
    let g234 = circuit_mul(g233, g233);
    let g235 = circuit_mul(g234, g234);
    let g236 = circuit_mul(g235, g2);
    let g237 = circuit_mul(g236, g236);
    let g238 = circuit_mul(g237, g237);
    let g239 = circuit_mul(g238, g238);
    let g240 = circuit_mul(g239, g2);
    let g241 = circuit_mul(g240, g240);
    let g242 = circuit_mul(g241, g2);
    let g243 = circuit_mul(g242, g242);
    let g244 = circuit_mul(g243, g2);
    let g245 = circuit_mul(g244, g244);
    let g246 = circuit_mul(g245, g2);
    let g247 = circuit_mul(g246, g246);
    let g248 = circuit_mul(g247, g247);
    let g249 = circuit_mul(g248, g248);
    let g250 = circuit_mul(g249, g2);
    let g251 = circuit_mul(g250, g250);
    let g252 = circuit_mul(g251, g2);
    let g253 = circuit_mul(g252, g252);
    let g254 = circuit_mul(g253, g2);
    let g255 = circuit_mul(g254, g254);
    let g256 = circuit_mul(g255, g255);
    let g257 = circuit_mul(g256, g256);
    let g258 = circuit_mul(g257, g257);
    let g259 = circuit_mul(g258, g258);
    let g260 = circuit_mul(g259, g2);
    let g261 = circuit_mul(g260, g260);
    let g262 = circuit_mul(g261, g261);
    let g263 = circuit_mul(g262, g2);
    let g264 = circuit_mul(g263, g263);
    let g265 = circuit_mul(g264, g264);
    let g266 = circuit_mul(g265, g265);
    let g267 = circuit_mul(g266, g266);
    let g268 = circuit_mul(g267, g2);
    let g269 = circuit_mul(g268, g268);
    let g270 = circuit_mul(g269, g269);
    let g271 = circuit_mul(g270, g270);
    let g272 = circuit_mul(g271, g2);
    let g273 = circuit_mul(g272, g272);
    let g274 = circuit_mul(g273, g273);
    let g275 = circuit_mul(g274, g2);
    let g276 = circuit_mul(g275, g275);
    let g277 = circuit_mul(g276, g276);
    let g278 = circuit_mul(g277, g2);
    let g279 = circuit_mul(g278, g278);
    let g280 = circuit_mul(g279, g2);
    let g281 = circuit_mul(g280, g280);
    let g282 = circuit_mul(g281, g2);
    let g283 = circuit_mul(g282, g282);
    let g284 = circuit_mul(g283, g2);
    let g285 = circuit_mul(g284, g284);
    let g286 = circuit_mul(g285, g2);
    let g287 = circuit_mul(g286, g286);
    let g288 = circuit_mul(g287, g2);
    let g289 = circuit_mul(g288, g288);
    let g290 = circuit_mul(g289, g289);
    let g291 = circuit_mul(g290, g2);
    let g292 = circuit_mul(g291, g291);
    let g293 = circuit_mul(g292, g2);
    let g294 = circuit_mul(g293, g293);
    let g295 = circuit_mul(g294, g294);
    let g296 = circuit_mul(g295, g295);
    let g297 = circuit_mul(g296, g2);
    let g298 = circuit_mul(g297, g297);
    let g299 = circuit_mul(g298, g2);
    let g300 = circuit_mul(g299, g299);
    let g301 = circuit_mul(g300, g2);
    let g302 = circuit_mul(g301, g301);
    let g303 = circuit_mul(g302, g302);
    let g304 = circuit_mul(g303, g303);
    let g305 = circuit_mul(g304, g2);
    let g306 = circuit_mul(g305, g305);
    let g307 = circuit_mul(g306, g2);
    let g308 = circuit_mul(g307, g307);
    let g309 = circuit_mul(g308, g308);
    let g310 = circuit_mul(g309, g309);
    let g311 = circuit_mul(g310, g310);
    let g312 = circuit_mul(g311, g311);
    let g313 = circuit_mul(g312, g2);
    let g314 = circuit_mul(g313, g313);
    let g315 = circuit_mul(g314, g2);
    let g316 = circuit_mul(g315, g315);
    let g317 = circuit_mul(g316, g316);
    let g318 = circuit_mul(g317, g2);
    let g319 = circuit_mul(g318, g318);
    let g320 = circuit_mul(g319, g319);
    let g321 = circuit_mul(g320, g320);
    let g322 = circuit_mul(g321, g2);
    let g323 = circuit_mul(g322, g322);
    let g324 = circuit_mul(g323, g323);
    let g325 = circuit_mul(g324, g2);
    let g326 = circuit_mul(g325, g325);
    let g327 = circuit_mul(g326, g326);
    let g328 = circuit_mul(g327, g2);
    let g329 = circuit_mul(g328, g328);
    let g330 = circuit_mul(g329, g329);
    let g331 = circuit_mul(g330, g330);
    let g332 = circuit_mul(g331, g331);
    let g333 = circuit_mul(g332, g332);
    let g334 = circuit_mul(g333, g333);
    let g335 = circuit_mul(g334, g2);
    let g336 = circuit_mul(g335, g335);
    let g337 = circuit_mul(g336, g2);
    let g338 = circuit_mul(g337, g337);
    let g339 = circuit_mul(g338, g2);
    let g340 = circuit_mul(g339, g339);
    let g341 = circuit_mul(g340, g2);
    let g342 = circuit_mul(g341, g341);
    let g343 = circuit_mul(g342, g342);
    let g344 = circuit_mul(g343, g2);
    let g345 = circuit_mul(g344, g344);
    let g346 = circuit_mul(g345, g2);
    let g347 = circuit_mul(g346, g346);
    let g348 = circuit_mul(g347, g347);
    let g349 = circuit_mul(g348, g2);
    let g350 = circuit_mul(g349, g349);
    let g351 = circuit_mul(g350, g350);
    let g352 = circuit_mul(g351, g2);
    let g353 = circuit_mul(g352, g352);
    let g354 = circuit_mul(g353, g2);
    let g355 = circuit_mul(g354, g354);
    let g356 = circuit_mul(g355, g355);
    let g357 = circuit_mul(g356, g356);
    let g358 = circuit_mul(g357, g357);
    let g359 = circuit_mul(g358, g358);
    let g360 = circuit_mul(g359, g2);
    let g361 = circuit_mul(g360, g360);
    let g362 = circuit_mul(g361, g2);
    let g363 = circuit_mul(g362, g362);
    let g364 = circuit_mul(g363, g2);
    let g365 = circuit_mul(g364, g364);
    let g366 = circuit_mul(g365, g2);
    let g367 = circuit_mul(g366, g366);
    let g368 = circuit_mul(g367, g367);
    let g369 = circuit_mul(g368, g2);
    let g370 = circuit_mul(g369, g369);
    let g371 = circuit_mul(g370, g2);
    let g372 = circuit_mul(g371, g371);
    let g373 = circuit_mul(g372, g372);
    let g374 = circuit_mul(g373, g373);
    let g375 = circuit_mul(g374, g374);
    let g376 = circuit_mul(g375, g2);
    let g377 = circuit_mul(g376, g376);
    let g378 = circuit_mul(g377, g377);
    let g379 = circuit_mul(g378, g378);
    let g380 = circuit_mul(g379, g2);
    let g381 = circuit_mul(g380, g380);
    let g382 = circuit_mul(g381, g381);
    let g383 = circuit_mul(g382, g382);
    let g384 = circuit_mul(g383, g383);
    let g385 = circuit_mul(g384, g384);
    let g386 = circuit_mul(g385, g385);
    let g387 = circuit_mul(g386, g2);
    let g388 = circuit_mul(g387, g387);
    let g389 = circuit_mul(g388, g2);
    let g390 = circuit_mul(g389, g389);
    let g391 = circuit_mul(g390, g2);
    let g392 = circuit_mul(g391, g391);
    let g393 = circuit_mul(g392, g2);
    let g394 = circuit_mul(g393, g393);
    let g395 = circuit_mul(g394, g394);
    let g396 = circuit_mul(g395, g2);
    let g397 = circuit_mul(g396, g396);
    let g398 = circuit_mul(g397, g397);
    let g399 = circuit_mul(g398, g2);
    let g400 = circuit_mul(g399, g399);
    let g401 = circuit_mul(g400, g400);
    let g402 = circuit_mul(g401, g2);
    let g403 = circuit_mul(g402, g402);
    let g404 = circuit_mul(g403, g403);
    let g405 = circuit_mul(g404, g2);
    let g406 = circuit_mul(g405, g405);
    let g407 = circuit_mul(g406, g2);
    let g408 = circuit_mul(g407, g407);
    let g409 = circuit_mul(g408, g2);
    let g410 = circuit_mul(g409, g409);
    let g411 = circuit_mul(g410, g2);
    let g412 = circuit_mul(g411, g411);
    let g413 = circuit_mul(g412, g2);
    let g414 = circuit_mul(g413, g413);
    let g415 = circuit_mul(g414, g2);
    let g416 = circuit_mul(g415, g415);
    let g417 = circuit_mul(g416, g2);
    let g418 = circuit_mul(g417, g417);
    let g419 = circuit_mul(g418, g2);
    let g420 = circuit_mul(g419, g419);
    let g421 = circuit_mul(g420, g2);
    let g422 = circuit_mul(g421, g421);
    let g423 = circuit_mul(g422, g2);
    let g424 = circuit_mul(g423, g423);
    let g425 = circuit_mul(g424, g2);
    let g426 = circuit_mul(g425, g425);
    let g427 = circuit_mul(g426, g2);
    let g428 = circuit_mul(g427, g427);
    let g429 = circuit_mul(g428, g2);
    let g430 = circuit_mul(g429, g429);
    let g431 = circuit_mul(g430, g2);
    let g432 = circuit_mul(g431, g431);
    let g433 = circuit_mul(g432, g2);
    let g434 = circuit_mul(g433, g433);
    let g435 = circuit_mul(g434, g2);
    let g436 = circuit_mul(g435, g435);
    let g437 = circuit_mul(g436, g2);
    let g438 = circuit_mul(g437, g437);
    let g439 = circuit_mul(g438, g438);
    let g440 = circuit_mul(g439, g2);
    let g441 = circuit_mul(g440, g440);
    let g442 = circuit_mul(g441, g441);
    let g443 = circuit_mul(g442, g2);
    let g444 = circuit_mul(g443, g443);
    let g445 = circuit_mul(g444, g2);
    let g446 = circuit_mul(g445, g445);
    let g447 = circuit_mul(g446, g446);
    let g448 = circuit_mul(g447, g447);
    let g449 = circuit_mul(g448, g448);
    let g450 = circuit_mul(g449, g2);
    let g451 = circuit_mul(g450, g450);
    let g452 = circuit_mul(g451, g451);
    let g453 = circuit_mul(g452, g2);
    let g454 = circuit_mul(g453, g453);
    let g455 = circuit_mul(g454, g454);
    let g456 = circuit_mul(g455, g2);
    let g457 = circuit_mul(g456, g456);
    let g458 = circuit_mul(g457, g457);
    let g459 = circuit_mul(g458, g458);
    let g460 = circuit_mul(g459, g2);
    let g461 = circuit_mul(g460, g460);
    let g462 = circuit_mul(g461, g2);
    let g463 = circuit_mul(g462, g462);
    let g464 = circuit_mul(g463, g2);
    let g465 = circuit_mul(g464, g464);
    let g466 = circuit_mul(g465, g2);
    let g467 = circuit_mul(g466, g466);
    let g468 = circuit_mul(g467, g2);
    let g469 = circuit_mul(g468, g468);
    let g470 = circuit_mul(g469, g2);
    let g471 = circuit_mul(g470, g470);
    let g472 = circuit_mul(g471, g2);
    let g473 = circuit_mul(g472, g472);
    let g474 = circuit_mul(g473, g2);
    let g475 = circuit_mul(g474, g474);
    let g476 = circuit_mul(g475, g2);
    let g477 = circuit_mul(g476, g476);
    let g478 = circuit_mul(g477, g2);
    let g479 = circuit_mul(g478, g478);
    let g480 = circuit_mul(g479, g2);
    let g481 = circuit_mul(g480, g480);
    let g482 = circuit_mul(g481, g2);
    let g483 = circuit_mul(g482, g482);
    let g484 = circuit_mul(g483, g2);
    let g485 = circuit_mul(g484, g484);
    let g486 = circuit_mul(g485, g2);
    let g487 = circuit_mul(g486, g486);
    let g488 = circuit_mul(g487, g2);
    let g489 = circuit_mul(g488, g488);
    let g490 = circuit_mul(g489, g2);
    let g491 = circuit_mul(g490, g490);
    let g492 = circuit_mul(g491, g2);
    let g493 = circuit_mul(g492, g492);
    let g494 = circuit_mul(g493, g2);
    let g495 = circuit_mul(g494, g494);
    let g496 = circuit_mul(g495, g2);
    let g497 = circuit_mul(g496, g496);
    let g498 = circuit_mul(g497, g497);
    let g499 = circuit_mul(g498, g2);
    let g500 = circuit_mul(g499, g499);
    let g501 = circuit_mul(g500, g2);
    let g502 = circuit_mul(g501, g501);
    let g503 = circuit_mul(g502, g2);
    let g504 = circuit_mul(g503, g503);
    let g505 = circuit_mul(g504, g504);
    let g506 = circuit_mul(g505, g505);
    let g507 = circuit_mul(g506, g2);
    let g508 = circuit_mul(g507, g507);
    let g509 = circuit_mul(g508, g2);
    let g510 = circuit_mul(g509, g509);
    let g511 = circuit_mul(g510, g2);
    let g512 = circuit_mul(g511, g511);
    let g513 = circuit_mul(g512, g2);
    let g514 = circuit_mul(g513, g513);
    let g515 = circuit_mul(g514, g2);
    let g516 = circuit_mul(g515, g515);
    let g517 = circuit_mul(g516, g2);
    let g518 = circuit_mul(g517, g517);
    let g519 = circuit_mul(g518, g2);
    let g520 = circuit_mul(g519, g519);
    let g521 = circuit_mul(g520, g2);
    let g522 = circuit_mul(g521, g521);
    let g523 = circuit_mul(g522, g522);
    let g524 = circuit_mul(g523, g2);
    let g525 = circuit_mul(g524, g524);
    let g526 = circuit_mul(g525, g2);
    let g527 = circuit_mul(g526, g526);
    let g528 = circuit_mul(g527, g2);
    let g529 = circuit_mul(g528, g528);
    let g530 = circuit_mul(g529, g2);
    let g531 = circuit_mul(g530, g530);
    let g532 = circuit_mul(g531, g2);
    let g533 = circuit_mul(g532, g532);
    let g534 = circuit_mul(g533, g2);
    let g535 = circuit_mul(g534, g534);
    let g536 = circuit_mul(g535, g2);
    let g537 = circuit_mul(g536, g536);
    let g538 = circuit_mul(g537, g2);
    let g539 = circuit_mul(g538, g538);
    let g540 = circuit_mul(g539, g2);
    let g541 = circuit_mul(g540, g540);
    let g542 = circuit_mul(g541, g2);
    let g543 = circuit_mul(g542, g542);
    let g544 = circuit_mul(g543, g2);
    let g545 = circuit_mul(g544, g544);
    let g546 = circuit_mul(g545, g2);
    let g547 = circuit_mul(g546, g546);
    let g548 = circuit_mul(g547, g2);
    let g549 = circuit_mul(g548, g548);
    let g550 = circuit_mul(g549, g2);
    let g551 = circuit_mul(g550, g550);
    let g552 = circuit_mul(g551, g2);
    let g553 = circuit_mul(g552, g552);
    let g554 = circuit_mul(g553, g2);
    let g555 = circuit_mul(g554, g554);
    let g556 = circuit_mul(g555, g2);
    let g557 = circuit_mul(g556, g556);
    let g558 = circuit_mul(g557, g2);
    let g559 = circuit_mul(g558, g558);
    let g560 = circuit_mul(g559, g2);
    let g561 = circuit_mul(g560, g560);
    let g562 = circuit_mul(g561, g2);
    let g563 = circuit_mul(g562, g562);
    let g564 = circuit_mul(g563, g2);
    let g565 = circuit_mul(g564, g564);
    let g566 = circuit_mul(g565, g2);
    let g567 = circuit_mul(g566, g566);
    let g568 = circuit_mul(g567, g2);
    let g569 = circuit_mul(g568, g568);
    let g570 = circuit_mul(g569, g2);
    let g571 = circuit_mul(g570, g570);
    let g572 = circuit_mul(g571, g2);
    let g573 = circuit_mul(g572, g572);
    let g574 = circuit_mul(g573, g2);
    let g575 = circuit_mul(g574, g574);
    let g576 = circuit_mul(g575, g2);
    let g577 = circuit_mul(g576, g576);
    let g578 = circuit_mul(g577, g2);
    let g579 = circuit_mul(g578, g578);
    let g580 = circuit_mul(g579, g2);
    let g581 = circuit_mul(g580, g580);
    let g582 = circuit_mul(g581, g2);
    let g583 = circuit_mul(g582, g582);
    let g584 = circuit_mul(g583, g2);
    let g585 = circuit_mul(g584, g584);
    let g586 = circuit_mul(g585, g2);
    let g587 = circuit_mul(g586, g586);
    let g588 = circuit_mul(g587, g2);
    let g589 = circuit_mul(g588, g588);
    let g590 = circuit_mul(g589, g589);
    let g591 = circuit_mul(g590, g2);
    let g592 = circuit_mul(g591, g591);
    let g593 = circuit_mul(g592, g592);
    let g594 = circuit_mul(g593, g2);
    let g595 = circuit_mul(g594, g594);
    let g596 = circuit_mul(g595, g595);
    let g597 = circuit_mul(g596, g2);
    let g598 = circuit_mul(g597, g597);
    let g599 = circuit_mul(g598, g598);
    let g600 = circuit_mul(g599, g2);
    let g601 = circuit_mul(g600, g600);
    let g602 = circuit_mul(g601, g601);
    let g603 = circuit_mul(g602, g2);
    let g604 = circuit_mul(g603, g603);
    let g605 = circuit_mul(g604, g604);
    let g606 = circuit_mul(g605, g2);
    let g607 = circuit_mul(g606, g606);
    let g608 = circuit_mul(g607, g2);
    let g609 = circuit_mul(g608, g608);
    let g610 = circuit_sub(g609, g2);
    let outputs = (g608, g610)
        .new_inputs()
        .next(x)
        .next(u384 { limb0: 0x4, limb1: 0x0, limb2: 0x0, limb3: 0x0 })
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g608);
    let o1 = outputs.get_output(g610);
    (o0, o1)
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
    let g2 = circuit_add(in0, in1);
    let g3 = circuit_add(in0, in1);
    let g4 = circuit_mul(g2, g3);
    let g5 = circuit_sub(g0, g1);
    let g6 = circuit_sub(g4, g0);
    let g7 = circuit_sub(g6, g1);
    let g8 = circuit_mul(in2, g5);
    let g9 = circuit_mul(in3, g7);
    let g10 = circuit_add(in2, in3);
    let g11 = circuit_add(g5, g7);
    let g12 = circuit_mul(g10, g11);
    let g13 = circuit_sub(g8, g9);
    let g14 = circuit_sub(g12, g8);
    let g15 = circuit_sub(g14, g9);
    let g16 = circuit_mul(g13, g13);
    let g17 = circuit_mul(g15, g15);
    let g18 = circuit_add(g13, g15);
    let g19 = circuit_add(g13, g15);
    let g20 = circuit_mul(g18, g19);
    let g21 = circuit_sub(g16, g17);
    let g22 = circuit_sub(g20, g16);
    let g23 = circuit_sub(g22, g17);
    let g24 = circuit_add(g21, g13);
    let g25 = circuit_add(g23, g15);
    let outputs = (g24, g25)
        .new_inputs()
        .next(u.a)
        .next(u.b)
        .next(u384 { limb0: 0xb153ffffb9feffffffffaaa9, limb1: 0x6730d2a0f6b0f6241eabfffe, limb2: 0x434bacd764774b84f38512bf, limb3: 0x1a0111ea397fe69a4b1ba7b6 })
        .next(u384 { limb0: 0xb153ffffb9feffffffffaaaa, limb1: 0x6730d2a0f6b0f6241eabfffe, limb2: 0x434bacd764774b84f38512bf, limb3: 0x1a0111ea397fe69a4b1ba7b6 })
        .done()
        .eval(modulus())
        .unwrap();
    let o0 = outputs.get_output(g24);
    let o1 = outputs.get_output(g25);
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
    let g9 = circuit_add(in2, in2);
    let g10 = circuit_add(g4, g6);
    let g11 = circuit_mul(g9, g10);
    let g12 = circuit_sub(g7, g8);
    let g13 = circuit_sub(g11, g7);
    let g14 = circuit_sub(g13, g8);
    let g15 = circuit_sub(in3, g12);
    let g16 = circuit_sub(in3, g14);
    let g17 = circuit_mul(in0, in0);
    let g18 = circuit_mul(in1, in1);
    let g19 = circuit_add(g17, g18);
    let g20 = circuit_inverse(g19);
    let g21 = circuit_mul(in0, g20);
    let g22 = circuit_mul(in1, g20);
    let g23 = circuit_sub(in3, g22);
    let g24 = circuit_add(in5, g21);
    let g25 = circuit_add(in3, g23);
    let g26 = circuit_mul(g15, g24);
    let g27 = circuit_mul(g16, g25);
    let g28 = circuit_add(g15, g16);
    let g29 = circuit_add(g24, g25);
    let g30 = circuit_mul(g28, g29);
    let g31 = circuit_sub(g26, g27);
    let g32 = circuit_sub(g30, g26);
    let g33 = circuit_sub(g32, g27);
    let outputs = (g31, g33)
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
    let o0 = outputs.get_output(g31);
    let o1 = outputs.get_output(g33);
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
    let g2 = circuit_add(in2, in3);
    let g3 = circuit_add(in2, in3);
    let g4 = circuit_mul(g2, g3);
    let g5 = circuit_sub(g0, g1);
    let g6 = circuit_sub(g4, g0);
    let g7 = circuit_sub(g6, g1);
    let g8 = circuit_mul(in4, g5);
    let g9 = circuit_mul(in5, g7);
    let g10 = circuit_add(in4, in5);
    let g11 = circuit_add(g5, g7);
    let g12 = circuit_mul(g10, g11);
    let g13 = circuit_sub(g8, g9);
    let g14 = circuit_sub(g12, g8);
    let g15 = circuit_sub(g14, g9);
    let g16 = circuit_mul(g13, in0);
    let g17 = circuit_mul(g15, in1);
    let g18 = circuit_add(g13, g15);
    let g19 = circuit_add(in0, in1);
    let g20 = circuit_mul(g18, g19);
    let g21 = circuit_sub(g16, g17);
    let g22 = circuit_sub(g20, g16);
    let g23 = circuit_sub(g22, g17);
    let g24 = circuit_mul(in0, in0);
    let g25 = circuit_mul(in1, in1);
    let g26 = circuit_add(in0, in1);
    let g27 = circuit_add(in0, in1);
    let g28 = circuit_mul(g26, g27);
    let g29 = circuit_sub(g24, g25);
    let g30 = circuit_sub(g28, g24);
    let g31 = circuit_sub(g30, g25);
    let g32 = circuit_add(g29, in6);
    let g33 = circuit_add(g31, in7);
    let g34 = circuit_mul(g32, in0);
    let g35 = circuit_mul(g33, in1);
    let g36 = circuit_add(g32, g33);
    let g37 = circuit_add(in0, in1);
    let g38 = circuit_mul(g36, g37);
    let g39 = circuit_sub(g34, g35);
    let g40 = circuit_sub(g38, g34);
    let g41 = circuit_sub(g40, g35);
    let g42 = circuit_add(g39, in8);
    let g43 = circuit_add(g41, in8);
    let g44 = circuit_mul(g21, g21);
    let g45 = circuit_mul(g23, g23);
    let g46 = circuit_add(g21, g23);
    let g47 = circuit_add(g21, g23);
    let g48 = circuit_mul(g46, g47);
    let g49 = circuit_sub(g44, g45);
    let g50 = circuit_sub(g48, g44);
    let g51 = circuit_sub(g50, g45);
    let g52 = circuit_add(g49, in6);
    let g53 = circuit_add(g51, in7);
    let g54 = circuit_mul(g52, g21);
    let g55 = circuit_mul(g53, g23);
    let g56 = circuit_add(g52, g53);
    let g57 = circuit_add(g21, g23);
    let g58 = circuit_mul(g56, g57);
    let g59 = circuit_sub(g54, g55);
    let g60 = circuit_sub(g58, g54);
    let g61 = circuit_sub(g60, g55);
    let g62 = circuit_add(g59, in8);
    let g63 = circuit_add(g61, in8);
    let outputs = (g42, g43, g21, g23, g62, g63)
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
    let o0 = outputs.get_output(g42);
    let o1 = outputs.get_output(g43);
    let o2 = outputs.get_output(g21);
    let o3 = outputs.get_output(g23);
    let o4 = outputs.get_output(g62);
    let o5 = outputs.get_output(g63);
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
    let g2 = circuit_add(in2, in2);
    let g3 = circuit_add(in0, in1);
    let g4 = circuit_mul(g2, g3);
    let g5 = circuit_sub(g0, g1);
    let g6 = circuit_sub(g4, g0);
    let g7 = circuit_sub(g6, g1);
    let g8 = circuit_add(g5, in3);
    let g9 = circuit_add(g7, in2);
    let g10 = circuit_mul(g8, in0);
    let g11 = circuit_mul(g9, in1);
    let g12 = circuit_add(g8, g9);
    let g13 = circuit_add(in0, in1);
    let g14 = circuit_mul(g12, g13);
    let g15 = circuit_sub(g10, g11);
    let g16 = circuit_sub(g14, g10);
    let g17 = circuit_sub(g16, g11);
    let g18 = circuit_add(g15, in4);
    let g19 = circuit_add(g17, in5);
    let g20 = circuit_mul(g18, in0);
    let g21 = circuit_mul(g19, in1);
    let g22 = circuit_add(g18, g19);
    let g23 = circuit_add(in0, in1);
    let g24 = circuit_mul(g22, g23);
    let g25 = circuit_sub(g20, g21);
    let g26 = circuit_sub(g24, g20);
    let g27 = circuit_sub(g26, g21);
    let g28 = circuit_add(g25, in2);
    let g29 = circuit_add(g27, in6);
    let g30 = circuit_mul(in3, in0);
    let g31 = circuit_mul(in2, in1);
    let g32 = circuit_add(in3, in2);
    let g33 = circuit_add(in0, in1);
    let g34 = circuit_mul(g32, g33);
    let g35 = circuit_sub(g30, g31);
    let g36 = circuit_sub(g34, g30);
    let g37 = circuit_sub(g36, g31);
    let g38 = circuit_add(g35, in7);
    let g39 = circuit_add(g37, in8);
    let g40 = circuit_mul(g38, in0);
    let g41 = circuit_mul(g39, in1);
    let g42 = circuit_add(g38, g39);
    let g43 = circuit_add(in0, in1);
    let g44 = circuit_mul(g42, g43);
    let g45 = circuit_sub(g40, g41);
    let g46 = circuit_sub(g44, g40);
    let g47 = circuit_sub(g46, g41);
    let g48 = circuit_add(g45, in2);
    let g49 = circuit_add(g47, in9);
    let g50 = circuit_mul(g48, in0);
    let g51 = circuit_mul(g49, in1);
    let g52 = circuit_add(g48, g49);
    let g53 = circuit_add(in0, in1);
    let g54 = circuit_mul(g52, g53);
    let g55 = circuit_sub(g50, g51);
    let g56 = circuit_sub(g54, g50);
    let g57 = circuit_sub(g56, g51);
    let g58 = circuit_add(g55, in10);
    let g59 = circuit_add(g57, in10);
    let outputs = (g28, g29, g58, g59)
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
    let o0 = outputs.get_output(g28);
    let o1 = outputs.get_output(g29);
    let o2 = outputs.get_output(g58);
    let o3 = outputs.get_output(g59);
    (F2 { a: o0, b: o1 }, F2 { a: o2, b: o3 })
}
#[inline(never)]
fn iso2(p: G2) -> G2 {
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
    let g0 = circuit_mul(in4, in0);
    let g1 = circuit_mul(in5, in1);
    let g2 = circuit_add(in4, in5);
    let g3 = circuit_add(in0, in1);
    let g4 = circuit_mul(g2, g3);
    let g5 = circuit_sub(g0, g1);
    let g6 = circuit_sub(g4, g0);
    let g7 = circuit_sub(g6, g1);
    let g8 = circuit_add(g5, in6);
    let g9 = circuit_add(g7, in7);
    let g10 = circuit_mul(g8, in0);
    let g11 = circuit_mul(g9, in1);
    let g12 = circuit_add(g8, g9);
    let g13 = circuit_add(in0, in1);
    let g14 = circuit_mul(g12, g13);
    let g15 = circuit_sub(g10, g11);
    let g16 = circuit_sub(g14, g10);
    let g17 = circuit_sub(g16, g11);
    let g18 = circuit_add(g15, in5);
    let g19 = circuit_add(g17, in8);
    let g20 = circuit_mul(g18, in0);
    let g21 = circuit_mul(g19, in1);
    let g22 = circuit_add(g18, g19);
    let g23 = circuit_add(in0, in1);
    let g24 = circuit_mul(g22, g23);
    let g25 = circuit_sub(g20, g21);
    let g26 = circuit_sub(g24, g20);
    let g27 = circuit_sub(g26, g21);
    let g28 = circuit_add(g25, in9);
    let g29 = circuit_add(g27, in9);
    let g30 = circuit_mul(in5, in0);
    let g31 = circuit_mul(in5, in1);
    let g32 = circuit_add(in5, in5);
    let g33 = circuit_add(in0, in1);
    let g34 = circuit_mul(g32, g33);
    let g35 = circuit_sub(g30, g31);
    let g36 = circuit_sub(g34, g30);
    let g37 = circuit_sub(g36, g31);
    let g38 = circuit_add(g35, in10);
    let g39 = circuit_add(g37, in5);
    let g40 = circuit_mul(g38, in0);
    let g41 = circuit_mul(g39, in1);
    let g42 = circuit_add(g38, g39);
    let g43 = circuit_add(in0, in1);
    let g44 = circuit_mul(g42, g43);
    let g45 = circuit_sub(g40, g41);
    let g46 = circuit_sub(g44, g40);
    let g47 = circuit_sub(g46, g41);
    let g48 = circuit_add(g45, in11);
    let g49 = circuit_add(g47, in12);
    let g50 = circuit_mul(g48, in0);
    let g51 = circuit_mul(g49, in1);
    let g52 = circuit_add(g48, g49);
    let g53 = circuit_add(in0, in1);
    let g54 = circuit_mul(g52, g53);
    let g55 = circuit_sub(g50, g51);
    let g56 = circuit_sub(g54, g50);
    let g57 = circuit_sub(g56, g51);
    let g58 = circuit_add(g55, in5);
    let g59 = circuit_add(g57, in13);
    let g60 = circuit_mul(in14, in0);
    let g61 = circuit_mul(in5, in1);
    let g62 = circuit_add(in14, in5);
    let g63 = circuit_add(in0, in1);
    let g64 = circuit_mul(g62, g63);
    let g65 = circuit_sub(g60, g61);
    let g66 = circuit_sub(g64, g60);
    let g67 = circuit_sub(g66, g61);
    let g68 = circuit_add(g65, in15);
    let g69 = circuit_add(g67, in16);
    let g70 = circuit_mul(g68, in0);
    let g71 = circuit_mul(g69, in1);
    let g72 = circuit_add(g68, g69);
    let g73 = circuit_add(in0, in1);
    let g74 = circuit_mul(g72, g73);
    let g75 = circuit_sub(g70, g71);
    let g76 = circuit_sub(g74, g70);
    let g77 = circuit_sub(g76, g71);
    let g78 = circuit_add(g75, in5);
    let g79 = circuit_add(g77, in17);
    let g80 = circuit_mul(g78, in0);
    let g81 = circuit_mul(g79, in1);
    let g82 = circuit_add(g78, g79);
    let g83 = circuit_add(in0, in1);
    let g84 = circuit_mul(g82, g83);
    let g85 = circuit_sub(g80, g81);
    let g86 = circuit_sub(g84, g80);
    let g87 = circuit_sub(g86, g81);
    let g88 = circuit_add(g85, in18);
    let g89 = circuit_add(g87, in18);
    let g90 = circuit_mul(in10, in0);
    let g91 = circuit_mul(in5, in1);
    let g92 = circuit_add(in10, in5);
    let g93 = circuit_add(in0, in1);
    let g94 = circuit_mul(g92, g93);
    let g95 = circuit_sub(g90, g91);
    let g96 = circuit_sub(g94, g90);
    let g97 = circuit_sub(g96, g91);
    let g98 = circuit_add(g95, in19);
    let g99 = circuit_add(g97, in20);
    let g100 = circuit_mul(g98, in0);
    let g101 = circuit_mul(g99, in1);
    let g102 = circuit_add(g98, g99);
    let g103 = circuit_add(in0, in1);
    let g104 = circuit_mul(g102, g103);
    let g105 = circuit_sub(g100, g101);
    let g106 = circuit_sub(g104, g100);
    let g107 = circuit_sub(g106, g101);
    let g108 = circuit_add(g105, in5);
    let g109 = circuit_add(g107, in21);
    let g110 = circuit_mul(g108, in0);
    let g111 = circuit_mul(g109, in1);
    let g112 = circuit_add(g108, g109);
    let g113 = circuit_add(in0, in1);
    let g114 = circuit_mul(g112, g113);
    let g115 = circuit_sub(g110, g111);
    let g116 = circuit_sub(g114, g110);
    let g117 = circuit_sub(g116, g111);
    let g118 = circuit_add(g115, in22);
    let g119 = circuit_add(g117, in22);
    let g120 = circuit_mul(g58, g58);
    let g121 = circuit_mul(g59, g59);
    let g122 = circuit_add(g120, g121);
    let g123 = circuit_inverse(g122);
    let g124 = circuit_mul(g58, g123);
    let g125 = circuit_mul(g59, g123);
    let g126 = circuit_sub(in5, g125);
    let g127 = circuit_mul(g28, g124);
    let g128 = circuit_mul(g29, g126);
    let g129 = circuit_add(g28, g29);
    let g130 = circuit_add(g124, g126);
    let g131 = circuit_mul(g129, g130);
    let g132 = circuit_sub(g127, g128);
    let g133 = circuit_sub(g131, g127);
    let g134 = circuit_sub(g133, g128);
    let g135 = circuit_mul(g118, g118);
    let g136 = circuit_mul(g119, g119);
    let g137 = circuit_add(g135, g136);
    let g138 = circuit_inverse(g137);
    let g139 = circuit_mul(g118, g138);
    let g140 = circuit_mul(g119, g138);
    let g141 = circuit_sub(in5, g140);
    let g142 = circuit_mul(g88, g139);
    let g143 = circuit_mul(g89, g141);
    let g144 = circuit_add(g88, g89);
    let g145 = circuit_add(g139, g141);
    let g146 = circuit_mul(g144, g145);
    let g147 = circuit_sub(g142, g143);
    let g148 = circuit_sub(g146, g142);
    let g149 = circuit_sub(g148, g143);
    let g150 = circuit_mul(in2, g147);
    let g151 = circuit_mul(in3, g149);
    let g152 = circuit_add(in2, in3);
    let g153 = circuit_add(g147, g149);
    let g154 = circuit_mul(g152, g153);
    let g155 = circuit_sub(g150, g151);
    let g156 = circuit_sub(g154, g150);
    let g157 = circuit_sub(g156, g151);
    let outputs = (g132, g134, g155, g157)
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
    let o0 = outputs.get_output(g132);
    let o1 = outputs.get_output(g134);
    let o2 = outputs.get_output(g155);
    let o3 = outputs.get_output(g157);
    G2 { x: F2 { a: o0, b: o1 }, y: F2 { a: o2, b: o3 } }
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
    let g3 = circuit_add(in0, g0);
    let g4 = circuit_add(in4, in5);
    let g5 = circuit_mul(g3, g4);
    let g6 = circuit_sub(g1, g2);
    let g7 = circuit_sub(g5, g1);
    let g8 = circuit_sub(g7, g2);
    let g9 = circuit_sub(in4, in3);
    let g10 = circuit_mul(in2, in6);
    let g11 = circuit_mul(g9, in7);
    let g12 = circuit_add(in2, g9);
    let g13 = circuit_add(in6, in7);
    let g14 = circuit_mul(g12, g13);
    let g15 = circuit_sub(g10, g11);
    let g16 = circuit_sub(g14, g10);
    let g17 = circuit_sub(g16, g11);
    let outputs = (g6, g8, g15, g17)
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
    let o0 = outputs.get_output(g6);
    let o1 = outputs.get_output(g8);
    let o2 = outputs.get_output(g15);
    let o3 = outputs.get_output(g17);
    G2 { x: F2 { a: o0, b: o1 }, y: F2 { a: o2, b: o3 } }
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
    let q = G2 { x: F2 { a: xa, b: xb }, y: F2 { a: ya, b: yb } };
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
        None => G2 { x: f2_zero(), y: f2_zero() },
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
            return Some(g1_dbl(p));
        }
        return None;
    }
    Some(g1_add_distinct(p, q))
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
            return Some(g2_dbl(p));
        }
        return None;
    }
    Some(g2_add_distinct(p, q))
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

fn in_g1(p: Option<G1>) -> bool {
    g1_mul(p, R).is_none()
}

fn in_g2(q: Option<G2>) -> bool {
    g2_mul(q, R).is_none()
}

// ---- pairing ----------------------------------------------------------------

/// Bits of |x| after the leading one.
fn x_bits() -> Span<u8> {
    array![1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].span()
}

/// Miller loop over |x| (no conjugation for x < 0: it inverts every factor
/// alike, so "product == 1" is unchanged). For q of order r the loop never
/// meets t = +-q.
#[inline(never)]
fn miller(q: G2, p: G1) -> F12 {
    core::internal::revoke_ap_tracking();
    let mut f = f12_one();
    let mut t = q;
    for bit in x_bits() {
        let (f2, t2) = miller_dbl(f, t, p);
        f = f2;
        t = t2;
        if *bit == 1 {
            let (f3, t3) = miller_add(f, t, q, p);
            f = f3;
            t = t3;
        }
    }
    f
}

/// f^x for f in the cyclotomic subgroup (x < 0: conj is the inverse there).
#[inline(never)]
fn exp_x(f: F12) -> F12 {
    core::internal::revoke_ap_tracking();
    let mut r = f;
    for bit in x_bits() {
        r = sq12(r);
        if *bit == 1 {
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
    let t3 = mul12(mul12(exp_x(fx), sq12(conj12(fx))), f);
    let t2 = exp_x(t3);
    let t1 = mul12(exp_x(t2), conj12(t3));
    let t0 = mul12(exp_x(t1), mul12(sq12(f), f));
    mul12(mul12(t0, frob12(t1)), mul12(frob12(frob12(t2)), frob12(frob12(frob12(t3)))))
}

// ---- KZG point evaluation (EIP-4844) ---------------------------------------

fn g1_gen() -> G1 {
    G1 { x: u384 { limb0: 0xf97a1aeffb3af00adb22c6bb, limb1: 0xa14e3a3f171bac586c55e83f, limb2: 0x4fa9ac0fc3688c4f9774b905, limb3: 0x17f1d3a73197d7942695638c }, y: u384 { limb0: 0xa2888ae40caa232946c5e7e1, limb1: 0xdb18cb2c04b3edd03cc744, limb2: 0x741d8ae4fcf5e095d5d00af6, limb3: 0x8b3f481e3aaa0f1a09e30ed } }
}

fn g2_gen() -> G2 {
    G2 { x: F2 { a: u384 { limb0: 0xa805bbefd48056c8c121bdb8, limb1: 0xb4510b647ae3d1770bac0326, limb2: 0x2dc51051c6e47ad4fa403b02, limb3: 0x24aa2b2f08f0a9126080527 }, b: u384 { limb0: 0x13945d57e5ac7d055d042b7e, limb1: 0xb5da61bbdc7f5049334cf112, limb2: 0x88274f65596bd0d09920b61a, limb3: 0x13e02b6052719f607dacd3a0 } }, y: F2 { a: u384 { limb0: 0x3baca289e193548608b82801, limb1: 0x6d429a695160d12c923ac9cc, limb2: 0xda2e351aadfd9baa8cbdd3a7, limb3: 0xce5d527727d6e118cc9cdc6 }, b: u384 { limb0: 0x5cec1da1aaa9075ff05f79be, limb1: 0x267492ab572e99ab3f370d27, limb2: 0x2bc28b99cb3e287e85a763af, limb3: 0x606c4a02ea734cc32acd2b0 } } }
}

/// [tau]G2 of the Ethereum KZG ceremony (g2_monomial_1 of trusted_setup_4096).
fn tau_g2() -> G2 {
    G2 { x: F2 { a: u384 { limb0: 0x621000edc98edada20c1def2, limb1: 0xa36851477ba4c60b087041de, limb2: 0xb38608e23926c911cceceac9, limb3: 0x185cbfee53492714734429b7 }, b: u384 { limb0: 0xcb452d2afaaab24f3499f72, limb1: 0x1009a2ce615ac53d2914e587, limb2: 0x230af38926187075cbfbefa8, limb3: 0x15bfd7dd8cdeb128843bc287 } }, y: F2 { a: u384 { limb0: 0x5941f383ee689bfbbb832a99, limb1: 0xe82451a496a9c9794ce26d10, limb2: 0x99d1fca2131569490e28de18, limb3: 0x14353bdb96b626dd7d5ee85 }, b: u384 { limb0: 0x3d7ac9cd23048ef30d0a154f, limb1: 0xda5ed1ba9bfa07899495346f, limb2: 0xe0181b4bef79de09fc63671f, limb3: 0x1666c54b0a32529503432fca } } }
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
        Some(q) => Some(G2 { x: q.x, y: f2_neg(q.y) }),
        None => None,
    }
}

/// A compressed G1 point (48 bytes, ZCash format) at `off`, in G1: the
/// top three bits are the compression, infinity and sign flags.
fn read_compressed(input: @Bytes, off: u32) -> Option<Option<G1>> {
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
    let (y, check) = decompress(x);
    if check != zero() {
        return None;
    }
    let (yh, yl) = from_u384(y);
    let big = yh > HALF_HI || (yh == HALF_HI && yl > HALF_LO);
    let y = if big == largest { y } else { fp_neg(y) };
    let p = Some(G1 { x, y });
    if !in_g1(p) {
        return None;
    }
    Some(p)
}

/// 0x0a: KZG point evaluation. Input: versioned_hash, z, y (32 bytes each),
/// commitment, proof (48 bytes each, compressed G1). Checks the versioned
/// hash (0x01 ++ sha256(commitment)[1..]), z, y < r, and
/// e(C - [y]G1, -G2) e(proof, [tau - z]G2) == 1. Returns
/// FIELD_ELEMENTS_PER_BLOB (4096) and the BLS modulus r; None otherwise.
pub fn kzg(input: @Bytes) -> Option<Bytes> {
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
    let c = read_compressed(input, 96)?;
    let w = read_compressed(input, 144)?;
    let pmy = g1_add(c, g1_neg(g1_mul(Some(g1_gen()), y)));
    let xmz = g2_add(Some(tau_g2()), g2_neg(g2_mul(Some(g2_gen()), z)));
    let mut f = f12_one();
    let mut any = false;
    if let (Some(p), Some(q)) = (pmy, g2_neg(Some(g2_gen()))) {
        f = mul12(f, miller(q, p));
        any = true;
    }
    if let (Some(p), Some(q)) = (w, xmz) {
        f = mul12(f, miller(q, p));
        any = true;
    }
    if any && final_exp(f) != f12_one() {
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
    g1_mul(Some(iso1(G1 { x, y })), 0xd201000000010001)
}

/// u to G2: SWU onto the 3-isogenous curve, the isogeny, then the
/// Budroni-Pintore cofactor clearing (equal to multiplying by h_eff).
#[inline(never)]
fn map_g2(u: F2) -> Option<G2> {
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
    let q = Some(iso2(G2 { x, y }));
    let t1 = g2_neg(g2_mul(q, 0xd201000000010000));
    let t2 = psi_opt(q);
    let t3 = psi_opt(psi_opt(g2_add(q, q)));
    let t3 = g2_add(t3, g2_neg(t2));
    let t2 = g2_neg(g2_mul(g2_add(t1, t2), 0xd201000000010000));
    let t3 = g2_add(t3, t2);
    let t3 = g2_add(t3, g2_neg(t1));
    g2_add(t3, g2_neg(q))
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

/// 0x11: MAP_FP2_TO_G2, an Fp2 element (c0, c1; 128 bytes) to a point in G2.
pub fn map_fp2_to_g2(input: @Bytes) -> Option<Bytes> {
    if input.len != 128 {
        return None;
    }
    let a = read_fp(input, 0)?;
    let b = read_fp(input, 64)?;
    Some(encode_g2(map_g2(F2 { a, b })))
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
pub fn g1msm(input: @Bytes) -> Option<Bytes> {
    core::internal::revoke_ap_tracking();
    let len: u32 = input.len;
    if len == 0 || len % 160 != 0 {
        return None;
    }
    let mut acc: Option<G1> = None;
    let mut off = 0;
    while off < len {
        let p = read_g1(input, off)?;
        if !in_g1(p) {
            return None;
        }
        let s = bytes::load(input, (off + 128).into());
        acc = g1_add(acc, g1_mul(p, s));
        off += 160;
    }
    Some(encode_g1(acc))
}

/// 0x0e: sum of s_i q_i over k >= 1 pairs, points in G2.
pub fn g2msm(input: @Bytes) -> Option<Bytes> {
    core::internal::revoke_ap_tracking();
    let len: u32 = input.len;
    if len == 0 || len % 288 != 0 {
        return None;
    }
    let mut acc: Option<G2> = None;
    let mut off = 0;
    while off < len {
        let q = read_g2(input, off)?;
        if !in_g2(q) {
            return None;
        }
        let s = bytes::load(input, (off + 256).into());
        acc = g2_add(acc, g2_mul(q, s));
        off += 288;
    }
    Some(encode_g2(acc))
}

/// 0x0f: 1 if the product of e(p_i, q_i) over k >= 1 pairs is 1, else 0.
pub fn pairing(input: @Bytes) -> Option<Bytes> {
    core::internal::revoke_ap_tracking();
    let len: u32 = input.len;
    if len == 0 || len % 384 != 0 {
        return None;
    }
    let mut f = f12_one();
    let mut any = false;
    let mut off = 0;
    while off < len {
        let p = read_g1(input, off)?;
        let q = read_g2(input, off + 128)?;
        off += 384;
        if !in_g1(p) || !in_g2(q) {
            return None;
        }
        if let (Some(p), Some(q)) = (p, q) {
            f = mul12(f, miller(q, p));
            any = true;
        }
    }
    let one = !any || final_exp(f) == f12_one();
    let mut b = bytes::builder();
    bytes::push_chunk(ref b, 0);
    bytes::push_chunk(ref b, if one { 1 } else { 0 });
    Some(bytes::finish(b))
}
