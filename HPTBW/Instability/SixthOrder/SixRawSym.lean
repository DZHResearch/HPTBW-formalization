import HPTBW.Instability.SixthOrder.SixJac
import HPTBW.Instability.Quintic.FiveRawK

/-!
# Symmetries of the raw coefficient expressions (p = 4)

See `rawW` and `rawX`.
-/

noncomputable section
namespace HPTBW.Six
open HPTBW.Five HPTBW.P4
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem rawQm (a : ℝ) : q0 a 0 = node388 a := by
  norm_num [q0,node387,node388,div_eq_mul_inv]; ring

theorem rawTm (a : ℝ) : Real.tanh (a*q0 a 0) = node394 a := by
  rw [show a*q0 a 0 = a*P4.loc a + -a by norm_num [q0]; ring,tanhPlus,Real.tanh_neg]
  norm_num [node0,node220,node389,node390,node391,node392,node393,node394,div_eq_mul_inv]

theorem rawKm (a : ℝ) : scaledK a (q0 a 0) = node397 a := by
  rw [scaledK,rawTm,rawQm]
  norm_num [node395,node396,node397,div_eq_mul_inv]

theorem rawUm (a : ℝ) : u0 a 0 = node399 a := by
  rw [u0,rawQm]
  norm_num [s0,node398,node399,div_eq_mul_inv]

theorem rawGm (a : ℝ) : gap a 0 = node404 a := by
  rw [gap,rawKm,rawUm]
  norm_num [node0,node400,node401,node402,node403,node404,div_eq_mul_inv]; ring

theorem rawQ0 (a : ℝ) : q0 a (-1) = P4.loc a := by
  simp [q0]
theorem rawT0 (a : ℝ) : Real.tanh (a*q0 a (-1)) = Real.tanh (a*P4.loc a) := by rw [qL]

theorem rawK0 (a : ℝ) : scaledK a (q0 a (-1)) = node251 a := by
  rw [scaledK,rawT0,rawQ0]
  norm_num [node249,node250,node251,div_eq_mul_inv]

theorem rawU0 (a : ℝ) : u0 a (-1) = node253 a := by
  rw [u0,rawQ0]
  norm_num [s0,node252,node253,div_eq_mul_inv]

theorem rawG0 (a : ℝ) : gap a (-1) = node258 a := by
  rw [gap,rawK0,rawU0]
  norm_num [node0,node254,node255,node256,node257,node258,div_eq_mul_inv]; ring

theorem rawP0 (a : ℝ) : kp a (q0 a (-1)) = node376 a := by
  rw [kp,rawK0,rawT0,rawQ0]
  norm_num [node0,node104,node252,node369,node370,node371,node372,node373,node374,node375,node376,div_eq_mul_inv]; left; ring

theorem rawA0 (a : ℝ) : driftA a (-1) = node368 a := by
  rw [driftA,P4.slope,← u0,rawU0,rawQ0]
  norm_num [node0,node1,node252,node254,node255,node367,node368,div_eq_mul_inv]; left; ring

theorem rawB0 (a : ℝ) : driftB a (-1) = node379 a := by
  rw [driftB,← u0,rawU0,rawP0,rawA0]
  norm_num [node377,node378,node379,div_eq_mul_inv]; ring

theorem rawQ1 (a : ℝ) : q0 a (-2) = node263 a := by
  norm_num [q0,node0,node263,div_eq_mul_inv]; ring

theorem rawT1 (a : ℝ) : Real.tanh (a*q0 a (-2)) = node223 a := by
  rw [show a*q0 a (-2) = a*q0 a (-1) + a by norm_num [q0]; ring,tanhPlus,rawT0]
  norm_num [node0,node219,node220,node221,node222,node223,div_eq_mul_inv]

theorem rawK1 (a : ℝ) : scaledK a (q0 a (-2)) = node266 a := by
  rw [scaledK,rawT1,rawQ1]
  norm_num [node264,node265,node266,div_eq_mul_inv]

theorem rawU1 (a : ℝ) : u0 a (-2) = node268 a := by
  rw [u0,rawQ1]
  norm_num [s0,node267,node268,div_eq_mul_inv]

theorem rawG1 (a : ℝ) : gap a (-2) = node273 a := by
  rw [gap,rawK1,rawU1]
  norm_num [node0,node269,node270,node271,node272,node273,div_eq_mul_inv]; ring

theorem rawP1 (a : ℝ) : kp a (q0 a (-2)) = node572 a := by
  rw [kp,rawK1,rawT1,rawQ1]
  norm_num [node0,node104,node267,node565,node566,node567,node568,node569,node570,node571,node572,div_eq_mul_inv]; left; ring

theorem rawQ2 (a : ℝ) : q0 a (-3) = node291 a := by
  norm_num [q0,node1,node291,div_eq_mul_inv]; ring

theorem rawT2 (a : ℝ) : Real.tanh (a*q0 a (-3)) = node228 a := by
  rw [show a*q0 a (-3) = a*q0 a (-2) + a by norm_num [q0]; ring,tanhPlus,rawT1]
  norm_num [node0,node224,node225,node226,node227,node228,div_eq_mul_inv]

theorem rawK2 (a : ℝ) : scaledK a (q0 a (-3)) = node294 a := by
  rw [scaledK,rawT2,rawQ2]
  norm_num [node292,node293,node294,div_eq_mul_inv]

theorem rawU2 (a : ℝ) : u0 a (-3) = node296 a := by
  rw [u0,rawQ2]
  norm_num [s0,node295,node296,div_eq_mul_inv]

theorem rawG2 (a : ℝ) : gap a (-3) = node301 a := by
  rw [gap,rawK2,rawU2]
  norm_num [node0,node297,node298,node299,node300,node301,div_eq_mul_inv]; ring

theorem rawP2 (a : ℝ) : kp a (q0 a (-3)) = node639 a := by
  rw [kp,rawK2,rawT2,rawQ2]
  norm_num [node0,node104,node295,node632,node633,node634,node635,node636,node637,node638,node639,div_eq_mul_inv]; left; ring

theorem rawQ3 (a : ℝ) : q0 a (-4) = node325 a := by
  norm_num [q0,node35,node325,div_eq_mul_inv]; ring

theorem rawT3 (a : ℝ) : Real.tanh (a*q0 a (-4)) = node233 a := by
  rw [show a*q0 a (-4) = a*q0 a (-3) + a by norm_num [q0]; ring,tanhPlus,rawT2]
  norm_num [node0,node229,node230,node231,node232,node233,div_eq_mul_inv]

theorem rawK3 (a : ℝ) : scaledK a (q0 a (-4)) = node328 a := by
  rw [scaledK,rawT3,rawQ3]
  norm_num [node326,node327,node328,div_eq_mul_inv]

theorem rawU3 (a : ℝ) : u0 a (-4) = node330 a := by
  rw [u0,rawQ3]
  norm_num [s0,node329,node330,div_eq_mul_inv]

theorem rawG3 (a : ℝ) : gap a (-4) = node335 a := by
  rw [gap,rawK3,rawU3]
  norm_num [node0,node331,node332,node333,node334,node335,div_eq_mul_inv]; ring

theorem rawP3 (a : ℝ) : kp a (q0 a (-4)) = node728 a := by
  rw [kp,rawK3,rawT3,rawQ3]
  norm_num [node0,node104,node329,node721,node722,node723,node724,node725,node726,node727,node728,div_eq_mul_inv]; left; ring

theorem rawQ4 (a : ℝ) : q0 a (-5) = node218 a := by
  norm_num [q0,node61,node218,div_eq_mul_inv]; ring

theorem rawT4 (a : ℝ) : Real.tanh (a*q0 a (-5)) = node238 a := by
  rw [show a*q0 a (-5) = a*q0 a (-4) + a by norm_num [q0]; ring,tanhPlus,rawT3]
  norm_num [node0,node234,node235,node236,node237,node238,div_eq_mul_inv]

theorem rawK4 (a : ℝ) : scaledK a (q0 a (-5)) = node241 a := by
  rw [scaledK,rawT4,rawQ4]
  norm_num [node239,node240,node241,div_eq_mul_inv]

theorem rawU4 (a : ℝ) : u0 a (-5) = node243 a := by
  rw [u0,rawQ4]
  norm_num [s0,node242,node243,div_eq_mul_inv]

theorem rawG4 (a : ℝ) : gap a (-5) = node248 a := by
  rw [gap,rawK4,rawU4]
  norm_num [node0,node244,node245,node246,node247,node248,div_eq_mul_inv]; ring

theorem rawP4 (a : ℝ) : kp a (q0 a (-5)) = node431 a := by
  rw [kp,rawK4,rawT4,rawQ4]
  norm_num [node0,node104,node242,node424,node425,node426,node427,node428,node429,node430,node431,div_eq_mul_inv]; left; ring

theorem rawA4 (a : ℝ) : driftA a (-5) = node423 a := by
  rw [driftA,P4.slope,← u0,rawU4,rawQ4]
  norm_num [node0,node1,node242,node244,node245,node422,node423,div_eq_mul_inv]; left; ring

theorem rawB4 (a : ℝ) : driftB a (-5) = node434 a := by
  rw [driftB,← u0,rawU4,rawP4,rawA4]
  norm_num [node432,node433,node434,div_eq_mul_inv]; ring

theorem rawQ5 (a : ℝ) : q0 a (-6) = node455 a := by
  norm_num [q0,node91,node455,div_eq_mul_inv]; ring

theorem rawT5 (a : ℝ) : Real.tanh (a*q0 a (-6)) = node460 a := by
  rw [show a*q0 a (-6) = a*q0 a (-5) + a by norm_num [q0]; ring,tanhPlus,rawT4]
  norm_num [node0,node456,node457,node458,node459,node460,div_eq_mul_inv]

theorem rawK5 (a : ℝ) : scaledK a (q0 a (-6)) = node463 a := by
  rw [scaledK,rawT5,rawQ5]
  norm_num [node461,node462,node463,div_eq_mul_inv]

theorem rawU5 (a : ℝ) : u0 a (-6) = node465 a := by
  rw [u0,rawQ5]
  norm_num [s0,node464,node465,div_eq_mul_inv]

theorem rawG5 (a : ℝ) : gap a (-6) = node470 a := by
  rw [gap,rawK5,rawU5]
  norm_num [node0,node466,node467,node468,node469,node470,div_eq_mul_inv]; ring

theorem rawW (a : ℝ) : solveW a (node420 a) (node484 a) = node495 a := by
  simp only [solveW,jac,rawA0,rawB0,rawA4,rawB4,node486,node487,node488,node489,node490,node491,node492,node493,node494,node495,div_eq_mul_inv]
  ring

theorem rawX (a : ℝ) : solveX a (node420 a) (node484 a) = node500 a := by
  simp only [solveX,jac,rawA0,rawB0,rawA4,rawB4,node486,node487,node488,node489,node494,node496,node497,node498,node499,node500,div_eq_mul_inv]
  ring

end HPTBW.Six
