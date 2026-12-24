import HPTBW.Instability.Quintic.FiveJac
import HPTBW.Instability.Quintic.FiveRawK
/-! Exact identification of the arithmetic circuit at all six modes
that can contribute to the order-five off-diagonal entry. -/
noncomputable section
namespace HPTBW.Five
open Raw

theorem rawQm (a : ℝ) : q0 a 0 = v240 a := by
  norm_num [q0, x, v240, v11]
  ring

private theorem rawTm (a : ℝ) : Real.tanh (a*q0 a 0) = v246 a := by
  rw [show a*q0 a 0 = a*P3.loc a + -a by norm_num [q0]; ring, tanhPlus]
  norm_num [v246,v245,v244,v243,v242,v241,v183,v0,y,t,Real.tanh_neg,div_eq_mul_inv]

theorem rawKm (a : ℝ) : scaledK a (q0 a 0) = v249 a := by
  rw [scaledK,rawTm,rawQm,div_eq_mul_inv]
  rfl

theorem rawPm (a : ℝ) : kp a (q0 a 0) = v258 a := by
  rw [kp,rawKm,rawTm,rawQm]
  norm_num [v258, v257, v256, v255, v254, v253, v252, v251, v250, v9, v0, t, div_eq_mul_inv]
  left
  ring

theorem rawUm (a : ℝ) : u0 a 0 = v259 a := by
  rw [u0,rawQm,div_eq_mul_inv]
  rfl

theorem rawGm (a : ℝ) : gap a 0 = v264 a := by
  rw [gap,rawKm,rawUm]
  norm_num [v264, v263, v262, v261, v260, v0]
  ring

theorem rawAm (a : ℝ) : driftA a 0 = v266 a := by
  rw [driftA,P3.slope,← u0,rawUm,rawQm]
  norm_num [v266, v265, v261, v260, v257, v1, v0, div_eq_mul_inv]
  left
  ring

theorem rawBm (a : ℝ) : driftB a 0 = v270 a := by
  rw [driftB,← u0,rawUm,rawPm,rawAm,v270, v269, v268, v267, v266]
  ring

theorem rawQ0 (a : ℝ) : q0 a (-1) = x a := by
  norm_num [q0, x]

private theorem rawT0 (a : ℝ) : Real.tanh (a*q0 a (-1)) = y a := by
  rw [rawQ0]
  rfl

theorem rawK0 (a : ℝ) : scaledK a (q0 a (-1)) = v159 a := by
  rw [scaledK,rawT0,rawQ0,div_eq_mul_inv]
  rfl

theorem rawP0 (a : ℝ) : kp a (q0 a (-1)) = v168 a := by
  rw [kp,rawK0,rawT0,rawQ0]
  norm_num [v168, v167, v166, v165, v164, v163, v162, v161, v160, v9, v0, t, div_eq_mul_inv]
  left
  ring

theorem rawU0 (a : ℝ) : u0 a (-1) = v169 a := by
  rw [u0,rawQ0,div_eq_mul_inv]
  rfl

theorem rawG0 (a : ℝ) : gap a (-1) = v174 a := by
  rw [gap,rawK0,rawU0]
  norm_num [v174, v173, v172, v171, v170, v0]
  ring

theorem rawA0 (a : ℝ) : driftA a (-1) = v176 a := by
  rw [driftA,P3.slope,← u0,rawU0,rawQ0]
  norm_num [v176, v175, v171, v170, v167, v1, v0, div_eq_mul_inv]
  left
  ring

theorem rawB0 (a : ℝ) : driftB a (-1) = v180 a := by
  rw [driftB,← u0,rawU0,rawP0,rawA0,v180, v179, v178, v177, v176]
  ring

theorem rawQ1 (a : ℝ) : q0 a (-2) = v285 a := by
  norm_num [q0, x, v285, v0]
  ring

private theorem rawT1 (a : ℝ) : Real.tanh (a*q0 a (-2)) = v186 a := by
  rw [show a*q0 a (-2) = a*q0 a (-1) + a by norm_num [q0]; ring, tanhPlus,rawT0]
  norm_num [v186, v185, v184, v183, v182, v0, t, div_eq_mul_inv]

theorem rawK1 (a : ℝ) : scaledK a (q0 a (-2)) = v288 a := by
  rw [scaledK,rawT1,rawQ1,div_eq_mul_inv]
  rfl

theorem rawP1 (a : ℝ) : kp a (q0 a (-2)) = v297 a := by
  rw [kp,rawK1,rawT1,rawQ1]
  norm_num [v297, v296, v295, v294, v293, v292, v291, v290, v289, v9, v0, t, div_eq_mul_inv]
  left
  ring

theorem rawU1 (a : ℝ) : u0 a (-2) = v298 a := by
  rw [u0,rawQ1,div_eq_mul_inv]
  rfl

theorem rawG1 (a : ℝ) : gap a (-2) = v303 a := by
  rw [gap,rawK1,rawU1]
  norm_num [v303, v302, v301, v300, v299, v0]
  ring

theorem rawA1 (a : ℝ) : driftA a (-2) = v305 a := by
  rw [driftA,P3.slope,← u0,rawU1,rawQ1]
  norm_num [v305, v304, v300, v299, v296, v1, v0, div_eq_mul_inv]
  left
  ring

theorem rawB1 (a : ℝ) : driftB a (-2) = v309 a := by
  rw [driftB,← u0,rawU1,rawP1,rawA1,v309, v308, v307, v306, v305]
  ring

theorem rawQ2 (a : ℝ) : q0 a (-3) = v333 a := by
  norm_num [q0, x, v333, v1]
  ring

private theorem rawT2 (a : ℝ) : Real.tanh (a*q0 a (-3)) = v191 a := by
  rw [show a*q0 a (-3) = a*q0 a (-2) + a by norm_num [q0]; ring, tanhPlus,rawT1]
  norm_num [v191, v190, v189, v188, v187, v0, t, div_eq_mul_inv]

theorem rawK2 (a : ℝ) : scaledK a (q0 a (-3)) = v336 a := by
  rw [scaledK,rawT2,rawQ2,div_eq_mul_inv]
  rfl

theorem rawP2 (a : ℝ) : kp a (q0 a (-3)) = v345 a := by
  rw [kp,rawK2,rawT2,rawQ2]
  norm_num [v345, v344, v343, v342, v341, v340, v339, v338, v337, v9, v0, t, div_eq_mul_inv]
  left
  ring

theorem rawU2 (a : ℝ) : u0 a (-3) = v346 a := by
  rw [u0,rawQ2,div_eq_mul_inv]
  rfl

theorem rawG2 (a : ℝ) : gap a (-3) = v351 a := by
  rw [gap,rawK2,rawU2]
  norm_num [v351, v350, v349, v348, v347, v0]
  ring

theorem rawA2 (a : ℝ) : driftA a (-3) = v353 a := by
  rw [driftA,P3.slope,← u0,rawU2,rawQ2]
  norm_num [v353, v352, v348, v347, v344, v1, v0, div_eq_mul_inv]
  left
  ring

theorem rawB2 (a : ℝ) : driftB a (-3) = v357 a := by
  rw [driftB,← u0,rawU2,rawP2,rawA2,v357, v356, v355, v354, v353]
  ring

theorem rawQ3 (a : ℝ) : q0 a (-4) = v181 a := by
  norm_num [q0, x, v181, v57]
  ring

private theorem rawT3 (a : ℝ) : Real.tanh (a*q0 a (-4)) = v196 a := by
  rw [show a*q0 a (-4) = a*q0 a (-3) + a by norm_num [q0]; ring, tanhPlus,rawT2]
  norm_num [v196, v195, v194, v193, v192, v0, t, div_eq_mul_inv]

theorem rawK3 (a : ℝ) : scaledK a (q0 a (-4)) = v199 a := by
  rw [scaledK,rawT3,rawQ3,div_eq_mul_inv]
  rfl

theorem rawP3 (a : ℝ) : kp a (q0 a (-4)) = v208 a := by
  rw [kp,rawK3,rawT3,rawQ3]
  norm_num [v208, v207, v206, v205, v204, v203, v202, v201, v200, v9, v0, t, div_eq_mul_inv]
  left
  ring

theorem rawU3 (a : ℝ) : u0 a (-4) = v209 a := by
  rw [u0,rawQ3,div_eq_mul_inv]
  rfl

theorem rawG3 (a : ℝ) : gap a (-4) = v214 a := by
  rw [gap,rawK3,rawU3]
  norm_num [v214, v213, v212, v211, v210, v0]
  ring

theorem rawA3 (a : ℝ) : driftA a (-4) = v216 a := by
  rw [driftA,P3.slope,← u0,rawU3,rawQ3]
  norm_num [v216, v215, v211, v210, v207, v1, v0, div_eq_mul_inv]
  left
  ring

theorem rawB3 (a : ℝ) : driftB a (-4) = v220 a := by
  rw [driftB,← u0,rawU3,rawP3,rawA3,v220, v219, v218, v217, v216]
  ring

theorem rawQ4 (a : ℝ) : q0 a (-5) = v368 a := by
  norm_num [q0, x, v368, v41]
  ring

private theorem rawT4 (a : ℝ) : Real.tanh (a*q0 a (-5)) = v373 a := by
  rw [show a*q0 a (-5) = a*q0 a (-4) + a by norm_num [q0]; ring, tanhPlus,rawT3]
  norm_num [v373, v372, v371, v370, v369, v0, t, div_eq_mul_inv]

theorem rawK4 (a : ℝ) : scaledK a (q0 a (-5)) = v376 a := by
  rw [scaledK,rawT4,rawQ4,div_eq_mul_inv]
  rfl

theorem rawP4 (a : ℝ) : kp a (q0 a (-5)) = v385 a := by
  rw [kp,rawK4,rawT4,rawQ4]
  norm_num [v385, v384, v383, v382, v381, v380, v379, v378, v377, v9, v0, t, div_eq_mul_inv]
  left
  ring

theorem rawU4 (a : ℝ) : u0 a (-5) = v386 a := by
  rw [u0,rawQ4,div_eq_mul_inv]
  rfl

theorem rawG4 (a : ℝ) : gap a (-5) = v391 a := by
  rw [gap,rawK4,rawU4]
  norm_num [v391, v390, v389, v388, v387, v0]
  ring

theorem rawA4 (a : ℝ) : driftA a (-5) = v393 a := by
  rw [driftA,P3.slope,← u0,rawU4,rawQ4]
  norm_num [v393, v392, v388, v387, v384, v1, v0, div_eq_mul_inv]
  left
  ring

theorem rawB4 (a : ℝ) : driftB a (-5) = v397 a := by
  rw [driftB,← u0,rawU4,rawP4,rawA4,v397, v396, v395, v394, v393]
  ring

theorem rawJac (a : ℝ) : jac a = v414 a := by
  rw [jac,rawA0,rawB3,rawB0,rawA3,sub_eq_add_neg]
  rfl

theorem rawX (a : ℝ) : solveX a (v322 a) (v410 a) = v425 a := by
  rw [solveX,rawA3,rawA0,rawJac,sub_eq_add_neg,div_eq_mul_inv]
  rfl

theorem rawW (a : ℝ) : solveW a (v322 a) (v410 a) = v420 a := by
  rw [solveW,rawB0,rawB3,rawJac,sub_eq_add_neg,div_eq_mul_inv]
  rfl

end HPTBW.Five
