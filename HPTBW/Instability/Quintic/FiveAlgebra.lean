import HPTBW.Instability.Quintic.FivePaths
import HPTBW.Instability.Quintic.FiveWaveExplicit

/-!
# Finite algebraic identities for the resonant rows (p = 3)

See `eta31` and `vel11`.
-/

noncomputable section
open Finset
namespace HPTBW.Five
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
attribute [local irreducible] etaC velC tauC

open Raw
set_option maxHeartbeats 12000000
set_option linter.unusedVariables false
theorem toU (a : ℝ) (j : ℤ) : s0 a / q0 a j = u0 a j := rfl
theorem eta11 (a : ℝ) : etaC a 1 1 = 1/2 := by simp [etaC_one]
theorem eta31 (a : ℝ) : etaC a 3 1 = 0 := by simp [etaC_carrier a 3 (j:=1) (by decide)]
theorem vel11 (a : ℝ) : velC a 1 1 = 1/2 := by simp [velC_one]

theorem idc0L2i0 (a : ℝ) (ha : 0 < a) : c0L2i0 a =
    v322 a + driftA a (-1) * v420 a + driftB a (-1) * v425 a := by
  simp only [c0L2i0,c0h1i1,c0h1im1,c0r0i0,c0r1i1,c0r1im1,driftB,driftA,P3.slope,toU,u2r,g2r,u2,center,vel11,vel20,vel22,vel31,vel33,vel42,vel44,vel53,eta11,eta31,profile20 a ha,profile22 a ha,profile33 a ha,profile42 a ha,profile44 a ha,profile53 a ha,profileT a ha,rawGm,rawG0,rawG1,rawG2,rawG3,rawG4,rawKm,rawK0,rawK1,rawK2,rawK3,rawK4,rawPm,rawP0,rawP1,rawP2,rawP3,rawP4,rawUm,rawU0,rawU1,rawU2,rawU3,rawU4]
  simp only [rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,v0,v1,v2,v3,v4,v5,v6,v11,v45,v57,v149,v221,v222,v223,v224,v225,v226,v227,v228,v229,v230,v231,v232,v233,v234,v235,v236,v237,v238,v239,v271,v272,v273,v274,v275,v276,v277,v278,v279,v280,v281,v282,v283,v284,v310,v311,v312,v313,v314,v315,v316,v317,v318,v319,v320,v321,v322]
  push_cast
  ring

theorem idc3L2i3 (a : ℝ) (ha : 0 < a) : c3L2i3 a =
    v410 a + driftA a (-4) * v420 a + driftB a (-4) * v425 a := by
  simp only [c3L2i3,c3h1i2,c3h1i4,c3r0i3,c3r1i2,c3r1i4,driftB,driftA,P3.slope,toU,u2r,g2r,u2,center,vel11,vel20,vel22,vel31,vel33,vel42,vel44,vel53,eta11,eta31,profile20 a ha,profile22 a ha,profile33 a ha,profile42 a ha,profile44 a ha,profile53 a ha,profileT a ha,rawGm,rawG0,rawG1,rawG2,rawG3,rawG4,rawKm,rawK0,rawK1,rawK2,rawK3,rawK4,rawPm,rawP0,rawP1,rawP2,rawP3,rawP4,rawUm,rawU0,rawU1,rawU2,rawU3,rawU4]
  simp only [rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,v0,v1,v2,v3,v4,v5,v6,v11,v45,v57,v149,v221,v222,v223,v224,v226,v227,v228,v232,v233,v271,v272,v274,v278,v323,v324,v325,v326,v327,v328,v329,v330,v331,v332,v358,v359,v360,v361,v362,v363,v364,v365,v366,v367,v398,v399,v400,v401,v402,v403,v404,v405,v406,v407,v408,v409,v410]
  push_cast
  ring

theorem idc0h1im1 (a : ℝ) (ha : 0 < a) : c0h1im1 a =
    v587 a := by
  simp only [c0h1im1,c0r0i0,u2r,g2r,u2,center,vel11,vel20,vel22,vel31,vel33,vel42,vel44,vel53,eta11,eta31,profile20 a ha,profile22 a ha,profile33 a ha,profile42 a ha,profile44 a ha,profile53 a ha,profileT a ha,rawGm,rawG0,rawG1,rawG2,rawG3,rawG4,rawKm,rawK0,rawK1,rawK2,rawK3,rawK4,rawPm,rawP0,rawP1,rawP2,rawP3,rawP4,rawUm,rawU0,rawU1,rawU2,rawU3,rawU4]
  simp only [rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,v0,v1,v2,v3,v6,v11,v45,v271,v272,v274,v278,v283,v579,v580,v581,v582,v583,v584,v585,v586,v587]
  push_cast
  ring

theorem idc0h1i1 (a : ℝ) (ha : 0 < a) : c0h1i1 a =
    v477 a := by
  simp only [c0h1i1,c0r0i0,idc0h1im1 a ha,u2r,g2r,u2,center,vel11,vel20,vel22,vel31,vel33,vel42,vel44,vel53,eta11,eta31,profile20 a ha,profile22 a ha,profile33 a ha,profile42 a ha,profile44 a ha,profile53 a ha,profileT a ha,rawGm,rawG0,rawG1,rawG2,rawG3,rawG4,rawKm,rawK0,rawK1,rawK2,rawK3,rawK4,rawPm,rawP0,rawP1,rawP2,rawP3,rawP4,rawUm,rawU0,rawU1,rawU2,rawU3,rawU4]
  simp only [rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,v0,v1,v2,v3,v6,v11,v45,v271,v272,v274,v278,v318,v469,v470,v471,v472,v473,v474,v475,v476,v477]
  push_cast
  ring

theorem idc0h2i2 (a : ℝ) (ha : 0 < a) : c0h2i2 a =
    v496 a := by
  simp only [c0h2i2,c0r0i0,c0r1i1,idc0h1im1 a ha,idc0h1i1 a ha,u2r,g2r,u2,center,vel11,vel20,vel22,vel31,vel33,vel42,vel44,vel53,eta11,eta31,profile20 a ha,profile22 a ha,profile33 a ha,profile42 a ha,profile44 a ha,profile53 a ha,profileT a ha,rawGm,rawG0,rawG1,rawG2,rawG3,rawG4,rawKm,rawK0,rawK1,rawK2,rawK3,rawK4,rawPm,rawP0,rawP1,rawP2,rawP3,rawP4,rawUm,rawU0,rawU1,rawU2,rawU3,rawU4]
  simp only [rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,v0,v1,v2,v3,v4,v6,v11,v45,v57,v149,v271,v272,v274,v278,v366,v453,v454,v455,v456,v458,v459,v460,v464,v465,v479,v480,v481,v482,v483,v484,v485,v486,v487,v488,v489,v490,v491,v492,v493,v494,v495,v496]
  push_cast
  ring

theorem idc0L3i3 (a : ℝ) (ha : 0 < a) : c0L3i3 a =
    v499 a := by
  simp only [c0L3i3,c0r0i0,c0r1i1,c0r2i2,idc0h1im1 a ha,idc0h1i1 a ha,idc0h2i2 a ha,u2r,g2r,u2,center,vel11,vel20,vel22,vel31,vel33,vel42,vel44,vel53,eta11,eta31,profile20 a ha,profile22 a ha,profile33 a ha,profile42 a ha,profile44 a ha,profile53 a ha,profileT a ha,rawGm,rawG0,rawG1,rawG2,rawG3,rawG4,rawKm,rawK0,rawK1,rawK2,rawK3,rawK4,rawPm,rawP0,rawP1,rawP2,rawP3,rawP4,rawUm,rawU0,rawU1,rawU2,rawU3,rawU4]
  simp only [rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,v0,v1,v2,v3,v4,v6,v11,v30,v35,v38,v45,v47,v57,v149,v271,v272,v274,v278,v358,v359,v360,v361,v362,v363,v364,v429,v430,v431,v432,v433,v434,v435,v436,v437,v438,v439,v440,v441,v442,v443,v444,v445,v446,v447,v448,v449,v450,v451,v452,v453,v454,v455,v456,v457,v458,v459,v460,v461,v462,v463,v464,v465,v466,v467,v468,v478,v497,v498,v499]
  push_cast
  ring

end HPTBW.Five
