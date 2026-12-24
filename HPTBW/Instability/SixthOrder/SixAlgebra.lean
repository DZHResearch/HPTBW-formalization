import HPTBW.Instability.SixthOrder.SixPaths
import HPTBW.Instability.SixthOrder.SixRawSym
import HPTBW.Instability.SixthOrder.SixWaveExplicit

/-!
# Finite algebraic identities for the resonant rows (p = 4)

See `toU`.
-/

noncomputable section
namespace HPTBW.Six
open HPTBW.Five HPTBW.P4
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

attribute [local irreducible] etaC velC tauC
set_option maxHeartbeats 12000000
set_option linter.unusedVariables false
theorem toU (a : ℝ) (j : ℤ) : s0 a / q0 a j = u0 a j := rfl

theorem idc0r0i0 (a : ℝ) : c0r0i0 a = node255 a := by
  rw [c0r0i0,rawU0]
  norm_num [node0,node254,node255]; ring

theorem idc4r0i4 (a : ℝ) : c4r0i4 a = node245 a := by
  rw [c4r0i4,rawU4]
  norm_num [node0,node244,node245]; ring

theorem idc0h1i1 (a : ℝ) (ha : 0 < a) :
    c0h1i1 a = node281 a := by
  simp only [c0h1i1,idc0r0i0 a,idc4r0i4 a,u2r,g2r,u2,center,driftB,driftA,P4.slope,toU,Six.profile11 a ha,Six.speed11 a ha,Six.profile31 a ha,Six.profile22 a ha,Six.speed22 a ha,Six.profile20 a ha,Six.speed20 a ha,Six.profile33 a ha,Six.speed33 a ha,Six.profileT a ha,Six.speed31 a ha,Six.profile44 a ha,Six.speed44 a ha,Six.profile42 a ha,Six.speed42 a ha,Six.profile55 a ha,Six.speed55 a ha,Six.profile53 a ha,Six.speed53 a ha,Six.profile64 a ha,Six.speed64 a ha,rawKm,rawUm,rawGm,rawK0,rawU0,rawG0,rawP0,rawK1,rawU1,rawG1,rawP1,rawK2,rawU2,rawG2,rawP2,rawK3,rawU3,rawG3,rawP3,rawK4,rawU4,rawG4,rawP4,rawK5,rawU5,rawG5]
  simp only [node0,node269,node270,node274,node275,node276,node277,node278,node279,node280,node281,node245,node244,node255,node254,node0,rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,rawQ5,Int.cast_one,div_eq_mul_inv]
  ring

theorem idc0r1i1 (a : ℝ) (ha : 0 < a) :
    c0r1i1 a = node284 a := by
  simp only [c0r1i1,idc0r0i0 a,idc4r0i4 a,idc0h1i1 a ha,u2r,g2r,u2,center,driftB,driftA,P4.slope,toU,Six.profile11 a ha,Six.speed11 a ha,Six.profile31 a ha,Six.profile22 a ha,Six.speed22 a ha,Six.profile20 a ha,Six.speed20 a ha,Six.profile33 a ha,Six.speed33 a ha,Six.profileT a ha,Six.speed31 a ha,Six.profile44 a ha,Six.speed44 a ha,Six.profile42 a ha,Six.speed42 a ha,Six.profile55 a ha,Six.speed55 a ha,Six.profile53 a ha,Six.speed53 a ha,Six.profile64 a ha,Six.speed64 a ha,rawKm,rawUm,rawGm,rawK0,rawU0,rawG0,rawP0,rawK1,rawU1,rawG1,rawP1,rawK2,rawU2,rawG2,rawP2,rawK3,rawU3,rawG3,rawP3,rawK4,rawU4,rawG4,rawP4,rawK5,rawU5,rawG5]
  simp only [node0,node269,node270,node274,node275,node276,node282,node283,node284,node245,node244,node255,node254,node0,rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,rawQ5,Int.cast_one,div_eq_mul_inv]
  ring

theorem idc0h1im1 (a : ℝ) (ha : 0 < a) :
    c0h1im1 a = node409 a := by
  simp only [c0h1im1,idc0r0i0 a,idc4r0i4 a,idc0h1i1 a ha,idc0r1i1 a ha,u2r,g2r,u2,center,driftB,driftA,P4.slope,toU,Six.profile11 a ha,Six.speed11 a ha,Six.profile31 a ha,Six.profile22 a ha,Six.speed22 a ha,Six.profile20 a ha,Six.speed20 a ha,Six.profile33 a ha,Six.speed33 a ha,Six.profileT a ha,Six.speed31 a ha,Six.profile44 a ha,Six.speed44 a ha,Six.profile42 a ha,Six.speed42 a ha,Six.profile55 a ha,Six.speed55 a ha,Six.profile53 a ha,Six.speed53 a ha,Six.profile64 a ha,Six.speed64 a ha,rawKm,rawUm,rawGm,rawK0,rawU0,rawG0,rawP0,rawK1,rawU1,rawG1,rawP1,rawK2,rawU2,rawG2,rawP2,rawK3,rawU3,rawG3,rawP3,rawK4,rawU4,rawG4,rawP4,rawK5,rawU5,rawG5]
  simp only [node0,node274,node275,node276,node400,node401,node405,node406,node407,node408,node409,node245,node244,node255,node254,node0,rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,rawQ5,Int.cast_one,div_eq_mul_inv]
  ring

theorem idc0r1im1 (a : ℝ) (ha : 0 < a) :
    c0r1im1 a = node411 a := by
  simp only [c0r1im1,idc0r0i0 a,idc4r0i4 a,idc0h1i1 a ha,idc0r1i1 a ha,idc0h1im1 a ha,u2r,g2r,u2,center,driftB,driftA,P4.slope,toU,Six.profile11 a ha,Six.speed11 a ha,Six.profile31 a ha,Six.profile22 a ha,Six.speed22 a ha,Six.profile20 a ha,Six.speed20 a ha,Six.profile33 a ha,Six.speed33 a ha,Six.profileT a ha,Six.speed31 a ha,Six.profile44 a ha,Six.speed44 a ha,Six.profile42 a ha,Six.speed42 a ha,Six.profile55 a ha,Six.speed55 a ha,Six.profile53 a ha,Six.speed53 a ha,Six.profile64 a ha,Six.speed64 a ha,rawKm,rawUm,rawGm,rawK0,rawU0,rawG0,rawP0,rawK1,rawU1,rawG1,rawP1,rawK2,rawU2,rawG2,rawP2,rawK3,rawU3,rawG3,rawP3,rawK4,rawU4,rawG4,rawP4,rawK5,rawU5,rawG5]
  simp only [node0,node274,node275,node276,node283,node400,node401,node410,node411,node245,node244,node255,node254,node0,rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,rawQ5,Int.cast_one,div_eq_mul_inv]
  ring

theorem idc4h1i3 (a : ℝ) (ha : 0 < a) :
    c4h1i3 a = node446 a := by
  simp only [c4h1i3,idc0r0i0 a,idc4r0i4 a,idc0h1i1 a ha,idc0r1i1 a ha,idc0h1im1 a ha,idc0r1im1 a ha,u2r,g2r,u2,center,driftB,driftA,P4.slope,toU,Six.profile11 a ha,Six.speed11 a ha,Six.profile31 a ha,Six.profile22 a ha,Six.speed22 a ha,Six.profile20 a ha,Six.speed20 a ha,Six.profile33 a ha,Six.speed33 a ha,Six.profileT a ha,Six.speed31 a ha,Six.profile44 a ha,Six.speed44 a ha,Six.profile42 a ha,Six.speed42 a ha,Six.profile55 a ha,Six.speed55 a ha,Six.profile53 a ha,Six.speed53 a ha,Six.profile64 a ha,Six.speed64 a ha,rawKm,rawUm,rawGm,rawK0,rawU0,rawG0,rawP0,rawK1,rawU1,rawG1,rawP1,rawK2,rawU2,rawG2,rawP2,rawK3,rawU3,rawG3,rawP3,rawK4,rawU4,rawG4,rawP4,rawK5,rawU5,rawG5]
  simp only [node0,node274,node331,node332,node354,node441,node442,node443,node444,node445,node446,node245,node244,node255,node254,node0,rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,rawQ5,Int.cast_one,div_eq_mul_inv]
  ring

theorem idc4r1i3 (a : ℝ) (ha : 0 < a) :
    c4r1i3 a = node449 a := by
  simp only [c4r1i3,idc0r0i0 a,idc4r0i4 a,idc0h1i1 a ha,idc0r1i1 a ha,idc0h1im1 a ha,idc0r1im1 a ha,idc4h1i3 a ha,u2r,g2r,u2,center,driftB,driftA,P4.slope,toU,Six.profile11 a ha,Six.speed11 a ha,Six.profile31 a ha,Six.profile22 a ha,Six.speed22 a ha,Six.profile20 a ha,Six.speed20 a ha,Six.profile33 a ha,Six.speed33 a ha,Six.profileT a ha,Six.speed31 a ha,Six.profile44 a ha,Six.speed44 a ha,Six.profile42 a ha,Six.speed42 a ha,Six.profile55 a ha,Six.speed55 a ha,Six.profile53 a ha,Six.speed53 a ha,Six.profile64 a ha,Six.speed64 a ha,rawKm,rawUm,rawGm,rawK0,rawU0,rawG0,rawP0,rawK1,rawU1,rawG1,rawP1,rawK2,rawU2,rawG2,rawP2,rawK3,rawU3,rawG3,rawP3,rawK4,rawU4,rawG4,rawP4,rawK5,rawU5,rawG5]
  simp only [node0,node274,node331,node332,node441,node442,node447,node448,node449,node245,node244,node255,node254,node0,rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,rawQ5,Int.cast_one,div_eq_mul_inv]
  ring

theorem idc4h1i5 (a : ℝ) (ha : 0 < a) :
    c4h1i5 a = node475 a := by
  simp only [c4h1i5,idc0r0i0 a,idc4r0i4 a,idc0h1i1 a ha,idc0r1i1 a ha,idc0h1im1 a ha,idc0r1im1 a ha,idc4h1i3 a ha,idc4r1i3 a ha,u2r,g2r,u2,center,driftB,driftA,P4.slope,toU,Six.profile11 a ha,Six.speed11 a ha,Six.profile31 a ha,Six.profile22 a ha,Six.speed22 a ha,Six.profile20 a ha,Six.speed20 a ha,Six.profile33 a ha,Six.speed33 a ha,Six.profileT a ha,Six.speed31 a ha,Six.profile44 a ha,Six.speed44 a ha,Six.profile42 a ha,Six.speed42 a ha,Six.profile55 a ha,Six.speed55 a ha,Six.profile53 a ha,Six.speed53 a ha,Six.profile64 a ha,Six.speed64 a ha,rawKm,rawUm,rawGm,rawK0,rawU0,rawG0,rawP0,rawK1,rawU1,rawG1,rawP1,rawK2,rawU2,rawG2,rawP2,rawK3,rawU3,rawG3,rawP3,rawK4,rawU4,rawG4,rawP4,rawK5,rawU5,rawG5]
  simp only [node0,node274,node441,node442,node466,node467,node471,node472,node473,node474,node475,node245,node244,node255,node254,node0,rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,rawQ5,Int.cast_one,div_eq_mul_inv]
  ring

theorem idc4r1i5 (a : ℝ) (ha : 0 < a) :
    c4r1i5 a = node477 a := by
  simp only [c4r1i5,idc0r0i0 a,idc4r0i4 a,idc0h1i1 a ha,idc0r1i1 a ha,idc0h1im1 a ha,idc0r1im1 a ha,idc4h1i3 a ha,idc4r1i3 a ha,idc4h1i5 a ha,u2r,g2r,u2,center,driftB,driftA,P4.slope,toU,Six.profile11 a ha,Six.speed11 a ha,Six.profile31 a ha,Six.profile22 a ha,Six.speed22 a ha,Six.profile20 a ha,Six.speed20 a ha,Six.profile33 a ha,Six.speed33 a ha,Six.profileT a ha,Six.speed31 a ha,Six.profile44 a ha,Six.speed44 a ha,Six.profile42 a ha,Six.speed42 a ha,Six.profile55 a ha,Six.speed55 a ha,Six.profile53 a ha,Six.speed53 a ha,Six.profile64 a ha,Six.speed64 a ha,rawKm,rawUm,rawGm,rawK0,rawU0,rawG0,rawP0,rawK1,rawU1,rawG1,rawP1,rawK2,rawU2,rawG2,rawP2,rawK3,rawU3,rawG3,rawP3,rawK4,rawU4,rawG4,rawP4,rawK5,rawU5,rawG5]
  simp only [node0,node274,node441,node442,node448,node466,node467,node476,node477,node245,node244,node255,node254,node0,rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,rawQ5,Int.cast_one,div_eq_mul_inv]
  ring

theorem idc0h2i2 (a : ℝ) (ha : 0 < a) :
    c0h2i2 a = node315 a := by
  simp only [c0h2i2,idc0r0i0 a,idc4r0i4 a,idc0h1i1 a ha,idc0r1i1 a ha,idc0h1im1 a ha,idc0r1im1 a ha,idc4h1i3 a ha,idc4r1i3 a ha,idc4h1i5 a ha,idc4r1i5 a ha,u2r,g2r,u2,center,driftB,driftA,P4.slope,toU,Six.profile11 a ha,Six.speed11 a ha,Six.profile31 a ha,Six.profile22 a ha,Six.speed22 a ha,Six.profile20 a ha,Six.speed20 a ha,Six.profile33 a ha,Six.speed33 a ha,Six.profileT a ha,Six.speed31 a ha,Six.profile44 a ha,Six.speed44 a ha,Six.profile42 a ha,Six.speed42 a ha,Six.profile55 a ha,Six.speed55 a ha,Six.profile53 a ha,Six.speed53 a ha,Six.profile64 a ha,Six.speed64 a ha,rawKm,rawUm,rawGm,rawK0,rawU0,rawG0,rawP0,rawK1,rawU1,rawG1,rawP1,rawK2,rawU2,rawG2,rawP2,rawK3,rawU3,rawG3,rawP3,rawK4,rawU4,rawG4,rawP4,rawK5,rawU5,rawG5]
  simp only [node0,node297,node298,node302,node303,node304,node305,node306,node307,node308,node309,node310,node311,node312,node313,node314,node315,node245,node244,node255,node254,node0,rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,rawQ5,Int.cast_one,div_eq_mul_inv]
  ring

theorem idc0r2i2 (a : ℝ) (ha : 0 < a) :
    c0r2i2 a = node318 a := by
  simp only [c0r2i2,idc0r0i0 a,idc4r0i4 a,idc0h1i1 a ha,idc0r1i1 a ha,idc0h1im1 a ha,idc0r1im1 a ha,idc4h1i3 a ha,idc4r1i3 a ha,idc4h1i5 a ha,idc4r1i5 a ha,idc0h2i2 a ha,u2r,g2r,u2,center,driftB,driftA,P4.slope,toU,Six.profile11 a ha,Six.speed11 a ha,Six.profile31 a ha,Six.profile22 a ha,Six.speed22 a ha,Six.profile20 a ha,Six.speed20 a ha,Six.profile33 a ha,Six.speed33 a ha,Six.profileT a ha,Six.speed31 a ha,Six.profile44 a ha,Six.speed44 a ha,Six.profile42 a ha,Six.speed42 a ha,Six.profile55 a ha,Six.speed55 a ha,Six.profile53 a ha,Six.speed53 a ha,Six.profile64 a ha,Six.speed64 a ha,rawKm,rawUm,rawGm,rawK0,rawU0,rawG0,rawP0,rawK1,rawU1,rawG1,rawP1,rawK2,rawU2,rawG2,rawP2,rawK3,rawU3,rawG3,rawP3,rawK4,rawU4,rawG4,rawP4,rawK5,rawU5,rawG5]
  simp only [node0,node297,node298,node302,node303,node304,node306,node307,node308,node309,node316,node317,node318,node245,node244,node255,node254,node0,rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,rawQ5,Int.cast_one,div_eq_mul_inv]
  ring

theorem idc0r2i0 (a : ℝ) (ha : 0 < a) :
    c0r2i0 a = node535 a := by
  simp only [c0r2i0,idc0r0i0 a,idc4r0i4 a,idc0h1i1 a ha,idc0r1i1 a ha,idc0h1im1 a ha,idc0r1im1 a ha,idc4h1i3 a ha,idc4r1i3 a ha,idc4h1i5 a ha,idc4r1i5 a ha,idc0h2i2 a ha,idc0r2i2 a ha,u2r,g2r,u2,center,driftB,driftA,P4.slope,toU,Six.profile11 a ha,Six.speed11 a ha,Six.profile31 a ha,Six.profile22 a ha,Six.speed22 a ha,Six.profile20 a ha,Six.speed20 a ha,Six.profile33 a ha,Six.speed33 a ha,Six.profileT a ha,Six.speed31 a ha,Six.profile44 a ha,Six.speed44 a ha,Six.profile42 a ha,Six.speed42 a ha,Six.profile55 a ha,Six.speed55 a ha,Six.profile53 a ha,Six.speed53 a ha,Six.profile64 a ha,Six.speed64 a ha,rawKm,rawUm,rawGm,rawK0,rawU0,rawG0,rawP0,rawK1,rawU1,rawG1,rawP1,rawK2,rawU2,rawG2,rawP2,rawK3,rawU3,rawG3,rawP3,rawK4,rawU4,rawG4,rawP4,rawK5,rawU5,rawG5]
  simp only [node0,node252,node306,node307,node308,node380,node381,node382,node412,node413,node414,node517,node518,node519,node520,node523,node524,node529,node531,node535,node245,node244,node255,node254,node0,rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,rawQ5,Int.cast_one,div_eq_mul_inv]
  ring

theorem idc0L2i0 (a : ℝ) (ha : 0 < a) :
    c0L2i0 a = node420 a + driftA a (-1) * node495 a + driftB a (-1) * node500 a := by
  simp only [c0L2i0,idc0r0i0 a,idc4r0i4 a,idc0h1i1 a ha,idc0r1i1 a ha,idc0h1im1 a ha,idc0r1im1 a ha,idc4h1i3 a ha,idc4r1i3 a ha,idc4h1i5 a ha,idc4r1i5 a ha,idc0h2i2 a ha,idc0r2i2 a ha,idc0r2i0 a ha,u2r,g2r,u2,center,driftB,driftA,P4.slope,toU,Six.profile11 a ha,Six.speed11 a ha,Six.profile31 a ha,Six.profile22 a ha,Six.speed22 a ha,Six.profile20 a ha,Six.speed20 a ha,Six.profile33 a ha,Six.speed33 a ha,Six.profileT a ha,Six.speed31 a ha,Six.profile44 a ha,Six.speed44 a ha,Six.profile42 a ha,Six.speed42 a ha,Six.profile55 a ha,Six.speed55 a ha,Six.profile53 a ha,Six.speed53 a ha,Six.profile64 a ha,Six.speed64 a ha,rawKm,rawUm,rawGm,rawK0,rawU0,rawG0,rawP0,rawK1,rawU1,rawG1,rawP1,rawK2,rawU2,rawG2,rawP2,rawK3,rawU3,rawG3,rawP3,rawK4,rawU4,rawG4,rawP4,rawK5,rawU5,rawG5]
  simp only [node0,node306,node307,node308,node380,node381,node382,node383,node384,node385,node386,node412,node413,node414,node415,node416,node417,node418,node419,node420,node245,node244,node255,node254,node0,rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,rawQ5,Int.cast_one,div_eq_mul_inv]
  ring

theorem idc4L2i4 (a : ℝ) (ha : 0 < a) :
    c4L2i4 a = node484 a + driftA a (-5) * node495 a + driftB a (-5) * node500 a := by
  simp only [c4L2i4,idc0r0i0 a,idc4r0i4 a,idc0h1i1 a ha,idc0r1i1 a ha,idc0h1im1 a ha,idc0r1im1 a ha,idc4h1i3 a ha,idc4r1i3 a ha,idc4h1i5 a ha,idc4r1i5 a ha,idc0h2i2 a ha,idc0r2i2 a ha,idc0r2i0 a ha,u2r,g2r,u2,center,driftB,driftA,P4.slope,toU,Six.profile11 a ha,Six.speed11 a ha,Six.profile31 a ha,Six.profile22 a ha,Six.speed22 a ha,Six.profile20 a ha,Six.speed20 a ha,Six.profile33 a ha,Six.speed33 a ha,Six.profileT a ha,Six.speed31 a ha,Six.profile44 a ha,Six.speed44 a ha,Six.profile42 a ha,Six.speed42 a ha,Six.profile55 a ha,Six.speed55 a ha,Six.profile53 a ha,Six.speed53 a ha,Six.profile64 a ha,Six.speed64 a ha,rawKm,rawUm,rawGm,rawK0,rawU0,rawG0,rawP0,rawK1,rawU1,rawG1,rawP1,rawK2,rawU2,rawG2,rawP2,rawK3,rawU3,rawG3,rawP3,rawK4,rawU4,rawG4,rawP4,rawK5,rawU5,rawG5]
  simp only [node0,node380,node435,node436,node437,node438,node439,node440,node450,node451,node452,node453,node454,node478,node479,node480,node481,node482,node483,node484,node245,node244,node255,node254,node0,rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,rawQ5,Int.cast_one,div_eq_mul_inv]
  ring

theorem idc0h3i3 (a : ℝ) (ha : 0 < a) :
    c0h3i3 a = node355 a := by
  simp only [c0h3i3,idc0r0i0 a,idc4r0i4 a,idc0h1i1 a ha,idc0r1i1 a ha,idc0h1im1 a ha,idc0r1im1 a ha,idc4h1i3 a ha,idc4r1i3 a ha,idc4h1i5 a ha,idc4r1i5 a ha,idc0h2i2 a ha,idc0r2i2 a ha,idc0r2i0 a ha,u2r,g2r,u2,center,driftB,driftA,P4.slope,toU,Six.profile11 a ha,Six.speed11 a ha,Six.profile31 a ha,Six.profile22 a ha,Six.speed22 a ha,Six.profile20 a ha,Six.speed20 a ha,Six.profile33 a ha,Six.speed33 a ha,Six.profileT a ha,Six.speed31 a ha,Six.profile44 a ha,Six.speed44 a ha,Six.profile42 a ha,Six.speed42 a ha,Six.profile55 a ha,Six.speed55 a ha,Six.profile53 a ha,Six.speed53 a ha,Six.profile64 a ha,Six.speed64 a ha,rawKm,rawUm,rawGm,rawK0,rawU0,rawG0,rawP0,rawK1,rawU1,rawG1,rawP1,rawK2,rawU2,rawG2,rawP2,rawK3,rawU3,rawG3,rawP3,rawK4,rawU4,rawG4,rawP4,rawK5,rawU5,rawG5]
  simp only [node0,node331,node332,node336,node337,node338,node339,node340,node341,node342,node343,node344,node345,node346,node347,node348,node349,node350,node351,node352,node353,node354,node355,node245,node244,node255,node254,node0,rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,rawQ5,Int.cast_one,div_eq_mul_inv]
  ring

theorem idc0r3i3 (a : ℝ) (ha : 0 < a) :
    c0r3i3 a = node358 a := by
  simp only [c0r3i3,idc0r0i0 a,idc4r0i4 a,idc0h1i1 a ha,idc0r1i1 a ha,idc0h1im1 a ha,idc0r1im1 a ha,idc4h1i3 a ha,idc4r1i3 a ha,idc4h1i5 a ha,idc4r1i5 a ha,idc0h2i2 a ha,idc0r2i2 a ha,idc0r2i0 a ha,idc0h3i3 a ha,u2r,g2r,u2,center,driftB,driftA,P4.slope,toU,Six.profile11 a ha,Six.speed11 a ha,Six.profile31 a ha,Six.profile22 a ha,Six.speed22 a ha,Six.profile20 a ha,Six.speed20 a ha,Six.profile33 a ha,Six.speed33 a ha,Six.profileT a ha,Six.speed31 a ha,Six.profile44 a ha,Six.speed44 a ha,Six.profile42 a ha,Six.speed42 a ha,Six.profile55 a ha,Six.speed55 a ha,Six.profile53 a ha,Six.speed53 a ha,Six.profile64 a ha,Six.speed64 a ha,rawKm,rawUm,rawGm,rawK0,rawU0,rawG0,rawP0,rawK1,rawU1,rawG1,rawP1,rawK2,rawU2,rawG2,rawP2,rawK3,rawU3,rawG3,rawP3,rawK4,rawU4,rawG4,rawP4,rawK5,rawU5,rawG5]
  simp only [node0,node331,node332,node336,node337,node338,node340,node341,node342,node343,node346,node347,node348,node349,node356,node357,node358,node245,node244,node255,node254,node0,rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,rawQ5,Int.cast_one,div_eq_mul_inv]
  ring

theorem idc0h3i1 (a : ℝ) (ha : 0 < a) :
    c0h3i1 a = node589 a := by
  simp only [c0h3i1,idc0r0i0 a,idc4r0i4 a,idc0h1i1 a ha,idc0r1i1 a ha,idc0h1im1 a ha,idc0r1im1 a ha,idc4h1i3 a ha,idc4r1i3 a ha,idc4h1i5 a ha,idc4r1i5 a ha,idc0h2i2 a ha,idc0r2i2 a ha,idc0r2i0 a ha,idc0h3i3 a ha,idc0r3i3 a ha,u2r,g2r,u2,center,driftB,driftA,P4.slope,toU,Six.profile11 a ha,Six.speed11 a ha,Six.profile31 a ha,Six.profile22 a ha,Six.speed22 a ha,Six.profile20 a ha,Six.speed20 a ha,Six.profile33 a ha,Six.speed33 a ha,Six.profileT a ha,Six.speed31 a ha,Six.profile44 a ha,Six.speed44 a ha,Six.profile42 a ha,Six.speed42 a ha,Six.profile55 a ha,Six.speed55 a ha,Six.profile53 a ha,Six.speed53 a ha,Six.profile64 a ha,Six.speed64 a ha,rawKm,rawUm,rawGm,rawK0,rawU0,rawG0,rawP0,rawK1,rawU1,rawG1,rawP1,rawK2,rawU2,rawG2,rawP2,rawK3,rawU3,rawG3,rawP3,rawK4,rawU4,rawG4,rawP4,rawK5,rawU5,rawG5]
  simp only [node0,node267,node269,node270,node280,node346,node347,node348,node546,node547,node548,node549,node550,node551,node552,node553,node554,node555,node556,node557,node558,node559,node560,node561,node562,node563,node564,node573,node574,node575,node576,node577,node578,node579,node580,node581,node582,node583,node584,node585,node586,node587,node588,node589,node245,node244,node255,node254,node0,rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,rawQ5,Int.cast_one,div_eq_mul_inv]
  ring

theorem idc0r3i1 (a : ℝ) (ha : 0 < a) :
    c0r3i1 a = node592 a := by
  simp only [c0r3i1,idc0r0i0 a,idc4r0i4 a,idc0h1i1 a ha,idc0r1i1 a ha,idc0h1im1 a ha,idc0r1im1 a ha,idc4h1i3 a ha,idc4r1i3 a ha,idc4h1i5 a ha,idc4r1i5 a ha,idc0h2i2 a ha,idc0r2i2 a ha,idc0r2i0 a ha,idc0h3i3 a ha,idc0r3i3 a ha,idc0h3i1 a ha,u2r,g2r,u2,center,driftB,driftA,P4.slope,toU,Six.profile11 a ha,Six.speed11 a ha,Six.profile31 a ha,Six.profile22 a ha,Six.speed22 a ha,Six.profile20 a ha,Six.speed20 a ha,Six.profile33 a ha,Six.speed33 a ha,Six.profileT a ha,Six.speed31 a ha,Six.profile44 a ha,Six.speed44 a ha,Six.profile42 a ha,Six.speed42 a ha,Six.profile55 a ha,Six.speed55 a ha,Six.profile53 a ha,Six.speed53 a ha,Six.profile64 a ha,Six.speed64 a ha,rawKm,rawUm,rawGm,rawK0,rawU0,rawG0,rawP0,rawK1,rawU1,rawG1,rawP1,rawK2,rawU2,rawG2,rawP2,rawK3,rawU3,rawG3,rawP3,rawK4,rawU4,rawG4,rawP4,rawK5,rawU5,rawG5]
  simp only [node0,node267,node269,node270,node346,node347,node348,node546,node548,node549,node550,node551,node554,node555,node556,node557,node560,node561,node562,node563,node575,node576,node581,node582,node584,node590,node591,node592,node245,node244,node255,node254,node0,rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,rawQ5,Int.cast_one,div_eq_mul_inv]
  ring

theorem idc0r4i4 (a : ℝ) (ha : 0 < a) (D F : ℝ) (χ : ℤ → ℝ) :
    c0r4i4 a D F χ = node366 a := by
  simp only [c0r4i4,idc0r0i0 a,idc4r0i4 a,idc0h1i1 a ha,idc0r1i1 a ha,idc0h1im1 a ha,idc0r1im1 a ha,idc4h1i3 a ha,idc4r1i3 a ha,idc4h1i5 a ha,idc4r1i5 a ha,idc0h2i2 a ha,idc0r2i2 a ha,idc0r2i0 a ha,idc0h3i3 a ha,idc0r3i3 a ha,idc0h3i1 a ha,idc0r3i1 a ha,u2r,g2r,u2,center,driftB,driftA,P4.slope,toU,Six.profile11 a ha,Six.speed11 a ha,Six.profile31 a ha,Six.profile22 a ha,Six.speed22 a ha,Six.profile20 a ha,Six.speed20 a ha,Six.profile33 a ha,Six.speed33 a ha,Six.profileT a ha,Six.speed31 a ha,Six.profile44 a ha,Six.speed44 a ha,Six.profile42 a ha,Six.speed42 a ha,Six.profile55 a ha,Six.speed55 a ha,Six.profile53 a ha,Six.speed53 a ha,Six.profile64 a ha,Six.speed64 a ha,rawKm,rawUm,rawGm,rawK0,rawU0,rawG0,rawP0,rawK1,rawU1,rawG1,rawP1,rawK2,rawU2,rawG2,rawP2,rawK3,rawU3,rawG3,rawP3,rawK4,rawU4,rawG4,rawP4,rawK5,rawU5,rawG5]
  simp only [node0,node259,node260,node261,node285,node286,node287,node288,node319,node320,node321,node322,node359,node360,node361,node362,node366,node245,node244,node255,node254,node0,rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,rawQ5,Int.cast_one,div_eq_mul_inv]
  ring

theorem idc0L4i4 (a : ℝ) (ha : 0 < a) (D F : ℝ) (χ : ℤ → ℝ) :
    c0L4i4 a D F χ = node365 a := by
  simp only [c0L4i4,idc0r0i0 a,idc4r0i4 a,idc0h1i1 a ha,idc0r1i1 a ha,idc0h1im1 a ha,idc0r1im1 a ha,idc4h1i3 a ha,idc4r1i3 a ha,idc4h1i5 a ha,idc4r1i5 a ha,idc0h2i2 a ha,idc0r2i2 a ha,idc0r2i0 a ha,idc0h3i3 a ha,idc0r3i3 a ha,idc0h3i1 a ha,idc0r3i1 a ha,idc0r4i4 a ha D F χ,u2r,g2r,u2,center,driftB,driftA,P4.slope,toU,Six.profile11 a ha,Six.speed11 a ha,Six.profile31 a ha,Six.profile22 a ha,Six.speed22 a ha,Six.profile20 a ha,Six.speed20 a ha,Six.profile33 a ha,Six.speed33 a ha,Six.profileT a ha,Six.speed31 a ha,Six.profile44 a ha,Six.speed44 a ha,Six.profile42 a ha,Six.speed42 a ha,Six.profile55 a ha,Six.speed55 a ha,Six.profile53 a ha,Six.speed53 a ha,Six.profile64 a ha,Six.speed64 a ha,rawKm,rawUm,rawGm,rawK0,rawU0,rawG0,rawP0,rawK1,rawU1,rawG1,rawP1,rawK2,rawU2,rawG2,rawP2,rawK3,rawU3,rawG3,rawP3,rawK4,rawU4,rawG4,rawP4,rawK5,rawU5,rawG5]
  simp only [node0,node259,node260,node261,node262,node285,node286,node287,node288,node289,node290,node319,node320,node321,node322,node323,node324,node359,node360,node361,node362,node363,node364,node365,node245,node244,node255,node254,node0,rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,rawQ5,Int.cast_one,div_eq_mul_inv]
  ring

theorem idc0h4i2 (a : ℝ) (ha : 0 < a) (D F : ℝ) (χ : ℤ → ℝ) :
    c0h4i2 a D F χ = node658 a := by
  simp only [c0h4i2,idc0r0i0 a,idc4r0i4 a,idc0h1i1 a ha,idc0r1i1 a ha,idc0h1im1 a ha,idc0r1im1 a ha,idc4h1i3 a ha,idc4r1i3 a ha,idc4h1i5 a ha,idc4r1i5 a ha,idc0h2i2 a ha,idc0r2i2 a ha,idc0r2i0 a ha,idc0h3i3 a ha,idc0r3i3 a ha,idc0h3i1 a ha,idc0r3i1 a ha,idc0r4i4 a ha D F χ,idc0L4i4 a ha D F χ,u2r,g2r,u2,center,driftB,driftA,P4.slope,toU,Six.profile11 a ha,Six.speed11 a ha,Six.profile31 a ha,Six.profile22 a ha,Six.speed22 a ha,Six.profile20 a ha,Six.speed20 a ha,Six.profile33 a ha,Six.speed33 a ha,Six.profileT a ha,Six.speed31 a ha,Six.profile44 a ha,Six.speed44 a ha,Six.profile42 a ha,Six.speed42 a ha,Six.profile55 a ha,Six.speed55 a ha,Six.profile53 a ha,Six.speed53 a ha,Six.profile64 a ha,Six.speed64 a ha,rawKm,rawUm,rawGm,rawK0,rawU0,rawG0,rawP0,rawK1,rawU1,rawG1,rawP1,rawK2,rawU2,rawG2,rawP2,rawK3,rawU3,rawG3,rawP3,rawK4,rawU4,rawG4,rawP4,rawK5,rawU5,rawG5]
  simp only [node0,node295,node297,node298,node314,node359,node360,node361,node603,node604,node605,node606,node607,node608,node609,node610,node611,node612,node613,node614,node615,node616,node617,node618,node619,node620,node621,node622,node623,node624,node625,node626,node627,node628,node629,node630,node631,node640,node641,node642,node643,node644,node645,node646,node647,node648,node649,node650,node651,node652,node653,node654,node655,node656,node657,node658,node245,node244,node255,node254,node0,rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,rawQ5,Int.cast_one,div_eq_mul_inv]
  ring

theorem idc0r4i2 (a : ℝ) (ha : 0 < a) (D F : ℝ) (χ : ℤ → ℝ) :
    c0r4i2 a D F χ = node661 a := by
  simp only [c0r4i2,idc0r0i0 a,idc4r0i4 a,idc0h1i1 a ha,idc0r1i1 a ha,idc0h1im1 a ha,idc0r1im1 a ha,idc4h1i3 a ha,idc4r1i3 a ha,idc4h1i5 a ha,idc4r1i5 a ha,idc0h2i2 a ha,idc0r2i2 a ha,idc0r2i0 a ha,idc0h3i3 a ha,idc0r3i3 a ha,idc0h3i1 a ha,idc0r3i1 a ha,idc0r4i4 a ha D F χ,idc0L4i4 a ha D F χ,idc0h4i2 a ha D F χ,u2r,g2r,u2,center,driftB,driftA,P4.slope,toU,Six.profile11 a ha,Six.speed11 a ha,Six.profile31 a ha,Six.profile22 a ha,Six.speed22 a ha,Six.profile20 a ha,Six.speed20 a ha,Six.profile33 a ha,Six.speed33 a ha,Six.profileT a ha,Six.speed31 a ha,Six.profile44 a ha,Six.speed44 a ha,Six.profile42 a ha,Six.speed42 a ha,Six.profile55 a ha,Six.speed55 a ha,Six.profile53 a ha,Six.speed53 a ha,Six.profile64 a ha,Six.speed64 a ha,rawKm,rawUm,rawGm,rawK0,rawU0,rawG0,rawP0,rawK1,rawU1,rawG1,rawP1,rawK2,rawU2,rawG2,rawP2,rawK3,rawU3,rawG3,rawP3,rawK4,rawU4,rawG4,rawP4,rawK5,rawU5,rawG5]
  simp only [node0,node295,node297,node298,node359,node360,node361,node603,node604,node605,node607,node608,node609,node610,node613,node614,node617,node618,node621,node622,node623,node624,node627,node628,node629,node630,node642,node643,node648,node649,node650,node651,node653,node659,node660,node661,node245,node244,node255,node254,node0,rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,rawQ5,Int.cast_one,div_eq_mul_inv]
  ring

theorem idc0h5i3 (a : ℝ) (ha : 0 < a) (D F : ℝ) (χ : ℤ → ℝ) :
    c0h5i3 a D F χ = node748 a := by
  simp only [c0h5i3,idc0r0i0 a,idc4r0i4 a,idc0h1i1 a ha,idc0r1i1 a ha,idc0h1im1 a ha,idc0r1im1 a ha,idc4h1i3 a ha,idc4r1i3 a ha,idc4h1i5 a ha,idc4r1i5 a ha,idc0h2i2 a ha,idc0r2i2 a ha,idc0r2i0 a ha,idc0h3i3 a ha,idc0r3i3 a ha,idc0h3i1 a ha,idc0r3i1 a ha,idc0r4i4 a ha D F χ,idc0L4i4 a ha D F χ,idc0h4i2 a ha D F χ,idc0r4i2 a ha D F χ,u2r,g2r,u2,center,driftB,driftA,P4.slope,toU,Six.profile11 a ha,Six.speed11 a ha,Six.profile31 a ha,Six.profile22 a ha,Six.speed22 a ha,Six.profile20 a ha,Six.speed20 a ha,Six.profile33 a ha,Six.speed33 a ha,Six.profileT a ha,Six.speed31 a ha,Six.profile44 a ha,Six.speed44 a ha,Six.profile42 a ha,Six.speed42 a ha,Six.profile55 a ha,Six.speed55 a ha,Six.profile53 a ha,Six.speed53 a ha,Six.profile64 a ha,Six.speed64 a ha,rawKm,rawUm,rawGm,rawK0,rawU0,rawG0,rawP0,rawK1,rawU1,rawG1,rawP1,rawK2,rawU2,rawG2,rawP2,rawK3,rawU3,rawG3,rawP3,rawK4,rawU4,rawG4,rawP4,rawK5,rawU5,rawG5]
  simp only [node0,node329,node331,node332,node354,node680,node681,node682,node683,node684,node685,node686,node687,node688,node689,node690,node691,node692,node693,node694,node695,node696,node697,node698,node699,node700,node701,node702,node703,node704,node705,node706,node707,node708,node709,node710,node711,node712,node713,node714,node715,node716,node717,node718,node719,node720,node729,node730,node731,node732,node733,node734,node735,node736,node737,node738,node739,node740,node741,node742,node743,node744,node745,node746,node747,node748,node245,node244,node255,node254,node0,rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,rawQ5,Int.cast_one,div_eq_mul_inv]
  ring

theorem idc0r5i3 (a : ℝ) (ha : 0 < a) (D F : ℝ) (χ : ℤ → ℝ) :
    c0r5i3 a D F χ = node751 a := by
  simp only [c0r5i3,idc0r0i0 a,idc4r0i4 a,idc0h1i1 a ha,idc0r1i1 a ha,idc0h1im1 a ha,idc0r1im1 a ha,idc4h1i3 a ha,idc4r1i3 a ha,idc4h1i5 a ha,idc4r1i5 a ha,idc0h2i2 a ha,idc0r2i2 a ha,idc0r2i0 a ha,idc0h3i3 a ha,idc0r3i3 a ha,idc0h3i1 a ha,idc0r3i1 a ha,idc0r4i4 a ha D F χ,idc0L4i4 a ha D F χ,idc0h4i2 a ha D F χ,idc0r4i2 a ha D F χ,idc0h5i3 a ha D F χ,u2r,g2r,u2,center,driftB,driftA,P4.slope,toU,Six.profile11 a ha,Six.speed11 a ha,Six.profile31 a ha,Six.profile22 a ha,Six.speed22 a ha,Six.profile20 a ha,Six.speed20 a ha,Six.profile33 a ha,Six.speed33 a ha,Six.profileT a ha,Six.speed31 a ha,Six.profile44 a ha,Six.speed44 a ha,Six.profile42 a ha,Six.speed42 a ha,Six.profile55 a ha,Six.speed55 a ha,Six.profile53 a ha,Six.speed53 a ha,Six.profile64 a ha,Six.speed64 a ha,rawKm,rawUm,rawGm,rawK0,rawU0,rawG0,rawP0,rawK1,rawU1,rawG1,rawP1,rawK2,rawU2,rawG2,rawP2,rawK3,rawU3,rawG3,rawP3,rawK4,rawU4,rawG4,rawP4,rawK5,rawU5,rawG5]
  simp only [node0,node329,node331,node332,node680,node681,node682,node684,node685,node686,node687,node690,node691,node692,node693,node696,node697,node700,node701,node704,node705,node706,node707,node710,node711,node712,node713,node716,node717,node718,node719,node731,node732,node737,node738,node739,node740,node742,node743,node749,node750,node751,node245,node244,node255,node254,node0,rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,rawQ5,Int.cast_one,div_eq_mul_inv]
  ring

theorem idc0h5i5 (a : ℝ) (ha : 0 < a) (D F : ℝ) (χ : ℤ → ℝ) :
    c0h5i5 a D F χ = node784 a := by
  simp only [c0h5i5,idc0r0i0 a,idc4r0i4 a,idc0h1i1 a ha,idc0r1i1 a ha,idc0h1im1 a ha,idc0r1im1 a ha,idc4h1i3 a ha,idc4r1i3 a ha,idc4h1i5 a ha,idc4r1i5 a ha,idc0h2i2 a ha,idc0r2i2 a ha,idc0r2i0 a ha,idc0h3i3 a ha,idc0r3i3 a ha,idc0h3i1 a ha,idc0r3i1 a ha,idc0r4i4 a ha D F χ,idc0L4i4 a ha D F χ,idc0h4i2 a ha D F χ,idc0r4i2 a ha D F χ,idc0h5i3 a ha D F χ,idc0r5i3 a ha D F χ,u2r,g2r,u2,center,driftB,driftA,P4.slope,toU,Six.profile11 a ha,Six.speed11 a ha,Six.profile31 a ha,Six.profile22 a ha,Six.speed22 a ha,Six.profile20 a ha,Six.speed20 a ha,Six.profile33 a ha,Six.speed33 a ha,Six.profileT a ha,Six.speed31 a ha,Six.profile44 a ha,Six.speed44 a ha,Six.profile42 a ha,Six.speed42 a ha,Six.profile55 a ha,Six.speed55 a ha,Six.profile53 a ha,Six.speed53 a ha,Six.profile64 a ha,Six.speed64 a ha,rawKm,rawUm,rawGm,rawK0,rawU0,rawG0,rawP0,rawK1,rawU1,rawG1,rawP1,rawK2,rawU2,rawG2,rawP2,rawK3,rawU3,rawG3,rawP3,rawK4,rawU4,rawG4,rawP4,rawK5,rawU5,rawG5]
  simp only [node0,node466,node467,node474,node742,node757,node758,node759,node760,node761,node762,node763,node764,node765,node766,node767,node768,node769,node770,node771,node772,node773,node774,node775,node776,node777,node778,node779,node780,node781,node782,node783,node784,node245,node244,node255,node254,node0,rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,rawQ5,Int.cast_one,div_eq_mul_inv]
  ring

theorem idc0r5i5 (a : ℝ) (ha : 0 < a) (D F : ℝ) (χ : ℤ → ℝ) :
    c0r5i5 a D F χ = node787 a := by
  simp only [c0r5i5,idc0r0i0 a,idc4r0i4 a,idc0h1i1 a ha,idc0r1i1 a ha,idc0h1im1 a ha,idc0r1im1 a ha,idc4h1i3 a ha,idc4r1i3 a ha,idc4h1i5 a ha,idc4r1i5 a ha,idc0h2i2 a ha,idc0r2i2 a ha,idc0r2i0 a ha,idc0h3i3 a ha,idc0r3i3 a ha,idc0h3i1 a ha,idc0r3i1 a ha,idc0r4i4 a ha D F χ,idc0L4i4 a ha D F χ,idc0h4i2 a ha D F χ,idc0r4i2 a ha D F χ,idc0h5i3 a ha D F χ,idc0r5i3 a ha D F χ,idc0h5i5 a ha D F χ,u2r,g2r,u2,center,driftB,driftA,P4.slope,toU,Six.profile11 a ha,Six.speed11 a ha,Six.profile31 a ha,Six.profile22 a ha,Six.speed22 a ha,Six.profile20 a ha,Six.speed20 a ha,Six.profile33 a ha,Six.speed33 a ha,Six.profileT a ha,Six.speed31 a ha,Six.profile44 a ha,Six.speed44 a ha,Six.profile42 a ha,Six.speed42 a ha,Six.profile55 a ha,Six.speed55 a ha,Six.profile53 a ha,Six.speed53 a ha,Six.profile64 a ha,Six.speed64 a ha,rawKm,rawUm,rawGm,rawK0,rawU0,rawG0,rawP0,rawK1,rawU1,rawG1,rawP1,rawK2,rawU2,rawG2,rawP2,rawK3,rawU3,rawG3,rawP3,rawK4,rawU4,rawG4,rawP4,rawK5,rawU5,rawG5]
  simp only [node0,node466,node467,node742,node757,node758,node759,node761,node762,node763,node764,node767,node768,node769,node770,node773,node774,node775,node776,node779,node785,node786,node787,node245,node244,node255,node254,node0,rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,rawQ5,Int.cast_one,div_eq_mul_inv]
  ring

theorem idc0L6i4 (a : ℝ) (ha : 0 < a) (D F : ℝ) (χ : ℤ → ℝ) :
    c0L6i4 a D F χ = node794 a := by
  simp only [c0L6i4,idc0r0i0 a,idc4r0i4 a,idc0h1i1 a ha,idc0r1i1 a ha,idc0h1im1 a ha,idc0r1im1 a ha,idc4h1i3 a ha,idc4r1i3 a ha,idc4h1i5 a ha,idc4r1i5 a ha,idc0h2i2 a ha,idc0r2i2 a ha,idc0r2i0 a ha,idc0h3i3 a ha,idc0r3i3 a ha,idc0h3i1 a ha,idc0r3i1 a ha,idc0r4i4 a ha D F χ,idc0L4i4 a ha D F χ,idc0h4i2 a ha D F χ,idc0r4i2 a ha D F χ,idc0h5i3 a ha D F χ,idc0r5i3 a ha D F χ,idc0h5i5 a ha D F χ,idc0r5i5 a ha D F χ,u2r,g2r,u2,center,driftB,driftA,P4.slope,toU,Six.profile11 a ha,Six.speed11 a ha,Six.profile31 a ha,Six.profile22 a ha,Six.speed22 a ha,Six.profile20 a ha,Six.speed20 a ha,Six.profile33 a ha,Six.speed33 a ha,Six.profileT a ha,Six.speed31 a ha,Six.profile44 a ha,Six.speed44 a ha,Six.profile42 a ha,Six.speed42 a ha,Six.profile55 a ha,Six.speed55 a ha,Six.profile53 a ha,Six.speed53 a ha,Six.profile64 a ha,Six.speed64 a ha,rawKm,rawUm,rawGm,rawK0,rawU0,rawG0,rawP0,rawK1,rawU1,rawG1,rawP1,rawK2,rawU2,rawG2,rawP2,rawK3,rawU3,rawG3,rawP3,rawK4,rawU4,rawG4,rawP4,rawK5,rawU5,rawG5]
  simp only [node0,node242,node501,node502,node503,node504,node505,node506,node507,node508,node509,node510,node511,node512,node513,node514,node515,node516,node536,node537,node538,node539,node540,node541,node542,node543,node544,node545,node593,node594,node595,node596,node597,node598,node599,node600,node601,node602,node662,node663,node664,node665,node666,node667,node668,node669,node670,node671,node672,node673,node674,node675,node678,node679,node752,node753,node754,node755,node756,node788,node789,node790,node791,node792,node793,node794,node245,node244,node255,node254,node0,rawQm,rawQ0,rawQ1,rawQ2,rawQ3,rawQ4,rawQ5,Int.cast_one,div_eq_mul_inv]
  ring

end HPTBW.Six
