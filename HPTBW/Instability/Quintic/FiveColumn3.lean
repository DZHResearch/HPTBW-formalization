import HPTBW.Instability.Quintic.FivePaths

/-!
# Equations for the second resonant column (p = 3)
-/

noncomputable section
open Finset
namespace HPTBW.Five
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
attribute [local irreducible] etaC velC tauC

open Raw
set_option linter.unusedSectionVars false
variable {a D F : ℝ} {z : ℂ} {χ : ℤ → ℝ} (ha : 0 < a) (hx : 1/2 < P3.loc a)
    (v : Rows a (center a D F) χ (-4) z)
include ha hx

theorem eqc3h0i3 : v.h 0 (-4) = 1 := by
  have h := v.bc 0 (by decide) (-4)
  norm_num at h
  exact h

theorem eqc3r0i3 : v.r 0 (-4) = ((c3r0i3 a):ℂ) := by
  rw [v.top 0 (by decide) (-4)]
  norm_num only [dlU0,dlM0,cvetaC0,cvvelC0]
  simp only [eqc3h0i3 ha hx v,c3r0i3,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc3L0i3 : v.L 0 (-4) = (0:ℂ) := by
  rw [v.at_res ha 0 (by decide) (-4) (by decide),Rows.force]
  norm_num only [dlU0,dlM0,cvetaC0,cvvelC0]
  simp only [g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]



theorem eqc3h1i2 : v.h 1 (-3) = ((c3h1i2 a):ℂ) := by
  rw [v.off ha hx 1 (by decide) (-3) (by decide),Rows.force]
  norm_num only [dlU1,dlM1,cvetaC1,cvvelC1]
  have o0i1 := v.vanish ha hx 0 (by decide) (-2) (by unfold Rows.away; decide) (by decide)
  simp only [o0i1.1,o0i1.2.1,eqc3h0i3 ha hx v,eqc3r0i3 ha hx v,c3h1i2,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc3r1i2 : v.r 1 (-3) = ((c3r1i2 a):ℂ) := by
  rw [v.top 1 (by decide) (-3)]
  norm_num only [dlU1,dlM1,cvetaC1,cvvelC1]
  have o0i1 := v.vanish ha hx 0 (by decide) (-2) (by unfold Rows.away; decide) (by decide)
  simp only [o0i1.1,o0i1.2.1,eqc3h0i3 ha hx v,eqc3r0i3 ha hx v,eqc3h1i2 ha hx v,c3r1i2,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc3h1i4 : v.h 1 (-5) = ((c3h1i4 a):ℂ) := by
  rw [v.off ha hx 1 (by decide) (-5) (by decide),Rows.force]
  norm_num only [dlU1,dlM1,cvetaC1,cvvelC1]
  have o0i5 := v.vanish ha hx 0 (by decide) (-6) (by unfold Rows.away; decide) (by decide)
  simp only [eqc3h0i3 ha hx v,eqc3r0i3 ha hx v,o0i5.1,o0i5.2.1,c3h1i4,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc3r1i4 : v.r 1 (-5) = ((c3r1i4 a):ℂ) := by
  rw [v.top 1 (by decide) (-5)]
  norm_num only [dlU1,dlM1,cvetaC1,cvvelC1]
  have o0i5 := v.vanish ha hx 0 (by decide) (-6) (by unfold Rows.away; decide) (by decide)
  simp only [eqc3h0i3 ha hx v,eqc3r0i3 ha hx v,o0i5.1,o0i5.2.1,eqc3h1i4 ha hx v,c3r1i4,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc3h2i1 : v.h 2 (-2) = ((c3h2i1 a):ℂ) := by
  rw [v.off ha hx 2 (by decide) (-2) (by decide),Rows.force]
  norm_num only [dlU2,dlM2,cvetaC2,cvvelC2]
  have o0im1 := v.vanish ha hx 0 (by decide) 0 (by unfold Rows.away; decide) (by decide)
  have o0i1 := v.vanish ha hx 0 (by decide) (-2) (by unfold Rows.away; decide) (by decide)
  have o1i0 := v.vanish ha hx 1 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  simp only [o0im1.1,o0im1.2.1,o0i1.1,o0i1.2.1,eqc3h0i3 ha hx v,eqc3r0i3 ha hx v,o1i0.1,o1i0.2.1,eqc3h1i2 ha hx v,eqc3r1i2 ha hx v,c3h2i1,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc3r2i1 : v.r 2 (-2) = ((c3r2i1 a):ℂ) := by
  rw [v.top 2 (by decide) (-2)]
  norm_num only [dlU2,dlM2,cvetaC2,cvvelC2]
  have o0im1 := v.vanish ha hx 0 (by decide) 0 (by unfold Rows.away; decide) (by decide)
  have o0i1 := v.vanish ha hx 0 (by decide) (-2) (by unfold Rows.away; decide) (by decide)
  have o1i0 := v.vanish ha hx 1 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  simp only [o0im1.1,o0im1.2.1,o0i1.1,o0i1.2.1,eqc3h0i3 ha hx v,eqc3r0i3 ha hx v,o1i0.1,o1i0.2.1,eqc3h1i2 ha hx v,eqc3r1i2 ha hx v,eqc3h2i1 ha hx v,c3r2i1,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc3h2i3 : v.h 2 (-4) = 0 := by
  have h := v.bc 2 (by decide) (-4)
  norm_num at h
  exact h

theorem eqc3r2i3 : v.r 2 (-4) = ((c3r2i3 a):ℂ) := by
  rw [v.top 2 (by decide) (-4)]
  norm_num only [dlU2,dlM2,cvetaC2,cvvelC2]
  have o0i1 := v.vanish ha hx 0 (by decide) (-2) (by unfold Rows.away; decide) (by decide)
  have o0i5 := v.vanish ha hx 0 (by decide) (-6) (by unfold Rows.away; decide) (by decide)
  simp only [o0i1.1,o0i1.2.1,eqc3h0i3 ha hx v,eqc3r0i3 ha hx v,o0i5.1,o0i5.2.1,eqc3h1i2 ha hx v,eqc3r1i2 ha hx v,eqc3h1i4 ha hx v,eqc3r1i4 ha hx v,eqc3h2i3 ha hx v,c3r2i3,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc3L2i3 : v.L 2 (-4) = ((c3L2i3 a):ℂ) := by
  rw [v.at_res ha 2 (by decide) (-4) (by decide),Rows.force]
  norm_num only [dlU2,dlM2,cvetaC2,cvvelC2]
  have o0i1 := v.vanish ha hx 0 (by decide) (-2) (by unfold Rows.away; decide) (by decide)
  have o0i5 := v.vanish ha hx 0 (by decide) (-6) (by unfold Rows.away; decide) (by decide)
  simp only [o0i1.1,o0i1.2.1,eqc3h0i3 ha hx v,eqc3r0i3 ha hx v,o0i5.1,o0i5.2.1,eqc3h1i2 ha hx v,eqc3r1i2 ha hx v,eqc3h1i4 ha hx v,eqc3r1i4 ha hx v,c3L2i3,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc3h2i5 : v.h 2 (-6) = ((c3h2i5 a):ℂ) := by
  rw [v.off ha hx 2 (by decide) (-6) (by decide),Rows.force]
  norm_num only [dlU2,dlM2,cvetaC2,cvvelC2]
  have o0i5 := v.vanish ha hx 0 (by decide) (-6) (by unfold Rows.away; decide) (by decide)
  have o0i7 := v.vanish ha hx 0 (by decide) (-8) (by unfold Rows.away; decide) (by decide)
  have o1i6 := v.vanish ha hx 1 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  simp only [eqc3h0i3 ha hx v,eqc3r0i3 ha hx v,o0i5.1,o0i5.2.1,o0i7.1,o0i7.2.1,eqc3h1i4 ha hx v,eqc3r1i4 ha hx v,o1i6.1,o1i6.2.1,c3h2i5,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc3r2i5 : v.r 2 (-6) = ((c3r2i5 a):ℂ) := by
  rw [v.top 2 (by decide) (-6)]
  norm_num only [dlU2,dlM2,cvetaC2,cvvelC2]
  have o0i5 := v.vanish ha hx 0 (by decide) (-6) (by unfold Rows.away; decide) (by decide)
  have o0i7 := v.vanish ha hx 0 (by decide) (-8) (by unfold Rows.away; decide) (by decide)
  have o1i6 := v.vanish ha hx 1 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  simp only [eqc3h0i3 ha hx v,eqc3r0i3 ha hx v,o0i5.1,o0i5.2.1,o0i7.1,o0i7.2.1,eqc3h1i4 ha hx v,eqc3r1i4 ha hx v,o1i6.1,o1i6.2.1,eqc3h2i5 ha hx v,c3r2i5,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc3h3i2 : v.h 3 (-3) = ((c3h3i2 a):ℂ) := by
  rw [v.off ha hx 3 (by decide) (-3) (by decide),Rows.force]
  norm_num only [dlU3,dlM3,cvetaC3,cvvelC3]
  have o0im1 := v.vanish ha hx 0 (by decide) 0 (by unfold Rows.away; decide) (by decide)
  have o0i1 := v.vanish ha hx 0 (by decide) (-2) (by unfold Rows.away; decide) (by decide)
  have o0i5 := v.vanish ha hx 0 (by decide) (-6) (by unfold Rows.away; decide) (by decide)
  have o1i0 := v.vanish ha hx 1 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  simp only [o0im1.1,o0im1.2.1,o0i1.1,o0i1.2.1,eqc3h0i3 ha hx v,eqc3r0i3 ha hx v,o0i5.1,o0i5.2.1,o1i0.1,o1i0.2.1,eqc3h1i2 ha hx v,eqc3r1i2 ha hx v,eqc3h1i4 ha hx v,eqc3r1i4 ha hx v,eqc3h2i1 ha hx v,eqc3r2i1 ha hx v,eqc3h2i3 ha hx v,eqc3r2i3 ha hx v,c3h3i2,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc3r3i2 : v.r 3 (-3) = ((c3r3i2 a):ℂ) := by
  rw [v.top 3 (by decide) (-3)]
  norm_num only [dlU3,dlM3,cvetaC3,cvvelC3]
  have o0im1 := v.vanish ha hx 0 (by decide) 0 (by unfold Rows.away; decide) (by decide)
  have o0i1 := v.vanish ha hx 0 (by decide) (-2) (by unfold Rows.away; decide) (by decide)
  have o0i5 := v.vanish ha hx 0 (by decide) (-6) (by unfold Rows.away; decide) (by decide)
  have o1i0 := v.vanish ha hx 1 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  simp only [o0im1.1,o0im1.2.1,o0i1.1,o0i1.2.1,eqc3h0i3 ha hx v,eqc3r0i3 ha hx v,o0i5.1,o0i5.2.1,o1i0.1,o1i0.2.1,eqc3h1i2 ha hx v,eqc3r1i2 ha hx v,eqc3h1i4 ha hx v,eqc3r1i4 ha hx v,eqc3h2i1 ha hx v,eqc3r2i1 ha hx v,eqc3h2i3 ha hx v,eqc3r2i3 ha hx v,eqc3h3i2 ha hx v,c3r3i2,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc3h3i4 : v.h 3 (-5) = ((c3h3i4 a):ℂ) := by
  rw [v.off ha hx 3 (by decide) (-5) (by decide),Rows.force]
  norm_num only [dlU3,dlM3,cvetaC3,cvvelC3]
  have o0i1 := v.vanish ha hx 0 (by decide) (-2) (by unfold Rows.away; decide) (by decide)
  have o0i5 := v.vanish ha hx 0 (by decide) (-6) (by unfold Rows.away; decide) (by decide)
  have o0i7 := v.vanish ha hx 0 (by decide) (-8) (by unfold Rows.away; decide) (by decide)
  have o1i6 := v.vanish ha hx 1 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  simp only [o0i1.1,o0i1.2.1,eqc3h0i3 ha hx v,eqc3r0i3 ha hx v,o0i5.1,o0i5.2.1,o0i7.1,o0i7.2.1,eqc3h1i2 ha hx v,eqc3r1i2 ha hx v,eqc3h1i4 ha hx v,eqc3r1i4 ha hx v,o1i6.1,o1i6.2.1,eqc3h2i3 ha hx v,eqc3r2i3 ha hx v,eqc3h2i5 ha hx v,eqc3r2i5 ha hx v,c3h3i4,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc3r3i4 : v.r 3 (-5) = ((c3r3i4 a):ℂ) := by
  rw [v.top 3 (by decide) (-5)]
  norm_num only [dlU3,dlM3,cvetaC3,cvvelC3]
  have o0i1 := v.vanish ha hx 0 (by decide) (-2) (by unfold Rows.away; decide) (by decide)
  have o0i5 := v.vanish ha hx 0 (by decide) (-6) (by unfold Rows.away; decide) (by decide)
  have o0i7 := v.vanish ha hx 0 (by decide) (-8) (by unfold Rows.away; decide) (by decide)
  have o1i6 := v.vanish ha hx 1 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  simp only [o0i1.1,o0i1.2.1,eqc3h0i3 ha hx v,eqc3r0i3 ha hx v,o0i5.1,o0i5.2.1,o0i7.1,o0i7.2.1,eqc3h1i2 ha hx v,eqc3r1i2 ha hx v,eqc3h1i4 ha hx v,eqc3r1i4 ha hx v,o1i6.1,o1i6.2.1,eqc3h2i3 ha hx v,eqc3r2i3 ha hx v,eqc3h2i5 ha hx v,eqc3r2i5 ha hx v,eqc3h3i4 ha hx v,c3r3i4,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc3L4i3 : v.L 4 (-4) = (((c3L4i3 a χ) + driftA a (-4) * F + driftB a (-4) * D):ℂ) := by
  rw [v.at_res ha 4 (by decide) (-4) (by decide),Rows.force]
  norm_num only [dlU4,dlM4,cvetaC4,cvvelC4]
  have o0im1 := v.vanish ha hx 0 (by decide) 0 (by unfold Rows.away; decide) (by decide)
  have o0i1 := v.vanish ha hx 0 (by decide) (-2) (by unfold Rows.away; decide) (by decide)
  have o0i5 := v.vanish ha hx 0 (by decide) (-6) (by unfold Rows.away; decide) (by decide)
  have o0i7 := v.vanish ha hx 0 (by decide) (-8) (by unfold Rows.away; decide) (by decide)
  have o1i0 := v.vanish ha hx 1 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  have o1i6 := v.vanish ha hx 1 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  simp only [o0im1.1,o0im1.2.1,o0i1.1,o0i1.2.1,eqc3h0i3 ha hx v,eqc3r0i3 ha hx v,o0i5.1,o0i5.2.1,o0i7.1,o0i7.2.1,o1i0.1,o1i0.2.1,eqc3h1i2 ha hx v,eqc3r1i2 ha hx v,eqc3h1i4 ha hx v,eqc3r1i4 ha hx v,o1i6.1,o1i6.2.1,eqc3h2i1 ha hx v,eqc3r2i1 ha hx v,eqc3h2i3 ha hx v,eqc3r2i3 ha hx v,eqc3h2i5 ha hx v,eqc3r2i5 ha hx v,eqc3h3i2 ha hx v,eqc3r3i2 ha hx v,eqc3h3i4 ha hx v,eqc3r3i4 ha hx v,c3L4i3,driftB,driftA,P3.slope,c3r0i3,u0,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc3L5i3 : v.L 5 (-4) = (driftA a (-4):ℂ)*z := by
  rw [v.at_res ha 5 (by decide) (-4) (by decide),Rows.force]
  norm_num only [dlU5,dlM5,cvetaC5,cvvelC5]
  have o0im2 := v.vanish ha hx 0 (by decide) 1 (by unfold Rows.away; decide) (by decide)
  have o0i0 := v.vanish ha hx 0 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o0i4 := v.vanish ha hx 0 (by decide) (-5) (by unfold Rows.away; decide) (by decide)
  have o0i6 := v.vanish ha hx 0 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  have o0i8 := v.vanish ha hx 0 (by decide) (-9) (by unfold Rows.away; decide) (by decide)
  have o1im1 := v.vanish ha hx 1 (by decide) 0 (by unfold Rows.away; decide) (by decide)
  have o1i1 := v.vanish ha hx 1 (by decide) (-2) (by unfold Rows.away; decide) (by decide)
  have o1i3 := v.vanish ha hx 1 (by decide) (-4) (by unfold Rows.away; decide) (by decide)
  have o1i5 := v.vanish ha hx 1 (by decide) (-6) (by unfold Rows.away; decide) (by decide)
  have o1i7 := v.vanish ha hx 1 (by decide) (-8) (by unfold Rows.away; decide) (by decide)
  have o2i0 := v.vanish ha hx 2 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  have o2i2 := v.vanish ha hx 2 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o2i4 := v.vanish ha hx 2 (by decide) (-5) (by unfold Rows.away; decide) (by decide)
  have o2i6 := v.vanish ha hx 2 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  have o3i1 := v.vanish ha hx 3 (by decide) (-2) (by unfold Rows.away; decide) (by decide)
  have o3i3 := v.vanish ha hx 3 (by decide) (-4) (by unfold Rows.away; decide) (by decide)
  have o3i5 := v.vanish ha hx 3 (by decide) (-6) (by unfold Rows.away; decide) (by decide)
  have o4i2 := v.vanish ha hx 4 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o4i4 := v.vanish ha hx 4 (by decide) (-5) (by unfold Rows.away; decide) (by decide)
  simp only [o0im2.1,o0im2.2.1,o0i0.1,o0i0.2.1,o0i2.1,o0i2.2.1,eqc3h0i3 ha hx v,eqc3r0i3 ha hx v,o0i4.1,o0i4.2.1,o0i6.1,o0i6.2.1,o0i8.1,o0i8.2.1,o1im1.1,o1im1.2.1,o1i1.1,o1i1.2.1,o1i3.1,o1i3.2.1,o1i5.1,o1i5.2.1,o1i7.1,o1i7.2.1,o2i0.1,o2i0.2.1,o2i2.1,o2i2.2.1,o2i4.1,o2i4.2.1,o2i6.1,o2i6.2.1,o3i1.1,o3i1.2.1,o3i3.1,o3i3.2.1,o3i5.1,o3i5.2.1,o4i2.1,o4i2.2.1,o4i4.1,o4i4.2.1,driftB,driftA,P3.slope,c3r0i3,u0,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

end HPTBW.Five
