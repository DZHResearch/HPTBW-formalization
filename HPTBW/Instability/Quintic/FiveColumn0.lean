import HPTBW.Instability.Quintic.FivePaths

/-!
# Equations for the column based at zero (p = 3)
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
    (v : Rows a (center a D F) χ (-1) z)
include ha hx

theorem eqc0h0i0 : v.h 0 (-1) = 1 := by
  have h := v.bc 0 (by decide) (-1)
  norm_num at h
  exact h

theorem eqc0r0i0 : v.r 0 (-1) = ((c0r0i0 a):ℂ) := by
  rw [v.top 0 (by decide) (-1)]
  norm_num only [dlU0,dlM0,cvetaC0,cvvelC0]
  simp only [eqc0h0i0 ha hx v,c0r0i0,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc0L0i0 : v.L 0 (-1) = (0:ℂ) := by
  rw [v.at_res ha 0 (by decide) (-1) (by decide),Rows.force]
  norm_num only [dlU0,dlM0,cvetaC0,cvvelC0]
  simp only [g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]



theorem eqc0h1im1 : v.h 1 0 = ((c0h1im1 a):ℂ) := by
  rw [v.off ha hx 1 (by decide) 0 (by decide),Rows.force]
  norm_num only [dlU1,dlM1,cvetaC1,cvvelC1]
  have o0im2 := v.vanish ha hx 0 (by decide) 1 (by unfold Rows.away; decide) (by decide)
  simp only [o0im2.1,o0im2.2.1,eqc0h0i0 ha hx v,eqc0r0i0 ha hx v,c0h1im1,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc0r1im1 : v.r 1 0 = ((c0r1im1 a):ℂ) := by
  rw [v.top 1 (by decide) 0]
  norm_num only [dlU1,dlM1,cvetaC1,cvvelC1]
  have o0im2 := v.vanish ha hx 0 (by decide) 1 (by unfold Rows.away; decide) (by decide)
  simp only [o0im2.1,o0im2.2.1,eqc0h0i0 ha hx v,eqc0r0i0 ha hx v,eqc0h1im1 ha hx v,c0r1im1,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc0h1i1 : v.h 1 (-2) = ((c0h1i1 a):ℂ) := by
  rw [v.off ha hx 1 (by decide) (-2) (by decide),Rows.force]
  norm_num only [dlU1,dlM1,cvetaC1,cvvelC1]
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  simp only [eqc0h0i0 ha hx v,eqc0r0i0 ha hx v,o0i2.1,o0i2.2.1,c0h1i1,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc0r1i1 : v.r 1 (-2) = ((c0r1i1 a):ℂ) := by
  rw [v.top 1 (by decide) (-2)]
  norm_num only [dlU1,dlM1,cvetaC1,cvvelC1]
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  simp only [eqc0h0i0 ha hx v,eqc0r0i0 ha hx v,o0i2.1,o0i2.2.1,eqc0h1i1 ha hx v,c0r1i1,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc0h2im2 : v.h 2 1 = ((c0h2im2 a):ℂ) := by
  rw [v.off ha hx 2 (by decide) 1 (by decide),Rows.force]
  norm_num only [dlU2,dlM2,cvetaC2,cvvelC2]
  have o0im4 := v.vanish ha hx 0 (by decide) 3 (by unfold Rows.away; decide) (by decide)
  have o0im2 := v.vanish ha hx 0 (by decide) 1 (by unfold Rows.away; decide) (by decide)
  have o1im3 := v.vanish ha hx 1 (by decide) 2 (by unfold Rows.away; decide) (by decide)
  simp only [o0im4.1,o0im4.2.1,o0im2.1,o0im2.2.1,eqc0h0i0 ha hx v,eqc0r0i0 ha hx v,o1im3.1,o1im3.2.1,eqc0h1im1 ha hx v,eqc0r1im1 ha hx v,c0h2im2,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc0r2im2 : v.r 2 1 = ((c0r2im2 a):ℂ) := by
  rw [v.top 2 (by decide) 1]
  norm_num only [dlU2,dlM2,cvetaC2,cvvelC2]
  have o0im4 := v.vanish ha hx 0 (by decide) 3 (by unfold Rows.away; decide) (by decide)
  have o0im2 := v.vanish ha hx 0 (by decide) 1 (by unfold Rows.away; decide) (by decide)
  have o1im3 := v.vanish ha hx 1 (by decide) 2 (by unfold Rows.away; decide) (by decide)
  simp only [o0im4.1,o0im4.2.1,o0im2.1,o0im2.2.1,eqc0h0i0 ha hx v,eqc0r0i0 ha hx v,o1im3.1,o1im3.2.1,eqc0h1im1 ha hx v,eqc0r1im1 ha hx v,eqc0h2im2 ha hx v,c0r2im2,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc0h2i0 : v.h 2 (-1) = 0 := by
  have h := v.bc 2 (by decide) (-1)
  norm_num at h
  exact h

theorem eqc0r2i0 : v.r 2 (-1) = ((c0r2i0 a):ℂ) := by
  rw [v.top 2 (by decide) (-1)]
  norm_num only [dlU2,dlM2,cvetaC2,cvvelC2]
  have o0im2 := v.vanish ha hx 0 (by decide) 1 (by unfold Rows.away; decide) (by decide)
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  simp only [o0im2.1,o0im2.2.1,eqc0h0i0 ha hx v,eqc0r0i0 ha hx v,o0i2.1,o0i2.2.1,eqc0h1im1 ha hx v,eqc0r1im1 ha hx v,eqc0h1i1 ha hx v,eqc0r1i1 ha hx v,eqc0h2i0 ha hx v,c0r2i0,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc0L2i0 : v.L 2 (-1) = ((c0L2i0 a):ℂ) := by
  rw [v.at_res ha 2 (by decide) (-1) (by decide),Rows.force]
  norm_num only [dlU2,dlM2,cvetaC2,cvvelC2]
  have o0im2 := v.vanish ha hx 0 (by decide) 1 (by unfold Rows.away; decide) (by decide)
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  simp only [o0im2.1,o0im2.2.1,eqc0h0i0 ha hx v,eqc0r0i0 ha hx v,o0i2.1,o0i2.2.1,eqc0h1im1 ha hx v,eqc0r1im1 ha hx v,eqc0h1i1 ha hx v,eqc0r1i1 ha hx v,c0L2i0,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc0h2i2 : v.h 2 (-3) = ((c0h2i2 a):ℂ) := by
  rw [v.off ha hx 2 (by decide) (-3) (by decide),Rows.force]
  norm_num only [dlU2,dlM2,cvetaC2,cvvelC2]
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o0i4 := v.vanish ha hx 0 (by decide) (-5) (by unfold Rows.away; decide) (by decide)
  have o1i3 := v.vanish ha hx 1 (by decide) (-4) (by unfold Rows.away; decide) (by decide)
  simp only [eqc0h0i0 ha hx v,eqc0r0i0 ha hx v,o0i2.1,o0i2.2.1,o0i4.1,o0i4.2.1,eqc0h1i1 ha hx v,eqc0r1i1 ha hx v,o1i3.1,o1i3.2.1,c0h2i2,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc0r2i2 : v.r 2 (-3) = ((c0r2i2 a):ℂ) := by
  rw [v.top 2 (by decide) (-3)]
  norm_num only [dlU2,dlM2,cvetaC2,cvvelC2]
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o0i4 := v.vanish ha hx 0 (by decide) (-5) (by unfold Rows.away; decide) (by decide)
  have o1i3 := v.vanish ha hx 1 (by decide) (-4) (by unfold Rows.away; decide) (by decide)
  simp only [eqc0h0i0 ha hx v,eqc0r0i0 ha hx v,o0i2.1,o0i2.2.1,o0i4.1,o0i4.2.1,eqc0h1i1 ha hx v,eqc0r1i1 ha hx v,o1i3.1,o1i3.2.1,eqc0h2i2 ha hx v,c0r2i2,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc0h3im1 : v.h 3 0 = ((c0h3im1 a):ℂ) := by
  rw [v.off ha hx 3 (by decide) 0 (by decide),Rows.force]
  norm_num only [dlU3,dlM3,cvetaC3,cvvelC3]
  have o0im4 := v.vanish ha hx 0 (by decide) 3 (by unfold Rows.away; decide) (by decide)
  have o0im2 := v.vanish ha hx 0 (by decide) 1 (by unfold Rows.away; decide) (by decide)
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o1im3 := v.vanish ha hx 1 (by decide) 2 (by unfold Rows.away; decide) (by decide)
  simp only [o0im4.1,o0im4.2.1,o0im2.1,o0im2.2.1,eqc0h0i0 ha hx v,eqc0r0i0 ha hx v,o0i2.1,o0i2.2.1,o1im3.1,o1im3.2.1,eqc0h1im1 ha hx v,eqc0r1im1 ha hx v,eqc0h1i1 ha hx v,eqc0r1i1 ha hx v,eqc0h2im2 ha hx v,eqc0r2im2 ha hx v,eqc0h2i0 ha hx v,eqc0r2i0 ha hx v,c0h3im1,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc0r3im1 : v.r 3 0 = ((c0r3im1 a):ℂ) := by
  rw [v.top 3 (by decide) 0]
  norm_num only [dlU3,dlM3,cvetaC3,cvvelC3]
  have o0im4 := v.vanish ha hx 0 (by decide) 3 (by unfold Rows.away; decide) (by decide)
  have o0im2 := v.vanish ha hx 0 (by decide) 1 (by unfold Rows.away; decide) (by decide)
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o1im3 := v.vanish ha hx 1 (by decide) 2 (by unfold Rows.away; decide) (by decide)
  simp only [o0im4.1,o0im4.2.1,o0im2.1,o0im2.2.1,eqc0h0i0 ha hx v,eqc0r0i0 ha hx v,o0i2.1,o0i2.2.1,o1im3.1,o1im3.2.1,eqc0h1im1 ha hx v,eqc0r1im1 ha hx v,eqc0h1i1 ha hx v,eqc0r1i1 ha hx v,eqc0h2im2 ha hx v,eqc0r2im2 ha hx v,eqc0h2i0 ha hx v,eqc0r2i0 ha hx v,eqc0h3im1 ha hx v,c0r3im1,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc0h3i1 : v.h 3 (-2) = ((c0h3i1 a):ℂ) := by
  rw [v.off ha hx 3 (by decide) (-2) (by decide),Rows.force]
  norm_num only [dlU3,dlM3,cvetaC3,cvvelC3]
  have o0im2 := v.vanish ha hx 0 (by decide) 1 (by unfold Rows.away; decide) (by decide)
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o0i4 := v.vanish ha hx 0 (by decide) (-5) (by unfold Rows.away; decide) (by decide)
  have o1i3 := v.vanish ha hx 1 (by decide) (-4) (by unfold Rows.away; decide) (by decide)
  simp only [o0im2.1,o0im2.2.1,eqc0h0i0 ha hx v,eqc0r0i0 ha hx v,o0i2.1,o0i2.2.1,o0i4.1,o0i4.2.1,eqc0h1im1 ha hx v,eqc0r1im1 ha hx v,eqc0h1i1 ha hx v,eqc0r1i1 ha hx v,o1i3.1,o1i3.2.1,eqc0h2i0 ha hx v,eqc0r2i0 ha hx v,eqc0h2i2 ha hx v,eqc0r2i2 ha hx v,c0h3i1,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc0r3i1 : v.r 3 (-2) = ((c0r3i1 a):ℂ) := by
  rw [v.top 3 (by decide) (-2)]
  norm_num only [dlU3,dlM3,cvetaC3,cvvelC3]
  have o0im2 := v.vanish ha hx 0 (by decide) 1 (by unfold Rows.away; decide) (by decide)
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o0i4 := v.vanish ha hx 0 (by decide) (-5) (by unfold Rows.away; decide) (by decide)
  have o1i3 := v.vanish ha hx 1 (by decide) (-4) (by unfold Rows.away; decide) (by decide)
  simp only [o0im2.1,o0im2.2.1,eqc0h0i0 ha hx v,eqc0r0i0 ha hx v,o0i2.1,o0i2.2.1,o0i4.1,o0i4.2.1,eqc0h1im1 ha hx v,eqc0r1im1 ha hx v,eqc0h1i1 ha hx v,eqc0r1i1 ha hx v,o1i3.1,o1i3.2.1,eqc0h2i0 ha hx v,eqc0r2i0 ha hx v,eqc0h2i2 ha hx v,eqc0r2i2 ha hx v,eqc0h3i1 ha hx v,c0r3i1,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc0h3i3 : v.h 3 (-4) = 0 := by
  have h := v.bc 3 (by decide) (-4)
  norm_num at h
  exact h

theorem eqc0r3i3 : v.r 3 (-4) = ((c0r3i3 a):ℂ) := by
  rw [v.top 3 (by decide) (-4)]
  norm_num only [dlU3,dlM3,cvetaC3,cvvelC3]
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o0i4 := v.vanish ha hx 0 (by decide) (-5) (by unfold Rows.away; decide) (by decide)
  have o0i6 := v.vanish ha hx 0 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  have o1i3 := v.vanish ha hx 1 (by decide) (-4) (by unfold Rows.away; decide) (by decide)
  have o1i5 := v.vanish ha hx 1 (by decide) (-6) (by unfold Rows.away; decide) (by decide)
  have o2i4 := v.vanish ha hx 2 (by decide) (-5) (by unfold Rows.away; decide) (by decide)
  simp only [eqc0h0i0 ha hx v,eqc0r0i0 ha hx v,o0i2.1,o0i2.2.1,o0i4.1,o0i4.2.1,o0i6.1,o0i6.2.1,eqc0h1i1 ha hx v,eqc0r1i1 ha hx v,o1i3.1,o1i3.2.1,o1i5.1,o1i5.2.1,eqc0h2i2 ha hx v,eqc0r2i2 ha hx v,o2i4.1,o2i4.2.1,eqc0h3i3 ha hx v,c0r3i3,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc0L3i3 : v.L 3 (-4) = ((c0L3i3 a):ℂ) := by
  rw [v.at_res ha 3 (by decide) (-4) (by decide),Rows.force]
  norm_num only [dlU3,dlM3,cvetaC3,cvvelC3]
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o0i4 := v.vanish ha hx 0 (by decide) (-5) (by unfold Rows.away; decide) (by decide)
  have o0i6 := v.vanish ha hx 0 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  have o1i3 := v.vanish ha hx 1 (by decide) (-4) (by unfold Rows.away; decide) (by decide)
  have o1i5 := v.vanish ha hx 1 (by decide) (-6) (by unfold Rows.away; decide) (by decide)
  have o2i4 := v.vanish ha hx 2 (by decide) (-5) (by unfold Rows.away; decide) (by decide)
  simp only [eqc0h0i0 ha hx v,eqc0r0i0 ha hx v,o0i2.1,o0i2.2.1,o0i4.1,o0i4.2.1,o0i6.1,o0i6.2.1,eqc0h1i1 ha hx v,eqc0r1i1 ha hx v,o1i3.1,o1i3.2.1,o1i5.1,o1i5.2.1,eqc0h2i2 ha hx v,eqc0r2i2 ha hx v,o2i4.1,o2i4.2.1,c0L3i3,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc0h4i2 : v.h 4 (-3) = ((c0h4i2 a):ℂ) := by
  rw [v.off ha hx 4 (by decide) (-3) (by decide),Rows.force]
  norm_num only [dlU4,dlM4,cvetaC4,cvvelC4]
  have o0im2 := v.vanish ha hx 0 (by decide) 1 (by unfold Rows.away; decide) (by decide)
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o0i4 := v.vanish ha hx 0 (by decide) (-5) (by unfold Rows.away; decide) (by decide)
  have o0i6 := v.vanish ha hx 0 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  have o1i3 := v.vanish ha hx 1 (by decide) (-4) (by unfold Rows.away; decide) (by decide)
  have o1i5 := v.vanish ha hx 1 (by decide) (-6) (by unfold Rows.away; decide) (by decide)
  have o2i4 := v.vanish ha hx 2 (by decide) (-5) (by unfold Rows.away; decide) (by decide)
  simp only [o0im2.1,o0im2.2.1,eqc0h0i0 ha hx v,eqc0r0i0 ha hx v,o0i2.1,o0i2.2.1,o0i4.1,o0i4.2.1,o0i6.1,o0i6.2.1,eqc0h1im1 ha hx v,eqc0r1im1 ha hx v,eqc0h1i1 ha hx v,eqc0r1i1 ha hx v,o1i3.1,o1i3.2.1,o1i5.1,o1i5.2.1,eqc0h2i0 ha hx v,eqc0r2i0 ha hx v,eqc0h2i2 ha hx v,eqc0r2i2 ha hx v,o2i4.1,o2i4.2.1,eqc0h3i1 ha hx v,eqc0r3i1 ha hx v,eqc0h3i3 ha hx v,eqc0r3i3 ha hx v,c0h4i2,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc0r4i2 : v.r 4 (-3) = ((c0r4i2 a):ℂ) := by
  rw [v.top 4 (by decide) (-3)]
  norm_num only [dlU4,dlM4,cvetaC4,cvvelC4]
  have o0im2 := v.vanish ha hx 0 (by decide) 1 (by unfold Rows.away; decide) (by decide)
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o0i4 := v.vanish ha hx 0 (by decide) (-5) (by unfold Rows.away; decide) (by decide)
  have o0i6 := v.vanish ha hx 0 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  have o1i3 := v.vanish ha hx 1 (by decide) (-4) (by unfold Rows.away; decide) (by decide)
  have o1i5 := v.vanish ha hx 1 (by decide) (-6) (by unfold Rows.away; decide) (by decide)
  have o2i4 := v.vanish ha hx 2 (by decide) (-5) (by unfold Rows.away; decide) (by decide)
  simp only [o0im2.1,o0im2.2.1,eqc0h0i0 ha hx v,eqc0r0i0 ha hx v,o0i2.1,o0i2.2.1,o0i4.1,o0i4.2.1,o0i6.1,o0i6.2.1,eqc0h1im1 ha hx v,eqc0r1im1 ha hx v,eqc0h1i1 ha hx v,eqc0r1i1 ha hx v,o1i3.1,o1i3.2.1,o1i5.1,o1i5.2.1,eqc0h2i0 ha hx v,eqc0r2i0 ha hx v,eqc0h2i2 ha hx v,eqc0r2i2 ha hx v,o2i4.1,o2i4.2.1,eqc0h3i1 ha hx v,eqc0r3i1 ha hx v,eqc0h3i3 ha hx v,eqc0r3i3 ha hx v,eqc0h4i2 ha hx v,c0r4i2,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc0h4i4 : v.h 4 (-5) = ((c0h4i4 a):ℂ) := by
  rw [v.off ha hx 4 (by decide) (-5) (by decide),Rows.force]
  norm_num only [dlU4,dlM4,cvetaC4,cvvelC4]
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o0i4 := v.vanish ha hx 0 (by decide) (-5) (by unfold Rows.away; decide) (by decide)
  have o0i6 := v.vanish ha hx 0 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  have o0i8 := v.vanish ha hx 0 (by decide) (-9) (by unfold Rows.away; decide) (by decide)
  have o1i3 := v.vanish ha hx 1 (by decide) (-4) (by unfold Rows.away; decide) (by decide)
  have o1i5 := v.vanish ha hx 1 (by decide) (-6) (by unfold Rows.away; decide) (by decide)
  have o1i7 := v.vanish ha hx 1 (by decide) (-8) (by unfold Rows.away; decide) (by decide)
  have o2i4 := v.vanish ha hx 2 (by decide) (-5) (by unfold Rows.away; decide) (by decide)
  have o2i6 := v.vanish ha hx 2 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  have o3i5 := v.vanish ha hx 3 (by decide) (-6) (by unfold Rows.away; decide) (by decide)
  simp only [eqc0h0i0 ha hx v,eqc0r0i0 ha hx v,o0i2.1,o0i2.2.1,o0i4.1,o0i4.2.1,o0i6.1,o0i6.2.1,o0i8.1,o0i8.2.1,eqc0h1i1 ha hx v,eqc0r1i1 ha hx v,o1i3.1,o1i3.2.1,o1i5.1,o1i5.2.1,o1i7.1,o1i7.2.1,eqc0h2i2 ha hx v,eqc0r2i2 ha hx v,o2i4.1,o2i4.2.1,o2i6.1,o2i6.2.1,eqc0h3i3 ha hx v,eqc0r3i3 ha hx v,o3i5.1,o3i5.2.1,c0h4i4,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc0r4i4 : v.r 4 (-5) = ((c0r4i4 a):ℂ) := by
  rw [v.top 4 (by decide) (-5)]
  norm_num only [dlU4,dlM4,cvetaC4,cvvelC4]
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o0i4 := v.vanish ha hx 0 (by decide) (-5) (by unfold Rows.away; decide) (by decide)
  have o0i6 := v.vanish ha hx 0 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  have o0i8 := v.vanish ha hx 0 (by decide) (-9) (by unfold Rows.away; decide) (by decide)
  have o1i3 := v.vanish ha hx 1 (by decide) (-4) (by unfold Rows.away; decide) (by decide)
  have o1i5 := v.vanish ha hx 1 (by decide) (-6) (by unfold Rows.away; decide) (by decide)
  have o1i7 := v.vanish ha hx 1 (by decide) (-8) (by unfold Rows.away; decide) (by decide)
  have o2i4 := v.vanish ha hx 2 (by decide) (-5) (by unfold Rows.away; decide) (by decide)
  have o2i6 := v.vanish ha hx 2 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  have o3i5 := v.vanish ha hx 3 (by decide) (-6) (by unfold Rows.away; decide) (by decide)
  simp only [eqc0h0i0 ha hx v,eqc0r0i0 ha hx v,o0i2.1,o0i2.2.1,o0i4.1,o0i4.2.1,o0i6.1,o0i6.2.1,o0i8.1,o0i8.2.1,eqc0h1i1 ha hx v,eqc0r1i1 ha hx v,o1i3.1,o1i3.2.1,o1i5.1,o1i5.2.1,o1i7.1,o1i7.2.1,eqc0h2i2 ha hx v,eqc0r2i2 ha hx v,o2i4.1,o2i4.2.1,o2i6.1,o2i6.2.1,eqc0h3i3 ha hx v,eqc0r3i3 ha hx v,o3i5.1,o3i5.2.1,eqc0h4i4 ha hx v,c0r4i4,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc0L4i0 : v.L 4 (-1) = (((c0L4i0 a χ) + driftA a (-1) * F + driftB a (-1) * D):ℂ) := by
  rw [v.at_res ha 4 (by decide) (-1) (by decide),Rows.force]
  norm_num only [dlU4,dlM4,cvetaC4,cvvelC4]
  have o0im4 := v.vanish ha hx 0 (by decide) 3 (by unfold Rows.away; decide) (by decide)
  have o0im2 := v.vanish ha hx 0 (by decide) 1 (by unfold Rows.away; decide) (by decide)
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o0i4 := v.vanish ha hx 0 (by decide) (-5) (by unfold Rows.away; decide) (by decide)
  have o1im3 := v.vanish ha hx 1 (by decide) 2 (by unfold Rows.away; decide) (by decide)
  have o1i3 := v.vanish ha hx 1 (by decide) (-4) (by unfold Rows.away; decide) (by decide)
  simp only [o0im4.1,o0im4.2.1,o0im2.1,o0im2.2.1,eqc0h0i0 ha hx v,eqc0r0i0 ha hx v,o0i2.1,o0i2.2.1,o0i4.1,o0i4.2.1,o1im3.1,o1im3.2.1,eqc0h1im1 ha hx v,eqc0r1im1 ha hx v,eqc0h1i1 ha hx v,eqc0r1i1 ha hx v,o1i3.1,o1i3.2.1,eqc0h2im2 ha hx v,eqc0r2im2 ha hx v,eqc0h2i0 ha hx v,eqc0r2i0 ha hx v,eqc0h2i2 ha hx v,eqc0r2i2 ha hx v,eqc0h3im1 ha hx v,eqc0r3im1 ha hx v,eqc0h3i1 ha hx v,eqc0r3i1 ha hx v,c0L4i0,driftB,driftA,P3.slope,c0r0i0,u0,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc0L5i3 : v.L 5 (-4) = ((c0L5i3 a):ℂ) := by
  rw [v.at_res ha 5 (by decide) (-4) (by decide),Rows.force]
  norm_num only [dlU5,dlM5,cvetaC5,cvvelC5]
  have o0im2 := v.vanish ha hx 0 (by decide) 1 (by unfold Rows.away; decide) (by decide)
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o0i3 := v.vanish ha hx 0 (by decide) (-4) (by unfold Rows.away; decide) (by decide)
  have o0i4 := v.vanish ha hx 0 (by decide) (-5) (by unfold Rows.away; decide) (by decide)
  have o0i6 := v.vanish ha hx 0 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  have o0i8 := v.vanish ha hx 0 (by decide) (-9) (by unfold Rows.away; decide) (by decide)
  have o1i3 := v.vanish ha hx 1 (by decide) (-4) (by unfold Rows.away; decide) (by decide)
  have o1i5 := v.vanish ha hx 1 (by decide) (-6) (by unfold Rows.away; decide) (by decide)
  have o1i7 := v.vanish ha hx 1 (by decide) (-8) (by unfold Rows.away; decide) (by decide)
  have o2i4 := v.vanish ha hx 2 (by decide) (-5) (by unfold Rows.away; decide) (by decide)
  have o2i6 := v.vanish ha hx 2 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  have o3i5 := v.vanish ha hx 3 (by decide) (-6) (by unfold Rows.away; decide) (by decide)
  simp only [o0im2.1,o0im2.2.1,eqc0h0i0 ha hx v,eqc0r0i0 ha hx v,o0i2.1,o0i2.2.1,o0i3.1,o0i3.2.1,o0i4.1,o0i4.2.1,o0i6.1,o0i6.2.1,o0i8.1,o0i8.2.1,eqc0h1im1 ha hx v,eqc0r1im1 ha hx v,eqc0h1i1 ha hx v,eqc0r1i1 ha hx v,o1i3.1,o1i3.2.1,o1i5.1,o1i5.2.1,o1i7.1,o1i7.2.1,eqc0h2i0 ha hx v,eqc0r2i0 ha hx v,eqc0h2i2 ha hx v,eqc0r2i2 ha hx v,o2i4.1,o2i4.2.1,o2i6.1,o2i6.2.1,eqc0h3i1 ha hx v,eqc0r3i1 ha hx v,eqc0h3i3 ha hx v,eqc0r3i3 ha hx v,o3i5.1,o3i5.2.1,eqc0h4i2 ha hx v,eqc0r4i2 ha hx v,eqc0h4i4 ha hx v,eqc0r4i4 ha hx v,c0L5i3,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

theorem eqc0L5i0 : v.L 5 (-1) = (driftA a (-1):ℂ)*z := by
  rw [v.at_res ha 5 (by decide) (-1) (by decide),Rows.force]
  norm_num only [dlU5,dlM5,cvetaC5,cvvelC5]
  have o0im5 := v.vanish ha hx 0 (by decide) 4 (by unfold Rows.away; decide) (by decide)
  have o0im3 := v.vanish ha hx 0 (by decide) 2 (by unfold Rows.away; decide) (by decide)
  have o0im1 := v.vanish ha hx 0 (by decide) 0 (by unfold Rows.away; decide) (by decide)
  have o0i1 := v.vanish ha hx 0 (by decide) (-2) (by unfold Rows.away; decide) (by decide)
  have o0i3 := v.vanish ha hx 0 (by decide) (-4) (by unfold Rows.away; decide) (by decide)
  have o0i5 := v.vanish ha hx 0 (by decide) (-6) (by unfold Rows.away; decide) (by decide)
  have o1im4 := v.vanish ha hx 1 (by decide) 3 (by unfold Rows.away; decide) (by decide)
  have o1im2 := v.vanish ha hx 1 (by decide) 1 (by unfold Rows.away; decide) (by decide)
  have o1i0 := v.vanish ha hx 1 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  have o1i2 := v.vanish ha hx 1 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o1i4 := v.vanish ha hx 1 (by decide) (-5) (by unfold Rows.away; decide) (by decide)
  have o2im3 := v.vanish ha hx 2 (by decide) 2 (by unfold Rows.away; decide) (by decide)
  have o2im1 := v.vanish ha hx 2 (by decide) 0 (by unfold Rows.away; decide) (by decide)
  have o2i1 := v.vanish ha hx 2 (by decide) (-2) (by unfold Rows.away; decide) (by decide)
  have o2i3 := v.vanish ha hx 2 (by decide) (-4) (by unfold Rows.away; decide) (by decide)
  have o3im2 := v.vanish ha hx 3 (by decide) 1 (by unfold Rows.away; decide) (by decide)
  have o3i0 := v.vanish ha hx 3 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  have o3i2 := v.vanish ha hx 3 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o4im1 := v.vanish ha hx 4 (by decide) 0 (by unfold Rows.away; decide) (by decide)
  have o4i1 := v.vanish ha hx 4 (by decide) (-2) (by unfold Rows.away; decide) (by decide)
  simp only [o0im5.1,o0im5.2.1,o0im3.1,o0im3.2.1,o0im1.1,o0im1.2.1,eqc0h0i0 ha hx v,eqc0r0i0 ha hx v,o0i1.1,o0i1.2.1,o0i3.1,o0i3.2.1,o0i5.1,o0i5.2.1,o1im4.1,o1im4.2.1,o1im2.1,o1im2.2.1,o1i0.1,o1i0.2.1,o1i2.1,o1i2.2.1,o1i4.1,o1i4.2.1,o2im3.1,o2im3.2.1,o2im1.1,o2im1.2.1,o2i1.1,o2i1.2.1,o2i3.1,o2i3.2.1,o3im2.1,o3im2.2.1,o3i0.1,o3i0.2.1,o3i2.1,o3i2.2.1,o4im1.1,o4im1.2.1,o4i1.1,o4i1.2.1,driftB,driftA,P3.slope,c0r0i0,u0,g2r,u2r,g4r,u4r,m2,m4,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast
  ring

end HPTBW.Five
