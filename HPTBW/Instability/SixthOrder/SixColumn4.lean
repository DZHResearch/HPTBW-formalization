import HPTBW.Instability.SixthOrder.SixPaths

/-!
# Equations for the second resonant column (p = 4)
-/

noncomputable section
open Finset
namespace HPTBW.Six
open HPTBW.Five HPTBW.P4
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
attribute [local irreducible] etaC velC tauC

set_option linter.unusedSectionVars false
set_option maxHeartbeats 8000000
variable {a D F X W : ℝ} {z : ℂ} {χ : ℤ → ℝ} (ha : 0 < a) (hx : P4.loc a ∈ Set.Ioo (1:ℝ) (3/2))
    (v : Rows a (center a D F X W) χ (-5) z)
include ha hx

theorem eqc4h0i4 : v.h 0 (-5) = 1 := by
  have h := v.bc 0 (by decide) (-5)
  norm_num at h
  exact h

theorem eqc4r0i4 : v.r 0 (-5) = ((c4r0i4 a):ℂ) := by
  rw [v.top 0 (by decide) (-5)]
  norm_num only [dlU0,dlM0,cvetaC0,cvvelC0]
  simp only [eqc4h0i4 ha hx v,c4r0i4,g2r,u2r,g4r,u4r,g6r,u6r,m2,m4,u6,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast; ring

theorem eqc4L0i4 : v.L 0 (-5) = (0:ℂ) := by
  rw [v.at_res ha 0 (by decide) (-5) (by decide),Rows.force]
  norm_num only [dlU0,dlM0,cvetaC0,cvvelC0]
  simp only [g2r,u2r,g4r,u4r,g6r,u6r,m2,m4,u6,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]

theorem eqc4h1i3 : v.h 1 (-4) = ((c4h1i3 a):ℂ) := by
  rw [v.off ha hx 1 (by decide) (-4) (by decide),Rows.force]
  norm_num only [dlU1,dlM1,cvetaC1,cvvelC1]
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  simp only [o0i2.1,o0i2.2.1,eqc4h0i4 ha hx v,eqc4r0i4 ha hx v,c4h1i3,g2r,u2r,g4r,u4r,g6r,u6r,m2,m4,u6,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast; ring

theorem eqc4r1i3 : v.r 1 (-4) = ((c4r1i3 a):ℂ) := by
  rw [v.top 1 (by decide) (-4)]
  norm_num only [dlU1,dlM1,cvetaC1,cvvelC1]
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  simp only [o0i2.1,o0i2.2.1,eqc4h0i4 ha hx v,eqc4r0i4 ha hx v,eqc4h1i3 ha hx v,c4r1i3,g2r,u2r,g4r,u4r,g6r,u6r,m2,m4,u6,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast; ring

theorem eqc4h1i5 : v.h 1 (-6) = ((c4h1i5 a):ℂ) := by
  rw [v.off ha hx 1 (by decide) (-6) (by decide),Rows.force]
  norm_num only [dlU1,dlM1,cvetaC1,cvvelC1]
  have o0i6 := v.vanish ha hx 0 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  simp only [eqc4h0i4 ha hx v,eqc4r0i4 ha hx v,o0i6.1,o0i6.2.1,c4h1i5,g2r,u2r,g4r,u4r,g6r,u6r,m2,m4,u6,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast; ring

theorem eqc4r1i5 : v.r 1 (-6) = ((c4r1i5 a):ℂ) := by
  rw [v.top 1 (by decide) (-6)]
  norm_num only [dlU1,dlM1,cvetaC1,cvvelC1]
  have o0i6 := v.vanish ha hx 0 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  simp only [eqc4h0i4 ha hx v,eqc4r0i4 ha hx v,o0i6.1,o0i6.2.1,eqc4h1i5 ha hx v,c4r1i5,g2r,u2r,g4r,u4r,g6r,u6r,m2,m4,u6,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast; ring

theorem eqc4h2i2 : v.h 2 (-3) = ((c4h2i2 a):ℂ) := by
  rw [v.off ha hx 2 (by decide) (-3) (by decide),Rows.force]
  norm_num only [dlU2,dlM2,cvetaC2,cvvelC2]
  have o0i0 := v.vanish ha hx 0 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o1i1 := v.vanish ha hx 1 (by decide) (-2) (by unfold Rows.away; decide) (by decide)
  simp only [o0i0.1,o0i0.2.1,o0i2.1,o0i2.2.1,eqc4h0i4 ha hx v,eqc4r0i4 ha hx v,o1i1.1,o1i1.2.1,eqc4h1i3 ha hx v,eqc4r1i3 ha hx v,c4h2i2,g2r,u2r,g4r,u4r,g6r,u6r,m2,m4,u6,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast; ring

theorem eqc4r2i2 : v.r 2 (-3) = ((c4r2i2 a):ℂ) := by
  rw [v.top 2 (by decide) (-3)]
  norm_num only [dlU2,dlM2,cvetaC2,cvvelC2]
  have o0i0 := v.vanish ha hx 0 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o1i1 := v.vanish ha hx 1 (by decide) (-2) (by unfold Rows.away; decide) (by decide)
  simp only [o0i0.1,o0i0.2.1,o0i2.1,o0i2.2.1,eqc4h0i4 ha hx v,eqc4r0i4 ha hx v,o1i1.1,o1i1.2.1,eqc4h1i3 ha hx v,eqc4r1i3 ha hx v,eqc4h2i2 ha hx v,c4r2i2,g2r,u2r,g4r,u4r,g6r,u6r,m2,m4,u6,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast; ring

theorem eqc4h2i4 : v.h 2 (-5) = 0 := by
  have h := v.bc 2 (by decide) (-5)
  norm_num at h
  exact h

theorem eqc4r2i4 : v.r 2 (-5) = ((c4r2i4 a):ℂ) := by
  rw [v.top 2 (by decide) (-5)]
  norm_num only [dlU2,dlM2,cvetaC2,cvvelC2]
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o0i6 := v.vanish ha hx 0 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  simp only [o0i2.1,o0i2.2.1,eqc4h0i4 ha hx v,eqc4r0i4 ha hx v,o0i6.1,o0i6.2.1,eqc4h1i3 ha hx v,eqc4r1i3 ha hx v,eqc4h1i5 ha hx v,eqc4r1i5 ha hx v,eqc4h2i4 ha hx v,c4r2i4,g2r,u2r,g4r,u4r,g6r,u6r,m2,m4,u6,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast; ring

theorem eqc4L2i4 : v.L 2 (-5) = ((c4L2i4 a):ℂ) := by
  rw [v.at_res ha 2 (by decide) (-5) (by decide),Rows.force]
  norm_num only [dlU2,dlM2,cvetaC2,cvvelC2]
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o0i6 := v.vanish ha hx 0 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  simp only [o0i2.1,o0i2.2.1,eqc4h0i4 ha hx v,eqc4r0i4 ha hx v,o0i6.1,o0i6.2.1,eqc4h1i3 ha hx v,eqc4r1i3 ha hx v,eqc4h1i5 ha hx v,eqc4r1i5 ha hx v,c4L2i4,g2r,u2r,g4r,u4r,g6r,u6r,m2,m4,u6,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast; ring

theorem eqc4h2i6 : v.h 2 (-7) = ((c4h2i6 a):ℂ) := by
  rw [v.off ha hx 2 (by decide) (-7) (by decide),Rows.force]
  norm_num only [dlU2,dlM2,cvetaC2,cvvelC2]
  have o0i6 := v.vanish ha hx 0 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  have o0i8 := v.vanish ha hx 0 (by decide) (-9) (by unfold Rows.away; decide) (by decide)
  have o1i7 := v.vanish ha hx 1 (by decide) (-8) (by unfold Rows.away; decide) (by decide)
  simp only [eqc4h0i4 ha hx v,eqc4r0i4 ha hx v,o0i6.1,o0i6.2.1,o0i8.1,o0i8.2.1,eqc4h1i5 ha hx v,eqc4r1i5 ha hx v,o1i7.1,o1i7.2.1,c4h2i6,g2r,u2r,g4r,u4r,g6r,u6r,m2,m4,u6,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast; ring

theorem eqc4r2i6 : v.r 2 (-7) = ((c4r2i6 a):ℂ) := by
  rw [v.top 2 (by decide) (-7)]
  norm_num only [dlU2,dlM2,cvetaC2,cvvelC2]
  have o0i6 := v.vanish ha hx 0 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  have o0i8 := v.vanish ha hx 0 (by decide) (-9) (by unfold Rows.away; decide) (by decide)
  have o1i7 := v.vanish ha hx 1 (by decide) (-8) (by unfold Rows.away; decide) (by decide)
  simp only [eqc4h0i4 ha hx v,eqc4r0i4 ha hx v,o0i6.1,o0i6.2.1,o0i8.1,o0i8.2.1,eqc4h1i5 ha hx v,eqc4r1i5 ha hx v,o1i7.1,o1i7.2.1,eqc4h2i6 ha hx v,c4r2i6,g2r,u2r,g4r,u4r,g6r,u6r,m2,m4,u6,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast; ring

theorem eqc4h3i1 : v.h 3 (-2) = ((c4h3i1 a):ℂ) := by
  rw [v.off ha hx 3 (by decide) (-2) (by decide),Rows.force]
  norm_num only [dlU3,dlM3,cvetaC3,cvvelC3]
  have o0im2 := v.vanish ha hx 0 (by decide) 1 (by unfold Rows.away; decide) (by decide)
  have o0i0 := v.vanish ha hx 0 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o1im1 := v.vanish ha hx 1 (by decide) 0 (by unfold Rows.away; decide) (by decide)
  have o1i1 := v.vanish ha hx 1 (by decide) (-2) (by unfold Rows.away; decide) (by decide)
  have o2i0 := v.vanish ha hx 2 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  simp only [o0im2.1,o0im2.2.1,o0i0.1,o0i0.2.1,o0i2.1,o0i2.2.1,eqc4h0i4 ha hx v,eqc4r0i4 ha hx v,o1im1.1,o1im1.2.1,o1i1.1,o1i1.2.1,eqc4h1i3 ha hx v,eqc4r1i3 ha hx v,o2i0.1,o2i0.2.1,eqc4h2i2 ha hx v,eqc4r2i2 ha hx v,c4h3i1,g2r,u2r,g4r,u4r,g6r,u6r,m2,m4,u6,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast; ring

theorem eqc4r3i1 : v.r 3 (-2) = ((c4r3i1 a):ℂ) := by
  rw [v.top 3 (by decide) (-2)]
  norm_num only [dlU3,dlM3,cvetaC3,cvvelC3]
  have o0im2 := v.vanish ha hx 0 (by decide) 1 (by unfold Rows.away; decide) (by decide)
  have o0i0 := v.vanish ha hx 0 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o1im1 := v.vanish ha hx 1 (by decide) 0 (by unfold Rows.away; decide) (by decide)
  have o1i1 := v.vanish ha hx 1 (by decide) (-2) (by unfold Rows.away; decide) (by decide)
  have o2i0 := v.vanish ha hx 2 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  simp only [o0im2.1,o0im2.2.1,o0i0.1,o0i0.2.1,o0i2.1,o0i2.2.1,eqc4h0i4 ha hx v,eqc4r0i4 ha hx v,o1im1.1,o1im1.2.1,o1i1.1,o1i1.2.1,eqc4h1i3 ha hx v,eqc4r1i3 ha hx v,o2i0.1,o2i0.2.1,eqc4h2i2 ha hx v,eqc4r2i2 ha hx v,eqc4h3i1 ha hx v,c4r3i1,g2r,u2r,g4r,u4r,g6r,u6r,m2,m4,u6,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast; ring

theorem eqc4h3i3 : v.h 3 (-4) = ((c4h3i3 a):ℂ) := by
  rw [v.off ha hx 3 (by decide) (-4) (by decide),Rows.force]
  norm_num only [dlU3,dlM3,cvetaC3,cvvelC3]
  have o0i0 := v.vanish ha hx 0 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o0i6 := v.vanish ha hx 0 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  have o1i1 := v.vanish ha hx 1 (by decide) (-2) (by unfold Rows.away; decide) (by decide)
  simp only [o0i0.1,o0i0.2.1,o0i2.1,o0i2.2.1,eqc4h0i4 ha hx v,eqc4r0i4 ha hx v,o0i6.1,o0i6.2.1,o1i1.1,o1i1.2.1,eqc4h1i3 ha hx v,eqc4r1i3 ha hx v,eqc4h1i5 ha hx v,eqc4r1i5 ha hx v,eqc4h2i2 ha hx v,eqc4r2i2 ha hx v,eqc4h2i4 ha hx v,eqc4r2i4 ha hx v,c4h3i3,g2r,u2r,g4r,u4r,g6r,u6r,m2,m4,u6,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast; ring

theorem eqc4r3i3 : v.r 3 (-4) = ((c4r3i3 a):ℂ) := by
  rw [v.top 3 (by decide) (-4)]
  norm_num only [dlU3,dlM3,cvetaC3,cvvelC3]
  have o0i0 := v.vanish ha hx 0 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o0i6 := v.vanish ha hx 0 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  have o1i1 := v.vanish ha hx 1 (by decide) (-2) (by unfold Rows.away; decide) (by decide)
  simp only [o0i0.1,o0i0.2.1,o0i2.1,o0i2.2.1,eqc4h0i4 ha hx v,eqc4r0i4 ha hx v,o0i6.1,o0i6.2.1,o1i1.1,o1i1.2.1,eqc4h1i3 ha hx v,eqc4r1i3 ha hx v,eqc4h1i5 ha hx v,eqc4r1i5 ha hx v,eqc4h2i2 ha hx v,eqc4r2i2 ha hx v,eqc4h2i4 ha hx v,eqc4r2i4 ha hx v,eqc4h3i3 ha hx v,c4r3i3,g2r,u2r,g4r,u4r,g6r,u6r,m2,m4,u6,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast; ring

theorem eqc4h3i5 : v.h 3 (-6) = ((c4h3i5 a):ℂ) := by
  rw [v.off ha hx 3 (by decide) (-6) (by decide),Rows.force]
  norm_num only [dlU3,dlM3,cvetaC3,cvvelC3]
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o0i6 := v.vanish ha hx 0 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  have o0i8 := v.vanish ha hx 0 (by decide) (-9) (by unfold Rows.away; decide) (by decide)
  have o1i7 := v.vanish ha hx 1 (by decide) (-8) (by unfold Rows.away; decide) (by decide)
  simp only [o0i2.1,o0i2.2.1,eqc4h0i4 ha hx v,eqc4r0i4 ha hx v,o0i6.1,o0i6.2.1,o0i8.1,o0i8.2.1,eqc4h1i3 ha hx v,eqc4r1i3 ha hx v,eqc4h1i5 ha hx v,eqc4r1i5 ha hx v,o1i7.1,o1i7.2.1,eqc4h2i4 ha hx v,eqc4r2i4 ha hx v,eqc4h2i6 ha hx v,eqc4r2i6 ha hx v,c4h3i5,g2r,u2r,g4r,u4r,g6r,u6r,m2,m4,u6,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast; ring

theorem eqc4r3i5 : v.r 3 (-6) = ((c4r3i5 a):ℂ) := by
  rw [v.top 3 (by decide) (-6)]
  norm_num only [dlU3,dlM3,cvetaC3,cvvelC3]
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o0i6 := v.vanish ha hx 0 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  have o0i8 := v.vanish ha hx 0 (by decide) (-9) (by unfold Rows.away; decide) (by decide)
  have o1i7 := v.vanish ha hx 1 (by decide) (-8) (by unfold Rows.away; decide) (by decide)
  simp only [o0i2.1,o0i2.2.1,eqc4h0i4 ha hx v,eqc4r0i4 ha hx v,o0i6.1,o0i6.2.1,o0i8.1,o0i8.2.1,eqc4h1i3 ha hx v,eqc4r1i3 ha hx v,eqc4h1i5 ha hx v,eqc4r1i5 ha hx v,o1i7.1,o1i7.2.1,eqc4h2i4 ha hx v,eqc4r2i4 ha hx v,eqc4h2i6 ha hx v,eqc4r2i6 ha hx v,eqc4h3i5 ha hx v,c4r3i5,g2r,u2r,g4r,u4r,g6r,u6r,m2,m4,u6,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast; ring

theorem eqc4h3i7 : v.h 3 (-8) = ((c4h3i7 a):ℂ) := by
  rw [v.off ha hx 3 (by decide) (-8) (by decide),Rows.force]
  norm_num only [dlU3,dlM3,cvetaC3,cvvelC3]
  have o0i6 := v.vanish ha hx 0 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  have o0i8 := v.vanish ha hx 0 (by decide) (-9) (by unfold Rows.away; decide) (by decide)
  have o0i10 := v.vanish ha hx 0 (by decide) (-11) (by unfold Rows.away; decide) (by decide)
  have o1i7 := v.vanish ha hx 1 (by decide) (-8) (by unfold Rows.away; decide) (by decide)
  have o1i9 := v.vanish ha hx 1 (by decide) (-10) (by unfold Rows.away; decide) (by decide)
  have o2i8 := v.vanish ha hx 2 (by decide) (-9) (by unfold Rows.away; decide) (by decide)
  simp only [eqc4h0i4 ha hx v,eqc4r0i4 ha hx v,o0i6.1,o0i6.2.1,o0i8.1,o0i8.2.1,o0i10.1,o0i10.2.1,eqc4h1i5 ha hx v,eqc4r1i5 ha hx v,o1i7.1,o1i7.2.1,o1i9.1,o1i9.2.1,eqc4h2i6 ha hx v,eqc4r2i6 ha hx v,o2i8.1,o2i8.2.1,c4h3i7,g2r,u2r,g4r,u4r,g6r,u6r,m2,m4,u6,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast; ring

theorem eqc4r3i7 : v.r 3 (-8) = ((c4r3i7 a):ℂ) := by
  rw [v.top 3 (by decide) (-8)]
  norm_num only [dlU3,dlM3,cvetaC3,cvvelC3]
  have o0i6 := v.vanish ha hx 0 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  have o0i8 := v.vanish ha hx 0 (by decide) (-9) (by unfold Rows.away; decide) (by decide)
  have o0i10 := v.vanish ha hx 0 (by decide) (-11) (by unfold Rows.away; decide) (by decide)
  have o1i7 := v.vanish ha hx 1 (by decide) (-8) (by unfold Rows.away; decide) (by decide)
  have o1i9 := v.vanish ha hx 1 (by decide) (-10) (by unfold Rows.away; decide) (by decide)
  have o2i8 := v.vanish ha hx 2 (by decide) (-9) (by unfold Rows.away; decide) (by decide)
  simp only [eqc4h0i4 ha hx v,eqc4r0i4 ha hx v,o0i6.1,o0i6.2.1,o0i8.1,o0i8.2.1,o0i10.1,o0i10.2.1,eqc4h1i5 ha hx v,eqc4r1i5 ha hx v,o1i7.1,o1i7.2.1,o1i9.1,o1i9.2.1,eqc4h2i6 ha hx v,eqc4r2i6 ha hx v,o2i8.1,o2i8.2.1,eqc4h3i7 ha hx v,c4r3i7,g2r,u2r,g4r,u4r,g6r,u6r,m2,m4,u6,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast; ring

theorem eqc4h4i2 : v.h 4 (-3) = ((c4h4i2 a D F χ):ℂ) := by
  rw [v.off ha hx 4 (by decide) (-3) (by decide),Rows.force]
  norm_num only [dlU4,dlM4,cvetaC4,cvvelC4]
  have o0im2 := v.vanish ha hx 0 (by decide) 1 (by unfold Rows.away; decide) (by decide)
  have o0i0 := v.vanish ha hx 0 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o0i6 := v.vanish ha hx 0 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  have o1im1 := v.vanish ha hx 1 (by decide) 0 (by unfold Rows.away; decide) (by decide)
  have o1i1 := v.vanish ha hx 1 (by decide) (-2) (by unfold Rows.away; decide) (by decide)
  have o2i0 := v.vanish ha hx 2 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  simp only [o0im2.1,o0im2.2.1,o0i0.1,o0i0.2.1,o0i2.1,o0i2.2.1,eqc4h0i4 ha hx v,eqc4r0i4 ha hx v,o0i6.1,o0i6.2.1,o1im1.1,o1im1.2.1,o1i1.1,o1i1.2.1,eqc4h1i3 ha hx v,eqc4r1i3 ha hx v,eqc4h1i5 ha hx v,eqc4r1i5 ha hx v,o2i0.1,o2i0.2.1,eqc4h2i2 ha hx v,eqc4r2i2 ha hx v,eqc4h2i4 ha hx v,eqc4r2i4 ha hx v,eqc4h3i1 ha hx v,eqc4r3i1 ha hx v,eqc4h3i3 ha hx v,eqc4r3i3 ha hx v,c4h4i2,g2r,u2r,g4r,u4r,g6r,u6r,m2,m4,u6,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast; ring

theorem eqc4r4i2 : v.r 4 (-3) = ((c4r4i2 a D F χ):ℂ) := by
  rw [v.top 4 (by decide) (-3)]
  norm_num only [dlU4,dlM4,cvetaC4,cvvelC4]
  have o0im2 := v.vanish ha hx 0 (by decide) 1 (by unfold Rows.away; decide) (by decide)
  have o0i0 := v.vanish ha hx 0 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o0i6 := v.vanish ha hx 0 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  have o1im1 := v.vanish ha hx 1 (by decide) 0 (by unfold Rows.away; decide) (by decide)
  have o1i1 := v.vanish ha hx 1 (by decide) (-2) (by unfold Rows.away; decide) (by decide)
  have o2i0 := v.vanish ha hx 2 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  simp only [o0im2.1,o0im2.2.1,o0i0.1,o0i0.2.1,o0i2.1,o0i2.2.1,eqc4h0i4 ha hx v,eqc4r0i4 ha hx v,o0i6.1,o0i6.2.1,o1im1.1,o1im1.2.1,o1i1.1,o1i1.2.1,eqc4h1i3 ha hx v,eqc4r1i3 ha hx v,eqc4h1i5 ha hx v,eqc4r1i5 ha hx v,o2i0.1,o2i0.2.1,eqc4h2i2 ha hx v,eqc4r2i2 ha hx v,eqc4h2i4 ha hx v,eqc4r2i4 ha hx v,eqc4h3i1 ha hx v,eqc4r3i1 ha hx v,eqc4h3i3 ha hx v,eqc4r3i3 ha hx v,eqc4h4i2 ha hx v,c4r4i2,g2r,u2r,g4r,u4r,g6r,u6r,m2,m4,u6,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast; ring

theorem eqc4h4i4 : v.h 4 (-5) = 0 := by
  have h := v.bc 4 (by decide) (-5)
  norm_num at h
  exact h

theorem eqc4r4i4 : v.r 4 (-5) = ((c4r4i4 a D F χ):ℂ) := by
  rw [v.top 4 (by decide) (-5)]
  norm_num only [dlU4,dlM4,cvetaC4,cvvelC4]
  have o0i0 := v.vanish ha hx 0 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o0i6 := v.vanish ha hx 0 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  have o0i8 := v.vanish ha hx 0 (by decide) (-9) (by unfold Rows.away; decide) (by decide)
  have o1i1 := v.vanish ha hx 1 (by decide) (-2) (by unfold Rows.away; decide) (by decide)
  have o1i7 := v.vanish ha hx 1 (by decide) (-8) (by unfold Rows.away; decide) (by decide)
  simp only [o0i0.1,o0i0.2.1,o0i2.1,o0i2.2.1,eqc4h0i4 ha hx v,eqc4r0i4 ha hx v,o0i6.1,o0i6.2.1,o0i8.1,o0i8.2.1,o1i1.1,o1i1.2.1,eqc4h1i3 ha hx v,eqc4r1i3 ha hx v,eqc4h1i5 ha hx v,eqc4r1i5 ha hx v,o1i7.1,o1i7.2.1,eqc4h2i2 ha hx v,eqc4r2i2 ha hx v,eqc4h2i4 ha hx v,eqc4r2i4 ha hx v,eqc4h2i6 ha hx v,eqc4r2i6 ha hx v,eqc4h3i3 ha hx v,eqc4r3i3 ha hx v,eqc4h3i5 ha hx v,eqc4r3i5 ha hx v,eqc4h4i4 ha hx v,c4r4i4,g2r,u2r,g4r,u4r,g6r,u6r,m2,m4,u6,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast; ring

theorem eqc4L4i4 : v.L 4 (-5) = (((c4L4i4 a D F χ) + driftA a (-5) * F + driftB a (-5) * D):ℂ) := by
  rw [v.at_res ha 4 (by decide) (-5) (by decide),Rows.force]
  norm_num only [dlU4,dlM4,cvetaC4,cvvelC4]
  have o0i0 := v.vanish ha hx 0 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o0i6 := v.vanish ha hx 0 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  have o0i8 := v.vanish ha hx 0 (by decide) (-9) (by unfold Rows.away; decide) (by decide)
  have o1i1 := v.vanish ha hx 1 (by decide) (-2) (by unfold Rows.away; decide) (by decide)
  have o1i7 := v.vanish ha hx 1 (by decide) (-8) (by unfold Rows.away; decide) (by decide)
  simp only [o0i0.1,o0i0.2.1,o0i2.1,o0i2.2.1,eqc4h0i4 ha hx v,eqc4r0i4 ha hx v,o0i6.1,o0i6.2.1,o0i8.1,o0i8.2.1,o1i1.1,o1i1.2.1,eqc4h1i3 ha hx v,eqc4r1i3 ha hx v,eqc4h1i5 ha hx v,eqc4r1i5 ha hx v,o1i7.1,o1i7.2.1,eqc4h2i2 ha hx v,eqc4r2i2 ha hx v,eqc4h2i4 ha hx v,eqc4r2i4 ha hx v,eqc4h2i6 ha hx v,eqc4r2i6 ha hx v,eqc4h3i3 ha hx v,eqc4r3i3 ha hx v,eqc4h3i5 ha hx v,eqc4r3i5 ha hx v,c4L4i4,driftB,driftA,P4.slope,c4r0i4,u0,g2r,u2r,g4r,u4r,g6r,u6r,m2,m4,u6,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast; ring

theorem eqc4h4i6 : v.h 4 (-7) = ((c4h4i6 a D F χ):ℂ) := by
  rw [v.off ha hx 4 (by decide) (-7) (by decide),Rows.force]
  norm_num only [dlU4,dlM4,cvetaC4,cvvelC4]
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o0i6 := v.vanish ha hx 0 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  have o0i8 := v.vanish ha hx 0 (by decide) (-9) (by unfold Rows.away; decide) (by decide)
  have o0i10 := v.vanish ha hx 0 (by decide) (-11) (by unfold Rows.away; decide) (by decide)
  have o1i7 := v.vanish ha hx 1 (by decide) (-8) (by unfold Rows.away; decide) (by decide)
  have o1i9 := v.vanish ha hx 1 (by decide) (-10) (by unfold Rows.away; decide) (by decide)
  have o2i8 := v.vanish ha hx 2 (by decide) (-9) (by unfold Rows.away; decide) (by decide)
  simp only [o0i2.1,o0i2.2.1,eqc4h0i4 ha hx v,eqc4r0i4 ha hx v,o0i6.1,o0i6.2.1,o0i8.1,o0i8.2.1,o0i10.1,o0i10.2.1,eqc4h1i3 ha hx v,eqc4r1i3 ha hx v,eqc4h1i5 ha hx v,eqc4r1i5 ha hx v,o1i7.1,o1i7.2.1,o1i9.1,o1i9.2.1,eqc4h2i4 ha hx v,eqc4r2i4 ha hx v,eqc4h2i6 ha hx v,eqc4r2i6 ha hx v,o2i8.1,o2i8.2.1,eqc4h3i5 ha hx v,eqc4r3i5 ha hx v,eqc4h3i7 ha hx v,eqc4r3i7 ha hx v,c4h4i6,g2r,u2r,g4r,u4r,g6r,u6r,m2,m4,u6,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast; ring

theorem eqc4r4i6 : v.r 4 (-7) = ((c4r4i6 a D F χ):ℂ) := by
  rw [v.top 4 (by decide) (-7)]
  norm_num only [dlU4,dlM4,cvetaC4,cvvelC4]
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o0i6 := v.vanish ha hx 0 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  have o0i8 := v.vanish ha hx 0 (by decide) (-9) (by unfold Rows.away; decide) (by decide)
  have o0i10 := v.vanish ha hx 0 (by decide) (-11) (by unfold Rows.away; decide) (by decide)
  have o1i7 := v.vanish ha hx 1 (by decide) (-8) (by unfold Rows.away; decide) (by decide)
  have o1i9 := v.vanish ha hx 1 (by decide) (-10) (by unfold Rows.away; decide) (by decide)
  have o2i8 := v.vanish ha hx 2 (by decide) (-9) (by unfold Rows.away; decide) (by decide)
  simp only [o0i2.1,o0i2.2.1,eqc4h0i4 ha hx v,eqc4r0i4 ha hx v,o0i6.1,o0i6.2.1,o0i8.1,o0i8.2.1,o0i10.1,o0i10.2.1,eqc4h1i3 ha hx v,eqc4r1i3 ha hx v,eqc4h1i5 ha hx v,eqc4r1i5 ha hx v,o1i7.1,o1i7.2.1,o1i9.1,o1i9.2.1,eqc4h2i4 ha hx v,eqc4r2i4 ha hx v,eqc4h2i6 ha hx v,eqc4r2i6 ha hx v,o2i8.1,o2i8.2.1,eqc4h3i5 ha hx v,eqc4r3i5 ha hx v,eqc4h3i7 ha hx v,eqc4r3i7 ha hx v,eqc4h4i6 ha hx v,c4r4i6,g2r,u2r,g4r,u4r,g6r,u6r,m2,m4,u6,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast; ring

theorem eqc4h5i3 : v.h 5 (-4) = ((c4h5i3 a D F χ):ℂ) := by
  rw [v.off ha hx 5 (by decide) (-4) (by decide),Rows.force]
  norm_num only [dlU5,dlM5,cvetaC5,cvvelC5]
  have o0im2 := v.vanish ha hx 0 (by decide) 1 (by unfold Rows.away; decide) (by decide)
  have o0i0 := v.vanish ha hx 0 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o0i6 := v.vanish ha hx 0 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  have o0i8 := v.vanish ha hx 0 (by decide) (-9) (by unfold Rows.away; decide) (by decide)
  have o1im1 := v.vanish ha hx 1 (by decide) 0 (by unfold Rows.away; decide) (by decide)
  have o1i1 := v.vanish ha hx 1 (by decide) (-2) (by unfold Rows.away; decide) (by decide)
  have o1i7 := v.vanish ha hx 1 (by decide) (-8) (by unfold Rows.away; decide) (by decide)
  have o2i0 := v.vanish ha hx 2 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  simp only [o0im2.1,o0im2.2.1,o0i0.1,o0i0.2.1,o0i2.1,o0i2.2.1,eqc4h0i4 ha hx v,eqc4r0i4 ha hx v,o0i6.1,o0i6.2.1,o0i8.1,o0i8.2.1,o1im1.1,o1im1.2.1,o1i1.1,o1i1.2.1,eqc4h1i3 ha hx v,eqc4r1i3 ha hx v,eqc4h1i5 ha hx v,eqc4r1i5 ha hx v,o1i7.1,o1i7.2.1,o2i0.1,o2i0.2.1,eqc4h2i2 ha hx v,eqc4r2i2 ha hx v,eqc4h2i4 ha hx v,eqc4r2i4 ha hx v,eqc4h2i6 ha hx v,eqc4r2i6 ha hx v,eqc4h3i1 ha hx v,eqc4r3i1 ha hx v,eqc4h3i3 ha hx v,eqc4r3i3 ha hx v,eqc4h3i5 ha hx v,eqc4r3i5 ha hx v,eqc4h4i2 ha hx v,eqc4r4i2 ha hx v,eqc4h4i4 ha hx v,eqc4r4i4 ha hx v,c4h5i3,g2r,u2r,g4r,u4r,g6r,u6r,m2,m4,u6,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast; ring

theorem eqc4r5i3 : v.r 5 (-4) = ((c4r5i3 a D F χ):ℂ) := by
  rw [v.top 5 (by decide) (-4)]
  norm_num only [dlU5,dlM5,cvetaC5,cvvelC5]
  have o0im2 := v.vanish ha hx 0 (by decide) 1 (by unfold Rows.away; decide) (by decide)
  have o0i0 := v.vanish ha hx 0 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o0i6 := v.vanish ha hx 0 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  have o0i8 := v.vanish ha hx 0 (by decide) (-9) (by unfold Rows.away; decide) (by decide)
  have o1im1 := v.vanish ha hx 1 (by decide) 0 (by unfold Rows.away; decide) (by decide)
  have o1i1 := v.vanish ha hx 1 (by decide) (-2) (by unfold Rows.away; decide) (by decide)
  have o1i7 := v.vanish ha hx 1 (by decide) (-8) (by unfold Rows.away; decide) (by decide)
  have o2i0 := v.vanish ha hx 2 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  simp only [o0im2.1,o0im2.2.1,o0i0.1,o0i0.2.1,o0i2.1,o0i2.2.1,eqc4h0i4 ha hx v,eqc4r0i4 ha hx v,o0i6.1,o0i6.2.1,o0i8.1,o0i8.2.1,o1im1.1,o1im1.2.1,o1i1.1,o1i1.2.1,eqc4h1i3 ha hx v,eqc4r1i3 ha hx v,eqc4h1i5 ha hx v,eqc4r1i5 ha hx v,o1i7.1,o1i7.2.1,o2i0.1,o2i0.2.1,eqc4h2i2 ha hx v,eqc4r2i2 ha hx v,eqc4h2i4 ha hx v,eqc4r2i4 ha hx v,eqc4h2i6 ha hx v,eqc4r2i6 ha hx v,eqc4h3i1 ha hx v,eqc4r3i1 ha hx v,eqc4h3i3 ha hx v,eqc4r3i3 ha hx v,eqc4h3i5 ha hx v,eqc4r3i5 ha hx v,eqc4h4i2 ha hx v,eqc4r4i2 ha hx v,eqc4h4i4 ha hx v,eqc4r4i4 ha hx v,eqc4h5i3 ha hx v,c4r5i3,g2r,u2r,g4r,u4r,g6r,u6r,m2,m4,u6,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast; ring

theorem eqc4h5i5 : v.h 5 (-6) = ((c4h5i5 a D F χ):ℂ) := by
  rw [v.off ha hx 5 (by decide) (-6) (by decide),Rows.force]
  norm_num only [dlU5,dlM5,cvetaC5,cvvelC5]
  have o0i0 := v.vanish ha hx 0 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o0i6 := v.vanish ha hx 0 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  have o0i8 := v.vanish ha hx 0 (by decide) (-9) (by unfold Rows.away; decide) (by decide)
  have o0i10 := v.vanish ha hx 0 (by decide) (-11) (by unfold Rows.away; decide) (by decide)
  have o1i1 := v.vanish ha hx 1 (by decide) (-2) (by unfold Rows.away; decide) (by decide)
  have o1i7 := v.vanish ha hx 1 (by decide) (-8) (by unfold Rows.away; decide) (by decide)
  have o1i9 := v.vanish ha hx 1 (by decide) (-10) (by unfold Rows.away; decide) (by decide)
  have o2i8 := v.vanish ha hx 2 (by decide) (-9) (by unfold Rows.away; decide) (by decide)
  simp only [o0i0.1,o0i0.2.1,o0i2.1,o0i2.2.1,eqc4h0i4 ha hx v,eqc4r0i4 ha hx v,o0i6.1,o0i6.2.1,o0i8.1,o0i8.2.1,o0i10.1,o0i10.2.1,o1i1.1,o1i1.2.1,eqc4h1i3 ha hx v,eqc4r1i3 ha hx v,eqc4h1i5 ha hx v,eqc4r1i5 ha hx v,o1i7.1,o1i7.2.1,o1i9.1,o1i9.2.1,eqc4h2i2 ha hx v,eqc4r2i2 ha hx v,eqc4h2i4 ha hx v,eqc4r2i4 ha hx v,eqc4h2i6 ha hx v,eqc4r2i6 ha hx v,o2i8.1,o2i8.2.1,eqc4h3i3 ha hx v,eqc4r3i3 ha hx v,eqc4h3i5 ha hx v,eqc4r3i5 ha hx v,eqc4h3i7 ha hx v,eqc4r3i7 ha hx v,eqc4h4i4 ha hx v,eqc4r4i4 ha hx v,eqc4h4i6 ha hx v,eqc4r4i6 ha hx v,c4h5i5,g2r,u2r,g4r,u4r,g6r,u6r,m2,m4,u6,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast; ring

theorem eqc4r5i5 : v.r 5 (-6) = ((c4r5i5 a D F χ):ℂ) := by
  rw [v.top 5 (by decide) (-6)]
  norm_num only [dlU5,dlM5,cvetaC5,cvvelC5]
  have o0i0 := v.vanish ha hx 0 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o0i6 := v.vanish ha hx 0 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  have o0i8 := v.vanish ha hx 0 (by decide) (-9) (by unfold Rows.away; decide) (by decide)
  have o0i10 := v.vanish ha hx 0 (by decide) (-11) (by unfold Rows.away; decide) (by decide)
  have o1i1 := v.vanish ha hx 1 (by decide) (-2) (by unfold Rows.away; decide) (by decide)
  have o1i7 := v.vanish ha hx 1 (by decide) (-8) (by unfold Rows.away; decide) (by decide)
  have o1i9 := v.vanish ha hx 1 (by decide) (-10) (by unfold Rows.away; decide) (by decide)
  have o2i8 := v.vanish ha hx 2 (by decide) (-9) (by unfold Rows.away; decide) (by decide)
  simp only [o0i0.1,o0i0.2.1,o0i2.1,o0i2.2.1,eqc4h0i4 ha hx v,eqc4r0i4 ha hx v,o0i6.1,o0i6.2.1,o0i8.1,o0i8.2.1,o0i10.1,o0i10.2.1,o1i1.1,o1i1.2.1,eqc4h1i3 ha hx v,eqc4r1i3 ha hx v,eqc4h1i5 ha hx v,eqc4r1i5 ha hx v,o1i7.1,o1i7.2.1,o1i9.1,o1i9.2.1,eqc4h2i2 ha hx v,eqc4r2i2 ha hx v,eqc4h2i4 ha hx v,eqc4r2i4 ha hx v,eqc4h2i6 ha hx v,eqc4r2i6 ha hx v,o2i8.1,o2i8.2.1,eqc4h3i3 ha hx v,eqc4r3i3 ha hx v,eqc4h3i5 ha hx v,eqc4r3i5 ha hx v,eqc4h3i7 ha hx v,eqc4r3i7 ha hx v,eqc4h4i4 ha hx v,eqc4r4i4 ha hx v,eqc4h4i6 ha hx v,eqc4r4i6 ha hx v,eqc4h5i5 ha hx v,c4r5i5,g2r,u2r,g4r,u4r,g6r,u6r,m2,m4,u6,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  push_cast; ring

theorem eqc4L6i4 : v.L 6 (-5) = (((c4L6i4 a D F χ) + driftA a (-5) * W + driftB a (-5) * X):ℂ) + (driftA a (-5):ℂ)*z := by
  rw [v.at_res ha 6 (by decide) (-5) (by decide),Rows.force]
  norm_num only [dlU6,dlM6,cvetaC6,cvvelC6]
  have o0im2 := v.vanish ha hx 0 (by decide) 1 (by unfold Rows.away; decide) (by decide)
  have o0i0 := v.vanish ha hx 0 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  have o0i2 := v.vanish ha hx 0 (by decide) (-3) (by unfold Rows.away; decide) (by decide)
  have o0i6 := v.vanish ha hx 0 (by decide) (-7) (by unfold Rows.away; decide) (by decide)
  have o0i8 := v.vanish ha hx 0 (by decide) (-9) (by unfold Rows.away; decide) (by decide)
  have o0i10 := v.vanish ha hx 0 (by decide) (-11) (by unfold Rows.away; decide) (by decide)
  have o1im1 := v.vanish ha hx 1 (by decide) 0 (by unfold Rows.away; decide) (by decide)
  have o1i1 := v.vanish ha hx 1 (by decide) (-2) (by unfold Rows.away; decide) (by decide)
  have o1i7 := v.vanish ha hx 1 (by decide) (-8) (by unfold Rows.away; decide) (by decide)
  have o1i9 := v.vanish ha hx 1 (by decide) (-10) (by unfold Rows.away; decide) (by decide)
  have o2i0 := v.vanish ha hx 2 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  have o2i8 := v.vanish ha hx 2 (by decide) (-9) (by unfold Rows.away; decide) (by decide)
  simp only [o0im2.1,o0im2.2.1,o0i0.1,o0i0.2.1,o0i2.1,o0i2.2.1,eqc4h0i4 ha hx v,eqc4r0i4 ha hx v,o0i6.1,o0i6.2.1,o0i8.1,o0i8.2.1,o0i10.1,o0i10.2.1,o1im1.1,o1im1.2.1,o1i1.1,o1i1.2.1,eqc4h1i3 ha hx v,eqc4r1i3 ha hx v,eqc4h1i5 ha hx v,eqc4r1i5 ha hx v,o1i7.1,o1i7.2.1,o1i9.1,o1i9.2.1,o2i0.1,o2i0.2.1,eqc4h2i2 ha hx v,eqc4r2i2 ha hx v,eqc4h2i4 ha hx v,eqc4r2i4 ha hx v,eqc4h2i6 ha hx v,eqc4r2i6 ha hx v,o2i8.1,o2i8.2.1,eqc4h3i1 ha hx v,eqc4r3i1 ha hx v,eqc4h3i3 ha hx v,eqc4r3i3 ha hx v,eqc4h3i5 ha hx v,eqc4r3i5 ha hx v,eqc4h3i7 ha hx v,eqc4r3i7 ha hx v,eqc4h4i2 ha hx v,eqc4r4i2 ha hx v,eqc4h4i4 ha hx v,eqc4r4i4 ha hx v,eqc4h4i6 ha hx v,eqc4r4i6 ha hx v,eqc4h5i3 ha hx v,eqc4r5i3 ha hx v,eqc4h5i5 ha hx v,eqc4r5i5 ha hx v,c4L6i4,driftB,driftA,P4.slope,c4r0i4,u0,g2r,u2r,g4r,u4r,g6r,u6r,m2,m4,u6,u4,u2,center,mul_zero,zero_mul,zero_add,add_zero]
  norm_num [mass,sum_range_succ,kj]
  push_cast; ring

end HPTBW.Six
