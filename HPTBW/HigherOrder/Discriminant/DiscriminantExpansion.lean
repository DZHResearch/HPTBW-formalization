import HPTBW.HigherOrder.Discriminant.DiscriminantData

/-!
# Expansion at the critical splitting

See `critical_split` and `expansion`.
-/

noncomputable section
namespace HPTBW.Discriminant
open Island Filter Topology Set

private theorem expand (c y p r t k f g : ℝ) :
    (c+y*t)^2 - (y*p)*(y*r) - k*(c*f + y*g)^2 =
    c^2*(1-k*f^2) + c*y*(2*t-2*k*f*g) - y^2*(p*r+k*g^2-t^2) := by ring

namespace Reduction
variable {P R B K : Scalar} {m M : Field2} {b : ℝ → ℝ} {v w : ℝ}
  (s : Reduction P R B K m M b v w)
include s

theorem critical_split {P₁ R₁ B₁ : Field2}
    (aP : AnalyticAt ℝ P₁ O) (aR : AnalyticAt ℝ R₁ O) (aB : AnalyticAt ℝ B₁ O)
    (p0 : P₁ O = -dz P O*v) (r0 : R₁ O = -dz R O*w)
    (h : ∀ᶠ x in 𝓝 O, atZero P x = x.2*P₁ x ∧ atZero R x = x.2*R₁ x ∧
      atZero B x = b x.1 + x.2*B₁ x) :
    ∃ f g : Field2, AnalyticAt ℝ f O ∧ AnalyticAt ℝ g O ∧ f O = 0 ∧
      g O = (v+w)/2 ∧ ∀ᶠ x in 𝓝 O, m x = b x.1*f x + x.2*g x := by
  let D := fun x => 2 * atZero K x - dz K x*m x
  have hD : AnalyticAt ℝ D O :=
    (analyticAt_const.mul (analytic_zero s.aK)).sub ((analytic_dz s.aK).mul s.am)
  have hD0 : D O = -2 * (dz P O*dz R O) := by
    simp only [D,s.m0,s.curvature]; ring
  have hne : D O ≠ 0 := by rw [hD0]; exact mul_ne_zero (by norm_num) s.sign.ne
  let f := fun x => -2 * dz B x / D x
  let g := fun x => (dz P x * R₁ x + P₁ x * dz R x - 2*B₁ x*dz B x) / D x
  refine ⟨f,g,(analyticAt_const.mul (analytic_dz s.aB)).div hD hne,
    ((((analytic_dz s.aP).mul aR).add (aP.mul (analytic_dz s.aR))).sub
      ((analyticAt_const.mul aB).mul (analytic_dz s.aB))).div hD hne,?_,?_,?_⟩
  · simp [f,s.bz]
  · apply (div_eq_iff hne).mpr
    rw [hD0,p0,r0,s.bz]
    ring
  · filter_upwards [hD.continuousAt.eventually_ne hne,s.station,h] with x hn hs hx
    change _ = m x * D x at hs
    rw [hx.1,hx.2.1,hx.2.2] at hs
    unfold f g
    field_simp
    linarith only [hs]

/-- The exact three coefficients retain the scale b even at a zero of b.
No division by b, y, or the amplitude occurs. -/
theorem expansion :
    ∃ U V H : Field2, AnalyticAt ℝ U O ∧ AnalyticAt ℝ V O ∧ AnalyticAt ℝ H O ∧
      U O = 1 ∧ V O = 0 ∧ H O = -(dz P O * dz R O) * (v-w)^2 / 4 ∧
      ∀ᶠ x in 𝓝 O, -M x = Peak.disc b U V H x := by
  obtain ⟨P₁,aP,p0,hp⟩ := slice_divide (analytic_zero s.aP)
  obtain ⟨R₁,aR,r0,hr⟩ := slice_divide (analytic_zero s.aR)
  obtain ⟨B₁,aB,b0,hb⟩ := slice_divide (analytic_zero s.aB)
  rw [s.py] at p0
  rw [s.ry] at r0
  rw [s.by0] at b0
  have ht : Tendsto Prod.fst (𝓝 O) (𝓝 (0:ℝ)) := continuousAt_fst
  have h : ∀ᶠ x in 𝓝 O, atZero P x = x.2*P₁ x ∧ atZero R x = x.2*R₁ x ∧
      atZero B x = b x.1+x.2*B₁ x := by
    filter_upwards [hp,hr,hb,ht.eventually s.centered] with x ep er eb hc
    exact ⟨by rw [ep,hc.1,zero_add],by rw [er,hc.2.1,zero_add],by rw [eb,hc.2.2]⟩
  obtain ⟨f,g,af,ag,f0,g0,hfg⟩ := s.critical_split aP aR aB p0 r0 h
  let U := fun x => 1 - atZero K x * f x ^ 2
  let V := fun x => 2 * B₁ x - 2 * atZero K x * f x * g x
  let H := fun x => P₁ x*R₁ x + atZero K x*g x^2 - B₁ x^2
  have ak := analytic_zero s.aK
  refine ⟨U,V,H,analyticAt_const.sub (ak.mul (af.pow 2)),
    (analyticAt_const.mul aB).sub (((analyticAt_const.mul ak).mul af).mul ag),
    ((aP.mul aR).add (ak.mul (ag.pow 2))).sub (aB.pow 2),?_,?_,?_,?_⟩
  · simp [U,f0]
  · simp [V,f0,b0]
  · unfold H
    rw [p0,r0,s.curvature,g0,b0]
    ring
  · filter_upwards [h,hfg,s.morse] with x hx he hm
    have h₁ := hm.self_of_nhds
    change atZero P x * atZero R x - atZero B x^2 = M x - atZero K x * (0-m x)^2 at h₁
    rw [hx.1,hx.2.1,hx.2.2,he,zero_sub,neg_sq] at h₁
    exact Eq.trans (by linarith only [h₁])
      (expand (b x.1) x.2 (P₁ x) (R₁ x) (B₁ x) (atZero K x) (f x) (g x))

end Reduction
end HPTBW.Discriminant
