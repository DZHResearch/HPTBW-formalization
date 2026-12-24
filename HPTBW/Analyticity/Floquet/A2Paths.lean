import HPTBW.Analyticity.Floquet.A2Statement

/-!
# Interpolating Floquet paths across the local unstable interval

See `blend_bij` and `local_growth`.
-/
noncomputable section
open Filter Topology Set
namespace HPTBW.Physical
open Island

theorem floquet_jet {t : ℝ → ℝ} {c : ℝ} (x : ℝ) (ha : AnalyticAt ℝ t 0) (ht : t 0 = c) :
    FloquetJet x c (fun e => -x + t e * e^2) := by
  refine ⟨analyticAt_const.add (ha.mul (analyticAt_id.pow 2)),by simp,?_,
    dslope t 0,ha.dslope 0,?_⟩
  · simpa using ((ha.differentiableAt.hasDerivAt.mul
      ((hasDerivAt_id' (0:ℝ)).pow 2)).const_add (-x)).deriv
  intro e
  have hs := sub_smul_dslope t 0 e
  rw [sub_zero,smul_eq_mul,ht] at hs
  linear_combination -e^2 * hs

theorem floquet_family {a b : ℝ → ℝ} {ν L : ℝ} (x : ℝ)
    (ha : AnalyticAt ℝ a 0) (hb : AnalyticAt ℝ b 0) (ha0 : a 0 = ν-L) (hb0 : b 0 = ν+L)
    (s : ℝ) : FloquetJet x (ν+L*s) (floquet x a b s) := by
  apply floquet_jet (t := fun e => blend a b e s)
  · exact ((ha.add hb).div analyticAt_const (by norm_num : (2:ℝ) ≠ 0)).add
      (((hb.sub ha).div analyticAt_const (by norm_num : (2:ℝ) ≠ 0)).mul analyticAt_const)
  · unfold blend
    rw [ha0,hb0]
    ring

theorem blend_bij {a b : ℝ → ℝ} {e : ℝ} (hab : a e < b e) :
    BijOn (blend a b e) (Icc (-1:ℝ) 1) (Icc (a e) (b e)) := by
  have hm : StrictMono (blend a b e) := fun _ _ lt =>
    add_lt_add_right (mul_lt_mul_of_pos_left lt (half_pos (sub_pos.mpr hab))) _
  have hc : Continuous (blend a b e) := by unfold blend; fun_prop
  have im : blend a b e '' Icc (-1:ℝ) 1 = Icc (a e) (b e) := by
    rw [hc.image_Icc_of_strictMono hm]
    congr 1 <;> unfold blend <;> ring
  exact ⟨mapsTo_iff_image_subset.mpr im.subset,hm.injective.injOn,im.symm.subset⟩

private theorem growth_test {α x e u v : ℝ} (hg : 0 < e^2 * Paper.scale α)
    (P : ℂ → Prop) (hp : ∀ z, P z ↔ (z-(u:ℂ))^2 = -(v:ℂ)) :
    (∃ z, P z ∧ 0 < (localPoint α x e z).re) ↔ 0 < v := by
  have re (z : ℂ) : (localPoint α x e z).re = (e^2 * Paper.scale α) * z.im := by
    unfold localPoint
    simp only [← Complex.ofReal_pow]
    simp [Paper.freq,Paper.shift,-Complex.ofReal_pow]
    ring
  constructor
  · rintro ⟨z,hz,hg'⟩
    rw [re,mul_pos_iff_of_pos_left hg] at hg'
    have hc := (hp z).mp hz
    have hi := congrArg Complex.im hc
    have hr := congrArg Complex.re hc
    simp [pow_two] at hi hr
    have hu : z.re - u = 0 := by
      apply mul_right_cancel₀ hg'.ne'
      linarith
    rw [hu] at hr
    nlinarith [sq_pos_of_pos hg']
  intro hv
  refine ⟨(u:ℂ) + Complex.I * Real.sqrt v,(hp _).mpr ?_,?_⟩
  · rw [add_sub_cancel_left,mul_pow,Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt hv.le]
    simp
  rw [re,mul_pos_iff_of_pos_left hg]
  simpa using Real.sqrt_pos.mpr hv

theorem local_growth {α x e r t u v : ℝ} {S : Family} (hg : 0 < e^2 * Paper.scale α)
    (hp : ∀ z : ℂ, (Eigen α (S.c e) (S.η e) (S.u e) (-x+t*e^2) (localPoint α x e z) ∧
      ‖(e:ℂ)^2*z‖ < r) ↔ (z-(u:ℂ))^2 = -(v:ℂ)) :
    (∃ z : ℂ, Eigen α (S.c e) (S.η e) (S.u e) (-x+t*e^2) (localPoint α x e z) ∧
      ‖(e:ℂ)^2*z‖ < r ∧ 0 < (localPoint α x e z).re) ↔ 0 < v := by
  simp only [← and_assoc]
  exact growth_test hg _ hp

end HPTBW.Physical
