import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Bounds for sequence multipliers and their parameter families

See `tanh_family` and `multiplier_norm_le`.
-/

noncomputable section
open Filter Topology
namespace HPTBW
abbrev WSeq := lp (fun _ : ℤ => ℂ) 1
abbrev WOp := WSeq →L[ℂ] WSeq

theorem wseq_hasSum (u : WSeq) : HasSum (fun j => ‖u j‖) ‖u‖ := by
  simpa using lp.hasSum_norm (by simp : 0 < (1 : ENNReal).toReal) u

/-- A uniformly bounded complex coefficient acts diagonally on ℓ¹. -/
def multiplier (a : ℤ → ℂ) {C : ℝ} (ha : ∀ j, ‖a j‖ ≤ C) : WOp := by
  let T : WSeq →ₗ[ℂ] WSeq := {
    toFun := fun u => ⟨fun j => a j * u j, by
      apply ((lp.memℓp u).const_mul (C : ℂ)).mono'
      intro j
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((ha j).trans (le_abs_self C)) (norm_nonneg _)⟩
    map_add' := by
      intro u v
      apply lp.ext
      funext j
      exact mul_add (a j) (u j) (v j)
    map_smul' := by
      intro c u
      apply lp.ext
      funext j
      change a j * (c * u j) = c * (a j * u j)
      ring }
  apply T.mkContinuous C
  intro u
  refine hasSum_le ?_ (wseq_hasSum (T u)) ((wseq_hasSum u).mul_left C)
  intro j
  change ‖a j * u j‖ ≤ C * ‖u j‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (ha j) (norm_nonneg _)

@[simp] theorem multiplier_apply (a : ℤ → ℂ) {C : ℝ} (ha : ∀ j, ‖a j‖ ≤ C)
    (u : WSeq) (j : ℤ) : multiplier a ha u j = a j * u j := rfl

/-- Inverting a diagonal operator near the identity gives simultaneous
coordinate formulas on a single complex neighborhood. -/
private theorem quotient_family {z : ℂ} {D N : ℂ → WOp} {d n : ℂ → ℤ → ℂ}
    (hD : AnalyticAt ℂ D z) (hN : AnalyticAt ℂ N z) (h0 : D z = 1)
    (hd : ∀ μ u j, D μ u j = d μ j * u j) (hn : ∀ μ u j, N μ u j = n μ j * u j) :
    ∃ F : ℂ → WOp, AnalyticAt ℂ F z ∧
      ∀ᶠ μ in 𝓝 z, ∀ u : WSeq, ∀ j : ℤ, F μ u j = n μ j / d μ j * u j := by
  have hi : AnalyticAt ℂ Ring.inverse (D z) := by
    rw [h0]
    exact analyticAt_inverse (1 : WOpˣ)
  refine ⟨fun μ => Ring.inverse (D μ) * N μ, (hi.comp hD).mul hN, ?_⟩
  have hu : ∀ᶠ μ in 𝓝 z, IsUnit (D μ) :=
    hD.continuousAt.eventually (Units.isOpen.eventually_mem (by
      change IsUnit (D z)
      simp [h0]))
  filter_upwards [hu] with μ hμ
  intro u j
  have eq (v : WSeq) : d μ j * (Ring.inverse (D μ) v) j = v j := by
    rw [← hd]
    change ((D μ * Ring.inverse (D μ)) v) j = v j
    rw [Ring.mul_inverse_cancel _ hμ]
    rfl
  have hne : d μ j ≠ 0 := by
    intro he
    have he' := eq (lp.single 1 j (1 : ℂ))
    rw [he, zero_mul, lp.single_apply_self] at he'
    exact zero_ne_one he'
  rw [mul_apply_eq_comp, div_mul_eq_mul_div, eq_div_iff hne, mul_comm, eq, hn]

theorem shift_bound {x : ℝ} (_hx : 0 < x) (hx' : x < 1/2) (j : ℤ) :
    x ≤ ‖(j : ℂ) - x‖ := by
  rw [show (j : ℂ) - x = ((j - x : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
    Real.norm_eq_abs]
  rcases le_or_gt j 0 with h | h
  · have hj : (j : ℝ) ≤ 0 := by exact_mod_cast h
    linarith [neg_le_abs ((j : ℝ) - x)]
  · have hj : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    linarith [le_abs_self ((j : ℝ) - x)]

theorem reciprocal_family {x : ℝ} (hx : 0 < x) (hx' : x < 1/2) :
    ∃ F : ℂ → WOp, AnalyticAt ℂ F (-(x : ℂ)) ∧
      ∀ᶠ μ in 𝓝 (-(x : ℂ)), ∀ u : WSeq, ∀ j : ℤ, F μ u j = 1 / ((j : ℂ) + μ) * u j := by
  let a := fun j : ℤ => 1 / ((j : ℂ) - x)
  have ha (j) : ‖a j‖ ≤ 1 / x := by
    rw [show a j = _ from rfl, norm_div, norm_one]
    exact one_div_le_one_div_of_le hx (shift_bound hx hx' j)
  let A := multiplier a ha
  let D : ℂ → WOp := fun μ => 1 + (μ + x) • A
  have hd (μ : ℂ) (u : WSeq) (j : ℤ) :
      D μ u j = (1 + (μ + x) * a j) * u j := by
    change u j + (μ + x) * (a j * u j) = _
    ring
  have hD : AnalyticAt ℂ D (-(x : ℂ)) :=
    analyticAt_const.add ((analyticAt_id.add analyticAt_const).smul analyticAt_const)
  obtain ⟨F, hF, hf⟩ := quotient_family (N := fun _ => A) (n := fun _ => a)
    (d := fun μ j => 1 + (μ + x) * a j) hD analyticAt_const (by
      apply ContinuousLinearMap.ext
      intro u
      apply lp.ext
      funext j
      rw [hd]
      simp) hd (fun _ _ _ => rfl)
  refine ⟨F, hF, ?_⟩
  filter_upwards [hf] with μ hμ
  intro u j
  have hne : (j : ℂ) - x ≠ 0 := norm_pos_iff.mp (hx.trans_le (shift_bound hx hx' j))
  rw [hμ]
  have hq : 1 + (μ + x) * a j = ((j : ℂ) + μ) / ((j : ℂ) - x) := by
    unfold a
    field_simp
    ring
  rw [hq, show a j = 1 / ((j : ℂ) - x) from rfl, div_div_div_cancel_right₀ hne]

private theorem shifted_tanh (r : ℝ) (z : ℂ) :
    (Complex.sinh z + Complex.cosh z * (Real.tanh r : ℂ)) /
      (Complex.cosh z + Complex.sinh z * (Real.tanh r : ℂ)) = Complex.tanh (r + z) := by
  have hn : Complex.cosh (r : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cosh]
    exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos r).ne'
  rw [Complex.ofReal_tanh, Complex.tanh_eq_sinh_div_cosh, Complex.tanh_eq_sinh_div_cosh,
    Complex.sinh_add, Complex.cosh_add]
  have hn' : Complex.sinh z + Complex.cosh z * (Complex.sinh r / Complex.cosh r) =
      (Complex.sinh r * Complex.cosh z + Complex.cosh r * Complex.sinh z) / Complex.cosh r := by
    field_simp
    ring
  have hd' : Complex.cosh z + Complex.sinh z * (Complex.sinh r / Complex.cosh r) =
      (Complex.cosh r * Complex.cosh z + Complex.sinh r * Complex.sinh z) / Complex.cosh r := by
    field_simp
  rw [hn', hd', div_div_div_cancel_right₀ hn]

/-- Addition of the scalar shift to a real argument leaves only bounded
real coefficients and two scalar entire functions. -/
theorem tanh_family (α x : ℝ) :
    ∃ F : ℂ → WOp, AnalyticAt ℂ F (-(x : ℂ)) ∧
      ∀ᶠ μ in 𝓝 (-(x : ℂ)), ∀ u : WSeq, ∀ j : ℤ,
        F μ u j = Complex.tanh (α * ((j : ℂ) + μ)) * u j := by
  let r (j : ℤ) := α * ((j : ℝ) - x)
  let a (j : ℤ) := (Real.tanh (r j) : ℂ)
  have ha (j) : ‖a j‖ ≤ 1 := by
    rw [show a j = _ from rfl, Complex.norm_real, Real.norm_eq_abs]
    exact (Real.abs_tanh_lt_one _).le
  let A := multiplier a ha
  let δ (μ : ℂ) := (α : ℂ) * (μ + x)
  let c (μ : ℂ) := Complex.cosh (δ μ)
  let s (μ : ℂ) := Complex.sinh (δ μ)
  let D : ℂ → WOp := fun μ => c μ • (1 : WOp) + s μ • A
  let N : ℂ → WOp := fun μ => s μ • (1 : WOp) + c μ • A
  have hδ : AnalyticAt ℂ δ (-(x : ℂ)) :=
    analyticAt_const.mul (analyticAt_id.add analyticAt_const)
  have hc : AnalyticAt ℂ c (-(x : ℂ)) :=
    (hδ.cexp.add hδ.neg.cexp).div analyticAt_const (by norm_num)
  have hs : AnalyticAt ℂ s (-(x : ℂ)) :=
    (hδ.cexp.sub hδ.neg.cexp).div analyticAt_const (by norm_num)
  have hD : AnalyticAt ℂ D (-(x : ℂ)) :=
    (hc.smul analyticAt_const).add (hs.smul analyticAt_const)
  have hN : AnalyticAt ℂ N (-(x : ℂ)) :=
    (hs.smul analyticAt_const).add (hc.smul analyticAt_const)
  have hd (μ : ℂ) (u : WSeq) (j : ℤ) :
      D μ u j = (c μ + s μ * a j) * u j := by
    change c μ * u j + s μ * (a j * u j) = _
    ring
  have hn (μ : ℂ) (u : WSeq) (j : ℤ) :
      N μ u j = (s μ + c μ * a j) * u j := by
    change s μ * u j + c μ * (a j * u j) = _
    ring
  have h0 : D (-(x : ℂ)) = 1 := by
    apply ContinuousLinearMap.ext
    intro u
    apply lp.ext
    funext j
    rw [hd]
    simp [c, s, δ]
  obtain ⟨F, hF, hf⟩ := quotient_family (d := fun μ j => c μ + s μ * a j)
    (n := fun μ j => s μ + c μ * a j) hD hN h0 hd hn
  refine ⟨F, hF, ?_⟩
  filter_upwards [hf] with μ hμ
  intro u j
  have he : (r j : ℂ) + δ μ = (α : ℂ) * ((j : ℂ) + μ) := by
    unfold r δ
    push_cast
    ring
  rw [hμ, ← he, ← shifted_tanh]

theorem multiplier_norm_le (a : ℤ → ℂ) {C : ℝ} (ha : ∀ j, ‖a j‖ ≤ C) :
    ‖multiplier a ha‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (ha 0))
  intro u
  refine hasSum_le ?_ (wseq_hasSum (multiplier a ha u)) ((wseq_hasSum u).mul_left C)
  intro j
  rw [multiplier_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (ha j) (norm_nonneg _)

#check multiplier_apply
#check reciprocal_family
#check tanh_family
#print axioms multiplier_apply
#print axioms reciprocal_family
#print axioms tanh_family
end HPTBW
