import HPTBW.Fourier.Multipliers
import HPTBW.Stokes.Harmonic

/-!
# Symbols of the operator columns (p = 3)

See `symbols`.
-/
noncomputable section
open Filter Topology
namespace HPTBW.Five

private theorem bound3 {x : ℝ} (hx : 1/2 < x) (hx' : x < 1) (j : ℤ) :
    1-x ≤ ‖(j:ℂ) - ((x-1:ℝ):ℂ)‖ := by
  have h := shift_bound (show 0 < 1-x by linarith) (by linarith) (-j)
  rw [show ((-j:ℤ):ℂ) - ((1-x:ℝ):ℂ) = -((j:ℂ)- ((x-1:ℝ):ℂ)) by push_cast; ring,
    norm_neg] at h
  exact h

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

private theorem reciprocal3 {x : ℝ} (hx : 1/2 < x) (hx' : x < 1) :
    ∃ F : ℂ → WOp, AnalyticAt ℂ F (-((x-1:ℝ) : ℂ)) ∧
      ∀ᶠ μ in 𝓝 (-((x-1:ℝ) : ℂ)), ∀ u : WSeq, ∀ j : ℤ, F μ u j = 1 / ((j : ℂ) + μ) * u j := by
  let a := fun j : ℤ => 1 / ((j : ℂ) - ((x-1:ℝ):ℂ))
  have ha (j) : ‖a j‖ ≤ 1 / (1-x) := by
    rw [show a j = _ from rfl, norm_div, norm_one]
    exact one_div_le_one_div_of_le (show 0 < 1-x by linarith) (bound3 hx hx' j)
  let A := multiplier a ha
  let D : ℂ → WOp := fun μ => 1 + (μ + ((x-1:ℝ):ℂ)) • A
  have hd (μ : ℂ) (u : WSeq) (j : ℤ) :
      D μ u j = (1 + (μ + ((x-1:ℝ):ℂ)) * a j) * u j := by
    change u j + (μ + ((x-1:ℝ):ℂ)) * (a j * u j) = _
    ring
  have hD : AnalyticAt ℂ D (-((x-1:ℝ) : ℂ)) :=
    analyticAt_const.add ((analyticAt_id.add analyticAt_const).smul analyticAt_const)
  obtain ⟨F, hF, hf⟩ := quotient_family (N := fun _ => A) (n := fun _ => a)
    (d := fun μ j => 1 + (μ + ((x-1:ℝ):ℂ)) * a j) hD analyticAt_const (by
      apply ContinuousLinearMap.ext
      intro u
      apply lp.ext
      funext j
      rw [hd]
      simp) hd (fun _ _ _ => rfl)
  refine ⟨F, hF, ?_⟩
  filter_upwards [hf] with μ hμ
  intro u j
  have hne : (j : ℂ) - ((x-1:ℝ):ℂ) ≠ 0 := norm_pos_iff.mp ((show 0 < 1-x by linarith).trans_le (bound3 hx hx' j))
  rw [hμ]
  have hq : 1 + (μ + ((x-1:ℝ):ℂ)) * a j = ((j : ℂ) + μ) / ((j : ℂ) - ((x-1:ℝ):ℂ)) := by
    unfold a
    field_simp
    ring
  rw [hq, show a j = 1 / ((j : ℂ) - ((x-1:ℝ):ℂ)) from rfl, div_div_div_cancel_right₀ hne]

/-- Restrict the analytic multiplier to the physical real detuning t.
R is 1/q and G is K(q), where q = x − 1 − j + t. -/
theorem symbols {x : ℝ} (hx : 1/2 < x) (hx' : x < 1) (α : ℝ) :
    ∃ R G : ℂ → WOp, AnalyticAt ℂ R 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ u : WSeq, ∀ j : ℤ,
        R t u j = ((x - 1 - j + t : ℝ) : ℂ)⁻¹ * u j ∧
        G t u j = (scaledK α (x - 1 - j + t) : ℂ) * u j := by
  obtain ⟨T, hT, ht⟩ := tanh_family α (x-1)
  obtain ⟨F, hF, hf⟩ := reciprocal3 hx hx'
  let μ (t : ℂ) := -((x-1:ℝ) : ℂ) + (-1:ℂ)*t
  have hμ : AnalyticAt ℂ μ 0 :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have he : μ 0 = -((x-1:ℝ) : ℂ) := by simp [μ]
  rw [← he] at hT hF ht hf
  have hlim : Tendsto (fun t : ℝ => μ t) (𝓝 0) (𝓝 (μ 0)) :=
    hμ.continuousAt.tendsto.comp (by simpa using (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto)
  refine ⟨fun t => -F (μ t), fun t => (Real.tanh α : ℂ)⁻¹ • (T (μ t) * F (μ t)),
    (hF.comp hμ).neg, (analyticAt_const (v := (Real.tanh α : ℂ)⁻¹)).smul
      ((hT.comp hμ).mul (hF.comp hμ)), ?_⟩
  filter_upwards [hlim.eventually ht, hlim.eventually hf] with t ht' hf'
  intro u j
  have hq : (j : ℂ) + μ t = -((x - 1 - j + t : ℝ) : ℂ) := by
    unfold μ
    push_cast
    ring
  constructor
  · change -(F (μ t) u j) = _
    rw [hf', hq, one_div, inv_neg, neg_mul, neg_neg]
  · change (Real.tanh α : ℂ)⁻¹ * (T (μ t) (F (μ t) u) j) = _
    rw [ht', hf', hq, mul_neg, Complex.tanh_neg, ← Complex.ofReal_mul,
      ← Complex.ofReal_tanh, scaledK, Complex.ofReal_div, Complex.ofReal_mul]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_neg]
    ring

end HPTBW.Five
