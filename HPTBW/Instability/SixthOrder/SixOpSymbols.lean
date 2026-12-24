import HPTBW.Fourier.Multipliers
import HPTBW.Stokes.Harmonic

/-!
# Symbols of the operator columns (p = 4)

See `symbols`.
-/
noncomputable section
open Filter Topology
namespace HPTBW.Six

/-- Restrict the analytic multiplier to the physical real detuning t.
R is 1/q and G is K(q), where q = x − 1 − j + t. -/
theorem symbols {x : ℝ} (hx : 1 < x) (hx' : x < 3/2) (α : ℝ) :
    ∃ R G : ℂ → WOp, AnalyticAt ℂ R 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ u : WSeq, ∀ j : ℤ,
        R t u j = ((x - 1 - j + t : ℝ) : ℂ)⁻¹ * u j ∧
        G t u j = (scaledK α (x - 1 - j + t) : ℂ) * u j := by
  obtain ⟨T, hT, ht⟩ := tanh_family α (x-1)
  obtain ⟨F, hF, hf⟩ := reciprocal_family (show 0 < x-1 by linarith) (by linarith)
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

end HPTBW.Six
