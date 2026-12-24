import HPTBW.Foundations.Model

/-!
# Passing to the small-amplitude growth limit

See `finish`.
-/

open Filter Topology
namespace HPTBW.Paper

/-- The exact eigenvalue branch gives the second-order limits and a single
radius for both signs of the real amplitude. -/
theorem finish {α μ₀ μ₂ : ℝ} {S : Stokes} {lam₀ : ℂ} {f : ℝ → ℂ}
    (hc : Collision α μ₀ lam₀) (hi : -(1/2) < μ₀) (hf : ContinuousAt f 0)
    (hp : 0 < (f 0).re)
    (he : ∀ᶠ e in 𝓝[≠] (0:ℝ), Eigen α S e (μ₀+μ₂*e^2) (lam₀+(e:ℂ)^2*f e)) :
    Instability α S := by
  let μ : ℝ → ℝ := fun e => μ₀ + μ₂ * e^2
  let Λ : ℝ → ℂ := fun e => lam₀ + (e:ℂ)^2 * f e
  have hlam : lam₀.re = 0 := by
    obtain ⟨n, m, _, hn, _⟩ := hc.2.2
    rw [hn]
    simp
  have hr (e : ℝ) : (Λ e).re = e^2 * (f e).re := by
    unfold Λ
    rw [← Complex.ofReal_pow]
    simp only [Complex.add_re, hlam, zero_add, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have ht : Tendsto (fun e => (f e).re) (𝓝 0) (𝓝 (f 0).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hf.tendsto
  have hne : ∀ᶠ e in 𝓝[≠] (0:ℝ), e ≠ 0 := eventually_mem_nhdsWithin
  refine ⟨μ₀, μ₂, lam₀, f 0, μ, Λ, hc, hp, ?_, ?_, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hne] with e h
    change μ₂ = (μ₀ + μ₂ * e^2 - μ₀) / e^2
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (pow_ne_zero 2 h)]
  · refine (hf.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hne] with e h
    have hc' : (e:ℂ)^2 ≠ 0 := pow_ne_zero 2 (by simpa using h)
    change f e = (lam₀ + (e:ℂ)^2 * f e - lam₀) / (e:ℂ)^2
    rw [add_sub_cancel_left, mul_comm, mul_div_cancel_right₀ _ hc']
  · refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hne] with e h
    rw [hr, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero 2 h)]
  · have hμ : Tendsto μ (𝓝 0) (𝓝 μ₀) := by
      have h : ContinuousAt μ 0 := by unfold μ; fun_prop
      simpa [μ] using h.tendsto
    have hz : ∀ᶠ e in 𝓝 (0:ℝ), μ e ∈ Set.Ioo (-(1/2)) (1/2) :=
      hμ.eventually (Ioo_mem_nhds hi hc.1.2)
    have hpos : ∀ᶠ e in 𝓝 (0:ℝ), 0 < (f e).re := ht.eventually (lt_mem_nhds hp)
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp
      ((hz.and hpos).and (eventually_nhdsWithin_iff.mp he))
    refine ⟨δ, hδ, ?_⟩
    intro e h₁ h₂
    have h₃ : e ≠ 0 := abs_pos.mp h₁
    obtain ⟨⟨hz', hpos'⟩, he'⟩ := h (y := e) (by simpa [Real.dist_eq] using h₂)
    refine ⟨⟨hz'.1.le, hz'.2⟩, ?_, he' h₃⟩
    rw [hr]
    exact mul_pos (sq_pos_of_ne_zero h₃) hpos'

end HPTBW.Paper

