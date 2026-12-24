import HPTBW.Instability.Quadratic.SpectralPair

/-!
Creedon, Deconinck & Trichtchenko (2021), §4, after (49).
A corollary in the full Fourier representation of (11), (12) and (19)–(20).
The nonzero limiting frequency and the lower bound on the modulus separate
this instability from spectral growth at the origin.
-/
open Filter Topology
namespace HPTBW.Paper

theorem any_wavenumber (κ h₀ : ℝ) (hk : 0 < κ) (hh : 0 < h₀) :
    let α := κ * h₀
    (∃ S, Branch α S) ∧
    ∃ (μ₀ ν C : ℝ) (lam₀ : ℂ) (Λ : ℝ → ℂ),
      Zone μ₀ ∧ lam₀ ≠ 0 ∧
      (∃ n m : ℤ, m - n = 2 ∧
        lam₀ = -Complex.I * Ω α 1 (n + μ₀) ∧ lam₀ = -Complex.I * Ω α (-1) (m + μ₀)) ∧
      0 < C ∧ Tendsto Λ (𝓝[≠] 0) (𝓝 lam₀) ∧
      Tendsto (fun ε => (Λ ε).re / ε^2) (𝓝[≠] 0) (𝓝 C) ∧
      ∀ S, Branch α S → ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
        Zone (μ₀ + ν*ε^2) ∧ ‖lam₀‖ / 2 < ‖Λ ε‖ ∧
        0 < (Λ ε).re ∧ C / 2 * ε^2 ≤ (Λ ε).re ∧
        ∃ v : Vector, H1 v ∧ v ≠ 0 ∧
          linearized α S ε (μ₀ + ν*ε^2) v = Λ ε • v := by
  let α := κ * h₀
  have ha : 0 < α := mul_pos hk hh
  obtain ⟨x, ν, z, Λ, _, _, _, hc, hC, _, hz, hlim, he⟩ := explicit_growth ha
  have ht : Tendsto (fun ε : ℝ => (ε : ℂ)^2) (𝓝[≠] 0) (𝓝 0) := by
    have h : ContinuousAt (fun ε : ℝ => (ε : ℂ)^2) 0 := by fun_prop
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hl : Tendsto Λ (𝓝[≠] 0) (𝓝 (freq α x)) := by
    have h := (hz.mul ht).add_const (freq α x)
    rw [mul_zero, zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    have hn : (ε : ℂ)^2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast (show ε ≠ 0 from hε))
    change (Λ ε - freq α x) / (ε : ℂ)^2 * (ε : ℂ)^2 + freq α x = Λ ε
    rw [div_mul_cancel₀ _ hn, sub_add_cancel]
  have haway := hl.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hc.2.1)))
  refine ⟨(p1 α ha).1, -x, ν, growth α x, freq α x, Λ,
    hc.1, hc.2.1, hc.2.2, hC, hl, hlim, ?_⟩
  intro S hS
  filter_upwards [he S hS, haway, eventually_mem_nhdsWithin] with ε h hmod hε
  have hp := mul_pos (half_pos hC) (sq_pos_of_ne_zero (show ε ≠ 0 from hε))
  exact ⟨h.1, hmod, hp.trans_le h.2.1, h.2⟩

end HPTBW.Paper
