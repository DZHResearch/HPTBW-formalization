import HPTBW.P2
import HPTBW.HigherOrder.Morse.MorseInverse
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Real-analytic choices of complex square roots for the signed discriminant. -/
noncomputable section
open Filter Topology
namespace HPTBW.A1

private theorem positiveRoot {d : ℝ → ℝ} (hd : AnalyticAt ℝ d 0) (h0 : 0 < d 0) :
    ∃ r : ℝ → ℂ, AnalyticAt ℝ r 0 ∧
      ∀ᶠ e in 𝓝 (0:ℝ), (r e)^2 = (d e:ℂ) ∧ 0 < (r e).re := by
  obtain ⟨s,hs,hs0,he⟩ := Morse.sqrt_germ h0
  let u : ℝ → ℂ := fun e => (d e:ℂ) - (d 0:ℂ)
  have hu : AnalyticAt ℝ u 0 :=
    ((Complex.ofRealCLM.analyticAt _).comp hd).sub analyticAt_const
  have hu0 : u 0 = 0 := sub_self _
  have ht : Tendsto u (𝓝 0) (𝓝 0) := hu0 ▸ hu.continuousAt.tendsto
  let r := s ∘ u
  have hr : AnalyticAt ℝ r 0 := hs.restrictScalars.comp_of_eq hu hu0
  have hp : 0 < (r 0).re := by
    simpa [r,hu0,hs0] using (Real.sqrt_pos.mpr h0)
  have hc : ContinuousAt (fun e => (r e).re) 0 :=
    Complex.continuous_re.continuousAt.comp hr.continuousAt
  have hp' : ∀ᶠ e in 𝓝 (0:ℝ), 0 < (r e).re :=
    continuousAt_const.eventually_lt hc hp
  refine ⟨r,hr,?_⟩
  filter_upwards [ht.eventually he,hp'] with e hs' hpos
  exact ⟨hs'.trans (add_sub_cancel _ _),hpos⟩

/-- Select the upper root for positive discriminant and the right root for negative
discriminant. The equation uses the negative of the real discriminant. -/
theorem splitRoots {d : ℝ → ℝ} (hd : AnalyticAt ℝ d 0) (h0 : d 0 ≠ 0) :
    ∃ s : ℝ → ℂ, AnalyticAt ℝ s 0 ∧
      (∀ᶠ e in 𝓝 (0:ℝ), (s e)^2 = -(d e:ℂ) ∧ (0 < d 0 → 0 < (s e).im) ∧
        (d 0 < 0 → 0 < (s e).re)) := by
  rcases lt_or_gt_of_ne h0 with h | h
  · obtain ⟨s,hs,he⟩ := positiveRoot hd.neg (neg_pos.mpr h)
    refine ⟨s,hs,?_⟩
    filter_upwards [he] with e he'
    exact ⟨he'.1.trans (Complex.ofReal_neg _),fun h' => (h.not_gt h').elim,fun _ => he'.2⟩
  · obtain ⟨r,hr,he⟩ := positiveRoot hd h
    have hs : AnalyticAt ℝ (fun e => Complex.I * r e) 0 := analyticAt_const.mul hr
    refine ⟨_,hs,?_⟩
    filter_upwards [he] with e he'
    refine ⟨?_,fun _ => ?_,fun h' => (h.not_gt h').elim⟩
    · rw [mul_pow,Complex.I_sq,he'.1,neg_one_mul]
    · rw [Complex.I_mul_im]
      exact he'.2

/-- A one-sided sign bound on a two-sided neighbourhood forces the order of every
nonzero germ to be even. Comparing opposite arguments handles both sign choices. -/
private theorem evenOrder {d g : ℝ → ℝ} {n : ℕ}
    (h : (∀ᶠ e in 𝓝 (0:ℝ), 0 ≤ d e) ∨ (∀ᶠ e in 𝓝 (0:ℝ), d e ≤ 0))
    (hg : AnalyticAt ℝ g 0) (hg0 : g 0 ≠ 0) (he : ∀ᶠ e in 𝓝 (0:ℝ), d e = e^n * g e) :
    Even n := by
  have ht : Tendsto (fun e : ℝ => -e) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).neg
  have hd : ∀ᶠ e in 𝓝 (0:ℝ), 0 ≤ d e * d (-e) := by
    rcases h with h | h
    · filter_upwards [h,ht.eventually h] with e h₁ h₂
      exact mul_nonneg h₁ h₂
    · filter_upwards [h,ht.eventually h] with e h₁ h₂
      exact mul_nonneg_of_nonpos_of_nonpos h₁ h₂
  have hp : ∀ᶠ e in 𝓝 (0:ℝ), 0 < g e * g (-e) :=
    (hg.continuousAt.tendsto.mul (hg.continuousAt.tendsto.comp ht)).eventually
      (lt_mem_nhds (mul_self_pos.mpr hg0))
  by_contra hn
  have ho := Nat.not_even_iff_odd.mp hn
  have hf : ∀ᶠ e in 𝓝 (0:ℝ), e = 0 := by
    filter_upwards [he,ht.eventually he,hd,hp] with e h₁ h₂ h₃ h₄
    by_contra he'
    rw [h₁,h₂,ho.neg_pow, mul_mul_mul_comm,mul_neg] at h₃
    exact (mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_self_pos.mpr
      (pow_ne_zero n he'))) h₄).not_ge h₃
  obtain ⟨e,hz,hne⟩ := ((hf.filter_mono (nhdsWithin_le_nhds :
    𝓝[≠] (0:ℝ) ≤ 𝓝 0)).and eventually_mem_nhdsWithin).exists
  exact hne hz

/-- An analytic discriminant of either fixed weak sign has an analytic choice of
root of its negative. At a zero we use a signed power, preserving analyticity. -/
theorem sameSignRoots {d : ℝ → ℝ} (hd : AnalyticAt ℝ d 0)
    (h : (∀ᶠ e in 𝓝 (0:ℝ), 0 ≤ d e) ∨ (∀ᶠ e in 𝓝 (0:ℝ), d e ≤ 0)) :
    ∃ s : ℝ → ℂ, AnalyticAt ℝ s 0 ∧ ∀ᶠ e in 𝓝 (0:ℝ), (s e)^2 = -(d e:ℂ) := by
  by_cases hz : ∀ᶠ e in 𝓝 (0:ℝ), d e = 0
  · refine ⟨fun _ => 0,analyticAt_const,?_⟩
    filter_upwards [hz] with e he
    simp [he]
  obtain ⟨n,g,hg,hg0,he⟩ := hd.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hz
  simp only [sub_zero,smul_eq_mul] at he
  obtain ⟨m,rfl⟩ := evenOrder h hg hg0 he
  obtain ⟨s,hs,hse⟩ := splitRoots hg hg0
  have ha : AnalyticAt ℝ (fun e : ℝ => (e:ℂ)^m * s e) 0 :=
    ((Complex.ofRealCLM.analyticAt _).pow m).mul hs
  refine ⟨_,ha,?_⟩
  filter_upwards [he,hse] with e h₁ h₂
  rw [mul_pow,h₂.1,h₁,Complex.ofReal_mul,Complex.ofReal_pow,pow_add,sq,mul_neg]

/-- At a zero of the discriminant the two choices of sign coalesce. -/
theorem edgeRoots_zero {d : ℝ → ℝ} (hd : AnalyticAt ℝ d 0) (h0 : d 0 = 0)
    (hpos : ∀ᶠ e in 𝓝 (0:ℝ), 0 ≤ d e) :
    ∃ s : ℝ → ℂ, AnalyticAt ℝ s 0 ∧ s 0 = 0 ∧
      ∀ᶠ e in 𝓝 (0:ℝ), (s e)^2 = -(d e:ℂ) := by
  obtain ⟨s,hs,he⟩ := sameSignRoots hd (.inl hpos)
  refine ⟨s,hs,?_,he⟩
  simpa [h0] using he.self_of_nhds

/-- Analytic roots for a nonnegative discriminant vanishing at the base point. -/
theorem edgeRoots {d : ℝ → ℝ} (hd : AnalyticAt ℝ d 0) (h0 : d 0 = 0)
    (hpos : ∀ᶠ e in 𝓝 (0:ℝ), 0 ≤ d e) :
    ∃ s : ℝ → ℂ, AnalyticAt ℝ s 0 ∧ ∀ᶠ e in 𝓝 (0:ℝ), (s e)^2 = -(d e:ℂ) := by
  obtain ⟨s,hs,_,he⟩ := edgeRoots_zero hd h0 hpos
  exact ⟨s,hs,he⟩

end HPTBW.A1
