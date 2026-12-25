import HPTBW.HigherOrder.Growth.EvenDivision

noncomputable section
namespace HPTBW.Degenerate
open Filter Topology

/-- Remove all residual powers in an even analytic scalar. -/
theorem even_order {g : ℝ → ℝ} (ha : AnalyticAt ℝ g 0) (he : ∀ e, g (-e) = g e)
    (hn : ¬ ∀ᶠ e in 𝓝 (0:ℝ), g e = 0) :
    ∃ k : ℕ, ∃ h : ℝ → ℝ, AnalyticAt ℝ h 0 ∧ h 0 ≠ 0 ∧
      ∀ᶠ e in 𝓝 (0:ℝ), g e = e^(2*k) * h e := by
  obtain ⟨n,h,hh,h0,hq⟩ := ha.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  have ht : Tendsto (fun e : ℝ => -e) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α:=ℝ) (x:=𝓝 0)).neg
  have heq : ∀ᶠ e in 𝓝 (0:ℝ), g e = e^n * h e := by
    simpa only [EventuallyEq,sub_zero,smul_eq_mul] using hq
  have hl : (fun e => (-1:ℝ)^n * h (-e)) =ᶠ[𝓝[≠] (0:ℝ)] h := by
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [heq,ht.eventually heq] with e hu hv hn'
    change e ≠ 0 at hn'
    rw [he,hu,show (-e)^n = (-1:ℝ)^n * e^n by rw [neg_eq_neg_one_mul,mul_pow]] at hv
    apply mul_left_cancel₀ (pow_ne_zero n hn')
    linear_combination -hv
  have ht' := (hh.continuousAt.tendsto.comp ht).const_mul ((-1:ℝ)^n)
  have hs : (-1:ℝ)^n * h 0 = h 0 :=
    tendsto_nhds_unique ((ht'.mono_left nhdsWithin_le_nhds).congr' hl)
      (hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rcases Nat.even_or_odd n with ⟨k,hk⟩|ho
  · exact ⟨k,h,hh,h0,by rw [← two_mul] at hk; rwa [← hk]⟩
  · rw [ho.neg_one_pow] at hs
    exact False.elim (h0 (by linarith))

end HPTBW.Degenerate
