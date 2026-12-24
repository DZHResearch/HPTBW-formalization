import HPTBW.Certificates.Quartic.P4Comparison
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Finite exceptional sets on the open depth axis. A meromorphic extension
at the shallow end need only agree with the physical function on the right. -/
noncomputable section
namespace HPTBW.General
open Set Filter Topology

def Shallow (b : ℝ → ℝ) : Prop :=
  ∃ (n : ℕ) (g : ℝ → ℝ), AnalyticAt ℝ g 0 ∧ ∀ᶠ a in 𝓝[>] (0:ℝ), g a = a^n * b a

/-- The two end conditions are different: at zero we require only a finite
pole, not a nonzero leading coefficient. -/
theorem finite_zeros {b : ℝ → ℝ} (hb : AnalyticOnNhd ℝ b (Ioi 0))
    (h₀ : Shallow b) (hinf : ∀ᶠ a in atTop, b a ≠ 0) :
    {a | 0 < a ∧ b a = 0}.Finite := by
  obtain ⟨a,ha,hne⟩ := ((eventually_gt_atTop 0).and hinf).exists
  have hz := (hb.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_Ioi).resolve_left
    (fun h => hne (h ha))
  obtain ⟨n,g,hg,hgb⟩ := h₀
  have hsmall : ∀ᶠ a in 𝓝[>] (0:ℝ), b a ≠ 0 := by
    rcases hg.eventually_eq_zero_or_eventually_ne_zero with h | h
    · obtain ⟨u,hu,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
        ((h.filter_mono nhdsWithin_le_nhds).and hgb)
      obtain ⟨x,hx,hxu⟩ := exists_between (show 0 < u from hu)
      apply False.elim
      apply hne
      apply hb.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioi
        (show x ∈ Ioi (0:ℝ) from hx) _ ha
      filter_upwards [Ioo_mem_nhds hx hxu] with y hy
      obtain ⟨hy₁,hy₂⟩ := hh hy
      exact (mul_eq_zero.mp (hy₂.symm.trans hy₁)).resolve_left (pow_ne_zero _ hy.1.ne')
    · filter_upwards [h.filter_mono (nhdsGT_le_nhdsNE _), hgb] with x hne he
      exact fun he' => hne (by rw [he,he',mul_zero])
  obtain ⟨u,hu,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  obtain ⟨v,hv⟩ := eventually_atTop.1 hinf
  have hsub : Icc u v ⊆ Ioi (0:ℝ) := fun _ hx => lt_of_lt_of_le (show 0 < u from hu) hx.1
  refine (isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin
    (hz.filter_mono (codiscreteWithin_mono hsub))).subset ?_
  rintro x ⟨hx,hzero⟩
  exact ⟨⟨le_of_not_gt (fun h => hh ⟨hx,h⟩ hzero),
    le_of_not_gt fun h => hv x h.le hzero⟩, fun h => h hzero⟩

/-- There is one countable exceptional set for all integer mode gaps.
This does not assert an amplitude threshold uniform in the gap. -/
theorem simultaneous {b : ℕ → ℝ → ℝ}
    (hb : ∀ p, 4 ≤ p → AnalyticOnNhd ℝ (b p) (Ioi 0))
    (h₀ : ∀ p, 4 ≤ p → Shallow (b p))
    (hinf : ∀ p, 4 ≤ p → ∀ᶠ a in atTop, b p a ≠ 0) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ a > 0, a ∉ E → ∀ p ≥ 4, b p a ≠ 0 := by
  refine ⟨⋃ p : ℕ, {a | 4 ≤ p ∧ 0 < a ∧ b p a = 0}, countable_iUnion fun p => ?_, ?_⟩
  · by_cases hp : 4 ≤ p
    · exact (finite_zeros (hb p hp) (h₀ p hp) (hinf p hp)).countable.mono fun _ h => h.2
    · simp [hp]
  · exact fun a ha h p hp hz => h (mem_iUnion.mpr ⟨p,hp,ha,hz⟩)

end HPTBW.General
