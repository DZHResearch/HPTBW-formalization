import HPTBW.HigherOrder.Coupling.GeneralInputs
import HPTBW.HigherOrder.Resonance.ResonanceDeep

/-! The numerator on the auxiliary slice cannot vanish identically
near t=1. Only the numerator and denominator are continued separately:
intermediate zeros of either denominator do not affect the argument. -/
noncomputable section
namespace HPTBW.General.Leading
open Filter Topology Set

private theorem line_analytic (p : ℕ) : AnalyticOnNhd ℝ (line p) (Ioi 0) := by
  intro t ht
  have ht' : 0 < t := ht
  have ht1 : AnalyticAt ℝ T t :=
    (analyticAt_const.sub analyticAt_id).div (analyticAt_const.add analyticAt_id)
      (show 1+t ≠ 0 by positivity)
  have hx : AnalyticAt ℝ (fun t : ℝ => (p*t-1)^2/(4*t)) t :=
    (((analyticAt_const.mul analyticAt_id).sub analyticAt_const).pow 2).div
      (analyticAt_const.mul analyticAt_id) (show 4*t ≠ 0 by positivity)
  exact (ht1.prod analyticAt_const).prod hx

private theorem line_eq {p : ℕ} (hp : 4 ≤ p) :
    ∀ᶠ t in 𝓝 (1:ℝ), line p t = ((T t,0),X p (T t,0)) := by
  have ht : Tendsto T (𝓝 1) (𝓝 0) := by
    rw [← T_one]
    exact (continuousAt_const.sub continuousAt_id).div
      (continuousAt_const.add continuousAt_id) (show (1:ℝ)+1 ≠ 0 by norm_num)
  filter_upwards [lt_mem_nhds (show (0:ℝ)<1 by norm_num),ht.eventually (X_slice hp)] with t h he
  change X p (T t,0) = (p*T (T t)-1)^2/(4*T (T t)) at he
  rw [T_T h] at he
  rw [he]
  rfl

theorem slice_germ {p : ℕ} (hp : 4 ≤ p) {N D : Params → ℝ}
    (hN : ∀ x, AnalyticAt ℝ N x) (hD : ∀ x, AnalyticAt ℝ D x)
    (hd : D (base p) ≠ 0)
    (he : ∀ x, D x ≠ 0 → force (data p x) p = N x / D x)
    (hline : ∀ᶠ t in 𝓝[>] (0:ℝ), force (data p (line p t)) p ≠ 0) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), N ((e,0),X p (e,0)) ≠ 0 := by
  let g := fun e : ℝ => (e,(0:ℝ))
  have hg : AnalyticAt ℝ g 0 := analyticAt_id.prod analyticAt_const
  have hx : AnalyticAt ℝ (fun e => X p (e,0)) 0 :=
    (X_analytic hp).comp (f := g) hg
  have ha : AnalyticAt ℝ (fun e => N ((e,0),X p (e,0))) 0 :=
    (hN _).comp (f := fun e => ((e,0),X p (e,0))) (hg.prod hx)
  rcases ha.eventually_eq_zero_or_eventually_ne_zero with hz|hz
  · exfalso
    have hn : AnalyticOnNhd ℝ (fun t => N (line p t)) (Ioi 0) :=
      fun t ht => (hN _).comp (f := line p) (line_analytic p t ht)
    have hdn : AnalyticOnNhd ℝ (fun t => D (line p t)) (Ioi 0) :=
      fun t ht => (hD _).comp (f := line p) (line_analytic p t ht)
    have ht : Tendsto T (𝓝 1) (𝓝 0) := by
      rw [← T_one]
      exact (continuousAt_const.sub continuousAt_id).div
        (continuousAt_const.add continuousAt_id) (show (1:ℝ)+1 ≠ 0 by norm_num)
    have hN0 : ∀ t > 0, N (line p t) = 0 := by
      apply hn.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioi
        (show (1:ℝ) ∈ Ioi 0 from (zero_lt_one : (0:ℝ)<1))
      filter_upwards [line_eq hp,ht.eventually hz] with t he' hz'
      rw [he']
      exact hz'
    have hD0 : ∀ᶠ t in 𝓝[>] (0:ℝ), D (line p t) = 0 := by
      filter_upwards [self_mem_nhdsWithin,hline] with t ht' hne
      by_contra h
      exact hne (by rw [he _ h,hN0 t ht',zero_div])
    obtain ⟨u,hu,hU⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hD0
    obtain ⟨t,h₁,h₂⟩ := exists_between (show 0 < u from hu)
    apply hd
    rw [← line_one]
    apply hdn.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioi
      (show t ∈ Ioi (0:ℝ) from h₁) _ (show (1:ℝ) ∈ Ioi 0 from (zero_lt_one : (0:ℝ)<1))
    filter_upwards [Ioo_mem_nhds h₁ h₂] with v hv
    exact hU hv
  · exact hz.filter_mono (nhdsGT_le_nhdsNE _)

end HPTBW.General.Leading
