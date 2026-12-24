import HPTBW.HigherOrder.Center.CenterReal
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars

/-! Schwarz reflection in a complex polydisc from reality on the totally
real slice, without an a priori symmetry of the operator away from it. -/
noncomputable section
namespace HPTBW.Center
open Filter Topology Morse Metric
open scoped ComplexConjugate

private theorem bar_analytic {g : ℂ → ℂ} {z : ℂ} (ha : AnalyticAt ℂ g (conj z)) :
    AnalyticAt ℂ (fun t => conj (g (conj t))) z := by
  obtain ⟨p,h⟩ := ha
  refine ⟨FormalMultilinearSeries.ofScalars ℂ (fun i => conj (p.coeff i)),
    hasFPowerSeriesAt_iff'.mpr ?_⟩
  have ht : Tendsto (conj : ℂ → ℂ) (𝓝 z) (𝓝 (conj z)) := Complex.continuous_conj.continuousAt
  filter_upwards [ht.eventually (hasFPowerSeriesAt_iff'.mp h)] with t hh
  have hi := Complex.hasSum_conj'.mpr hh
  simpa only [FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,map_sub,map_mul,map_pow,
    starRingEnd_self_apply] using hi

private theorem extend {f g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ z : ℂ, ‖z‖ < r → AnalyticAt ℂ f z)
    (hg : ∀ z : ℂ, ‖z‖ < r → AnalyticAt ℂ g z)
    (h : ∀ t : ℝ, ‖t‖ < r → g t = conj (f t)) :
    ∀ z : ℂ, ‖z‖ < r → g (conj z) = conj (f z) := by
  have h₁ : AnalyticOnNhd ℂ f (ball 0 r) := fun z hz =>
    hf z (by simpa [mem_ball] using hz)
  have h₂ : AnalyticOnNhd ℂ (fun z => conj (g (conj z))) (ball 0 r) :=
    fun z hz => bar_analytic (hg _ (by simpa [mem_ball] using hz))
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
    · filter_upwards [eventually_mem_nhdsWithin] with t ht
      exact Complex.ofReal_ne_zero.mpr ht
  have hfr : ∃ᶠ z in 𝓝[≠] (0:ℂ), conj (g (conj z)) = f z := by
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds (0:ℝ) hr)] with t ht
    simp [h t (by simpa [mem_ball] using ht)]
  have he := h₂.eqOn_of_preconnected_of_frequently_eq h₁ (convex_ball (0:ℂ) r).isPreconnected
    (mem_ball_self hr) hfr
  intro z hz
  simpa using congrArg (conj : ℂ → ℂ) (he (show z ∈ ball (0:ℂ) r by simpa [mem_ball] using hz))

theorem realGerm {f : Entry} (ha : AnalyticAt ℂ f 0)
    (h : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 0, conj (f (x.1,x.2.1,x.2.2)) = f (x.1,x.2.1,x.2.2)) :
    RealGerm f := by
  obtain ⟨r,hr,hA⟩ := Metric.mem_nhds_iff.mp ha.eventually_analyticAt
  obtain ⟨s,hs,hB⟩ := Metric.mem_nhds_iff.mp h
  let d := min r s
  have hd : 0 < d := lt_min hr hs
  have a {x y z : ℂ} (hx : ‖x‖ < d) (hy : ‖y‖ < d) (hz : ‖z‖ < d) :
      AnalyticAt ℂ f (x,y,z) := by
    apply hA
    rw [mem_ball,dist_zero_right,Prod.norm_def,Prod.norm_def]
    exact (max_lt hx (max_lt hy hz)).trans_le (min_le_left _ _)
  have b {x y z : ℝ} (hx : ‖x‖ < d) (hy : ‖y‖ < d) (hz : ‖z‖ < d) :
      f (x,y,z) = conj (f (x,y,z)) := by
    symm
    apply hB (a := (x,y,z))
    rw [mem_ball,dist_zero_right,Prod.norm_def,Prod.norm_def]
    exact (max_lt hx (max_lt hy hz)).trans_le (min_le_right _ _)
  have c {x : ℂ} {y z : ℝ} (hx : ‖x‖ < d) (hy : ‖y‖ < d) (hz : ‖z‖ < d) :
      f (conj x,y,z) = conj (f (x,y,z)) := by
    have h (t : ℂ) (ht : ‖t‖ < d) : AnalyticAt ℂ (fun w : ℂ => f (w,y,z)) t :=
      (a ht (by simpa using hy : ‖(y:ℂ)‖ < d) (by simpa using hz : ‖(z:ℂ)‖ < d)).comp
        (f := fun w => (w,(y:ℂ),(z:ℂ))) (analyticAt_id.prod analyticAt_const)
    exact extend hd h h (fun t ht => b ht hy hz) x hx
  have e {x y : ℂ} {z : ℝ} (hx : ‖x‖ < d) (hy : ‖y‖ < d) (hz : ‖z‖ < d) :
      f (conj x,conj y,z) = conj (f (x,y,z)) := by
    have h (u : ℂ) (hu : ‖u‖ < d) (t : ℂ) (ht : ‖t‖ < d) :
        AnalyticAt ℂ (fun w : ℂ => f (u,w,z)) t :=
      (a hu ht (by simpa using hz : ‖(z:ℂ)‖ < d)).comp
        (f := fun w => (u,w,(z:ℂ))) (analyticAt_const.prod (analyticAt_id.prod analyticAt_const))
    exact extend hd (h x hx) (h (conj x) (by simpa using hx)) (fun t ht => c hx ht hz) y hy
  filter_upwards [ball_mem_nhds (0:X) hd] with ⟨x,y,z⟩ hu
  simp only [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at hu
  obtain ⟨hx,hy,hz⟩ := hu
  have hh (u v : ℂ) (hu : ‖u‖ < d) (hv : ‖v‖ < d) (t : ℂ) (ht : ‖t‖ < d) :
      AnalyticAt ℂ (fun w : ℂ => f (u,v,w)) t :=
    (a hu hv ht).comp (f := fun w => (u,v,w))
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
  exact extend hd (hh x y hx hy) (hh (conj x) (conj y) (by simpa using hx) (by simpa using hy))
    (fun t ht => e hx hy ht) z hz

end HPTBW.Center
