import HPTBW.Depth.DepthDrift

/-! The sign of the divided coupling on either side of a moving zero.
The analytic unit is normalized by the derivative in the depth variable. -/
noncomputable section
namespace HPTBW.Degenerate
open Filter Topology
set_option maxHeartbeats 1200000

theorem moving_factor {G : Pair → ℝ} {r : ℝ → ℝ} {a d : ℝ}
    (hG : AnalyticAt ℝ G (0,a)) (hr : AnalyticAt ℝ r 0) (h0 : r 0 = a)
    (hz : ∀ᶠ e in 𝓝 (0:ℝ), G (e,r e) = 0)
    (hd : HasDerivAt (fun x => G (0,x)) d a) :
    ∃ U : Pair → ℝ, AnalyticAt ℝ U (0,a) ∧ U (0,a) = d ∧
      ∀ᶠ u in 𝓝 ((0:ℝ),a), G u = (u.2-r u.1) * U u := by
  have ha : AnalyticAt ℝ (fun u : Pair => G (u.2,r u.2+u.1)) (0,0) :=
    hG.comp_of_eq (f:=fun u : Pair => (u.2,r u.2+u.1))
      (analyticAt_snd.prod ((hr.comp (f:=Prod.snd) analyticAt_snd).add analyticAt_fst))
      (by simp [h0])
  obtain ⟨H,hH,hq⟩ := General.local_quotient ha
  let φ := fun u : Pair => (u.2-r u.1,u.1)
  have hφ : AnalyticAt ℝ φ (0,a) :=
    (analyticAt_snd.sub (hr.comp (f:=Prod.fst) analyticAt_fst)).prod analyticAt_fst
  have φ0 : φ (0,a) = (0,0) := by simp [φ,h0]
  refine ⟨H ∘ φ,hH.comp_of_eq hφ φ0,?_,?_⟩
  · rw [Function.comp_apply,φ0]
    have hi : HasDerivAt (fun t => G (0,a+t)) d (0:ℝ) := by
      have hj : HasDerivAt (fun x => G (0,x)) d (a+0) := by simpa using hd
      simpa using! hj.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add a)
    have ht : Tendsto (fun t : ℝ => ((t,0):Pair)) (𝓝 0) (𝓝 (0,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    have hk := (hasDerivAt_id' (0:ℝ)).mul ((hH.comp
      (f:=fun t => (t,0)) (analyticAt_id.prod analyticAt_const)).differentiableAt.hasDerivAt)
    have he : (fun t => t * H (t,0)) =ᶠ[𝓝 0] fun t => G (0,a+t) := by
      have hb : G (0,a) = 0 := by simpa [h0] using hz.self_of_nhds
      filter_upwards [ht.eventually hq] with t h
      simpa [smul_eq_mul,h0,hb] using h
    simpa using! (hk.congr_of_eventuallyEq he.symm).unique hi
  · have ht := hφ.continuousAt.tendsto
    rw [φ0] at ht
    filter_upwards [ht.eventually hq,(continuousAt_fst (p:=((0:ℝ),a))).tendsto.eventually hz]
      with u h he
    simpa only [φ,Function.comp_apply,smul_eq_mul,add_sub_cancel,add_zero,he,sub_zero] using h.symm

end HPTBW.Degenerate
