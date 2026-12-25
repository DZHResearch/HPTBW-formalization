import HPTBW.HigherOrder.Growth.EvenDivision
import HPTBW.Certificates.Cubic.P3Signed

/-! Local zeros of a signed coupling. In this file the first coordinate
is amplitude, the second depth. All uniqueness claims at amplitude zero
concern the divided coupling, never the unscaled off-diagonal. -/
noncomputable section
namespace HPTBW.Degenerate
open Filter Topology Set Asymptotics
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem joint_even {a : ℝ} {F : Pair → ℝ} (ha : AnalyticAt ℝ F (0,a))
    (h : ∀ᶠ x in 𝓝 a, ∀ᶠ e in 𝓝 (0:ℝ), F (-e,x) = F (e,x)) :
    ∀ᶠ u in 𝓝 ((0:ℝ),a), F (-u.1,u.2) = F u := by
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp ha.eventually_analyticAt
  have ht : Tendsto Prod.snd (𝓝 ((0:ℝ),a)) (𝓝 a) := continuousAt_snd
  filter_upwards [Metric.ball_mem_nhds ((0:ℝ),a) hr,ht.eventually h] with u hu he
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right] at hu
  let I := Metric.ball (0:ℝ) r
  have hm : (0:ℝ) ∈ I := Metric.mem_ball_self hr
  have hh (t : ℝ) (ht : t ∈ I) : AnalyticAt ℝ F (t,u.2) := by
    apply hr'
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨ht,hu.2⟩
  have h1 : AnalyticOnNhd ℝ (fun t : ℝ => F (-t,u.2)) I := by
    intro t ht
    have hn : -t ∈ I := by simpa [I,Metric.mem_ball] using ht
    exact (hh _ hn).comp (f:=fun t => (-t,u.2)) (analyticAt_id.neg.prod analyticAt_const)
  have h2 : AnalyticOnNhd ℝ (fun t : ℝ => F (t,u.2)) I :=
    fun t ht => (hh t ht).comp (f:=fun t => (t,u.2)) (analyticAt_id.prod analyticAt_const)
  exact h1.eqOn_of_preconnected_of_eventuallyEq h2 (convex_ball _ _).isPreconnected hm he
    (show u.1 ∈ I by simpa [I,Metric.mem_ball] using hu.1)

theorem drift {a d c : ℝ} {F : Pair → ℝ}
    (ha : AnalyticAt ℝ F (0,a)) (hz : F (0,a) = 0)
    (hd : HasDerivAt (fun x => F (0,x)) d a) (hd' : 0 < d)
    (he : ∀ᶠ u in 𝓝 ((0:ℝ),a), F (-u.1,u.2) = F u)
    (hc : Tendsto (fun e : ℝ => F (e,a) / e^2) (𝓝[≠] 0) (𝓝 c)) (hc' : 0 < c) :
    ∃ r : ℝ → ℝ, AnalyticAt ℝ r 0 ∧ r 0 = a ∧
      (∀ᶠ u in 𝓝 ((0:ℝ),a), F u = 0 ↔ u.2 = r u.1) ∧
      (∀ᶠ e in 𝓝 (0:ℝ), r (-e) = r e) ∧
      (∀ᶠ e in 𝓝[≠] (0:ℝ), r e < a) ∧
      (fun e => r e - (a - c / d * e^2)) =O[𝓝 0] (fun e => e^4) := by
  obtain ⟨r,ar,r0,eq,un⟩ := Arc.root F a d hd'.ne' hz ha hd
  have ht : Tendsto r (𝓝 0) (𝓝 a) := by simpa only [r0] using ar.continuousAt.tendsto
  have hn : Tendsto (fun e : ℝ => -e) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).neg
  have hpair : Tendsto (fun e => (e,r e)) (𝓝 0) (𝓝 (0,a)) := tendsto_id.prodMk_nhds ht
  have hev : ∀ᶠ e in 𝓝 (0:ℝ), r (-e) = r e := by
    filter_upwards [eq,hpair.eventually he,(hn.prodMk_nhds ht).eventually un] with e h h' h''
    exact (h'' (h'.trans h)).symm
  obtain ⟨aq,hq⟩ := quadratic ar (hev.filter_mono nhdsWithin_le_nhds)
  let Q := remainder r
  have hA : AnalyticAt ℝ (fun u : Pair => F (u.2,a+u.1)) (0,0) :=
    ha.comp_of_eq (f:=fun u : Pair => (u.2,a+u.1)) (analyticAt_snd.prod
      (analyticAt_const.add analyticAt_fst)) (by simp)
  obtain ⟨H,hH,hH'⟩ := General.local_quotient hA
  have hv : Tendsto (fun e : ℝ => ((e,0):Pair)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hD : H (0,0) = d := by
    have h1 : HasDerivAt (fun e => F (0,a+e)) d (0:ℝ) := by
      have h2 : HasDerivAt (fun x => F (0,x)) d (a+0) := by simpa using hd
      simpa using! h2.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add a)
    have h2 := (hasDerivAt_id' (0:ℝ)).mul ((hH.comp
      (f:=fun e => (e,0)) (analyticAt_id.prod analyticAt_const)).differentiableAt.hasDerivAt)
    have h3 : (fun e => e * H (e,0)) =ᶠ[𝓝 0] fun e => F (0,a+e) := by
      filter_upwards [hv.eventually hH'] with e hu
      simpa [hz,smul_eq_mul] using hu
    simpa using! (h2.congr_of_eventuallyEq h3.symm).unique h1
  have ht' : Tendsto (fun e => (r e-a,e)) (𝓝 0) (𝓝 (0,0)) := by
    simpa using (ht.sub_const a).prodMk_nhds (tendsto_id (α:=ℝ) (x:=𝓝 0))
  have hQ : Q 0 = -(c/d) := by
    have hl := (aq.continuousAt.tendsto.mul (hH.continuousAt.tendsto.comp ht')).neg
    rw [hD] at hl
    have hu : -(Q 0*d) = c := by
      refine tendsto_nhds_unique ((hl.mono_left nhdsWithin_le_nhds).congr' ?_) hc
      filter_upwards [eventually_mem_nhdsWithin, (ht'.eventually hH').filter_mono nhdsWithin_le_nhds,
        hq.filter_mono nhdsWithin_le_nhds,eq.filter_mono nhdsWithin_le_nhds] with e hn h he hr
      have hne : e ≠ 0 := hn
      change (r e-a) * H (r e-a,e) = F (e,a+(r e-a)) - F (e,a+0) at h
      rw [add_sub_cancel,hr,add_zero,zero_sub] at h
      rw [r0] at he
      change -(Q e * H (r e-a,e)) = F (e,a) / e^2
      rw [eq_div_iff (pow_ne_zero _ hne)]
      have hh : r e - a = e^2 * Q e := sub_eq_iff_eq_add'.mpr he
      rw [hh] at h ⊢
      linear_combination -h
    rw [← neg_div,eq_div_iff hd'.ne']
    linarith
  have hneg : Q 0 < 0 := by rw [hQ]; exact neg_neg_of_pos (div_pos hc' hd')
  refine ⟨r,ar,r0,?_,hev,?_,?_⟩
  · filter_upwards [un,(continuousAt_fst (p:=((0:ℝ),a))).tendsto.eventually eq] with u h hu
    exact ⟨h,fun he => by rwa [show u = (u.1,r u.1) from Prod.ext rfl he]⟩
  · filter_upwards [eventually_mem_nhdsWithin,hq.filter_mono nhdsWithin_le_nhds,
      (aq.continuousAt.eventually (gt_mem_nhds hneg)).filter_mono nhdsWithin_le_nhds] with e hn he hh
    rw [he,r0]
    exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (show e ≠ 0 from hn)) hh)
  obtain ⟨aR,hR⟩ := quadratic aq (Eventually.of_forall fun e => by simp [remainder,add_comm])
  have hO := aR.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one ‖remainder Q 0‖))
  apply Asymptotics.IsBigO.of_bound (‖remainder Q 0‖+1)
  filter_upwards [hq,hR,hO] with e he hr hb
  change Q e = Q 0 + e^2 * remainder Q e at hr
  change r e = r 0 + e^2 * Q e at he
  rw [r0,hr,hQ] at he
  rw [show r e - (a - c / d * e^2) = remainder Q e * e^4 by rw [he]; ring, norm_mul]
  exact mul_le_mul_of_nonneg_right hb.le (norm_nonneg _)

end HPTBW.Degenerate
