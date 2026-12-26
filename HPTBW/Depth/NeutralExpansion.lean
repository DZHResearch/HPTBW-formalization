import HPTBW.Depth.NeutralQuadratic
import HPTBW.HigherOrder.Resonance.GeneralDivision

/-! Exact linear expansion about the entire line of double points.
The spectral shift is complex and Bloch detuning is real. -/
noncomputable section
namespace HPTBW.Depth.Neutral
open Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1100000

private theorem regular_of_mul {L : V → ℂ} (hl : AnalyticAt ℝ L 0)
    (hr : ∀ᶠ u in 𝓝 (0 : Plane × ℝ), u.2 ≠ 0 → conj (L (realPt u)) = L (realPt u)) :
    Regular L := by
  have ha := hl.comp_of_eq realPt_an (by simp [realPt])
  have h := hr.and (ha.eventually_analyticAt.mono fun _ h => h.continuousAt)
  refine ⟨hl,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr h] with u hu
  by_cases hn : u.2 = 0
  · have ht : Tendsto (fun t : ℝ => (u.1,t)) (𝓝[≠] (0:ℝ)) (𝓝 u) := by
      conv_rhs => rw [← Prod.mk.eta (p:=u),hn]
      exact tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
    have hc := hu.self_of_nhds.2.tendsto.comp ht
    apply tendsto_nhds_unique (Complex.conjCLE.continuous.continuousAt.tendsto.comp hc)
    apply hc.congr'
    filter_upwards [ht.eventually hu,eventually_mem_nhdsWithin] with t hh ht
    exact (hh.1 ht).symm
  · exact hu.self_of_nhds.1 hn

theorem expansion {F L : V → ℂ} {g : Plane × ℝ → ℝ} {b c : ℝ}
    (hl : AnalyticAt ℝ L 0) (hg : AnalyticAt ℝ g 0)
    (he : ∀ᶠ u in 𝓝 (0:V), F u = (g (u.1,0):ℂ) + u.2 * L u)
    (hr : ∀ᶠ u in 𝓝 (0:Plane × ℝ), F (realPt u) = (g u:ℂ))
    (hz : ∀ᶠ e in 𝓝 (0:ℝ), g ((e,0),0) = 0)
    (h1 : HasDerivAt (fun x => g (0,x)) b 0)
    (h2 : HasDerivAt (fun t => g ((0,t),0)) c 0) :
    LinearEntry F b c := by
  have hL : Regular L := by
    apply regular_of_mul hl
    filter_upwards [realPt_lim.eventually he,hr] with u hu hr hn
    have hh : (u.2:ℂ) * L (realPt u) = (g u:ℂ) - (g (u.1,0):ℂ) := by
      rw [← hr,hu]; exact (add_sub_cancel_left _ _).symm
    have hc := congrArg (fun z : ℂ => conj z) hh
    simp only [map_mul,Complex.conj_ofReal,map_sub] at hc
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hn) (hc.trans hh.symm)
  have h0 : g (0,0) = 0 := hz.self_of_nhds
  have hL0 : L 0 = b := by
    have hs : AnalyticAt ℝ (fun x : ℝ => L (0,x)) 0 :=
      hl.comp_of_eq (f:=fun x : ℝ => ((0:Plane),(x:ℂ)))
        (analyticAt_const.prod (Complex.ofRealCLM.analyticAt _)) (by simp)
    have hd := (Complex.ofRealCLM.hasDerivAt (x:=(0:ℝ))).mul hs.differentiableAt.hasDerivAt
    have hi : HasDerivAt (fun x : ℝ => (g (0,x):ℂ)) (b:ℂ) 0 :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ h1
    have ht : Tendsto (fun x : ℝ => ((0:Plane),x)) (𝓝 0) (𝓝 0) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have eq : (fun x : ℝ => (g (0,x):ℂ)) =ᶠ[𝓝 0] (fun x : ℝ => (x:ℂ) * L (0,x)) := by
      filter_upwards [ht.eventually hr,(realPt_lim.comp ht).eventually he] with x hh h
      simp only [Function.comp_apply] at h
      rw [← hh,h]; simp [realPt,h0]
    simpa using! hd.unique (hi.congr_of_eventuallyEq eq.symm)
  let G := fun p : Plane => g ((p.2,p.1),0)
  have ag : AnalyticAt ℝ G (0,0) := hg.comp
    (f:=fun p : Plane => ((p.2,p.1),0)) ((analyticAt_snd.prod analyticAt_fst).prod analyticAt_const)
  obtain ⟨K,hK,hq⟩ := General.local_quotient ag
  have ht : Tendsto (fun p : Plane => (p.2,p.1)) (𝓝 0) (𝓝 (0,0)) :=
    continuousAt_snd.tendsto.prodMk_nhds continuousAt_fst.tendsto
  have hK' : ∀ᶠ p in 𝓝 (0:Plane), p.2 * K (p.2,p.1) = g (p,0) := by
    filter_upwards [ht.eventually hq,(continuousAt_fst (p:=(0:Plane))).tendsto.eventually hz]
      with p h hh
    simpa only [G,smul_eq_mul,hh,sub_zero] using h
  have hK0 : K (0,0) = c := by
    have ht' : Tendsto (fun t : ℝ => ((0:ℝ),t)) (𝓝 0) (𝓝 0) := tendsto_const_nhds.prodMk_nhds tendsto_id
    have hk := (hasDerivAt_id' (0:ℝ)).mul ((hK.comp
      (f:=fun t => (t,0)) (analyticAt_id.prod analyticAt_const)).differentiableAt.hasDerivAt)
    simpa using! hk.unique (h2.congr_of_eventuallyEq (ht'.eventually hK'))
  let B := fun u : V => (K (u.1.2,u.1.1):ℂ)
  have hB : Regular B := by
    have ah : AnalyticAt ℝ (fun u : V => (u.1.2,u.1.1)) 0 :=
      (analyticAt_snd.comp analyticAt_fst).prod (analyticAt_fst.comp analyticAt_fst)
    exact ⟨(Complex.ofRealCLM.analyticAt _).comp (hK.comp (f:=fun u : V => (u.1.2,u.1.1)) ah),Eventually.of_forall
      fun _ => Complex.conj_ofReal _⟩
  refine ⟨L,B,hL,hB,hL0,congrArg Complex.ofReal hK0,?_⟩
  filter_upwards [he,(continuousAt_fst (p:=(0:V))).tendsto.eventually hK'] with u h hh
  rw [h,← hh,Complex.ofReal_mul,add_comm]

end HPTBW.Depth.Neutral
