import HPTBW.HigherOrder.Morse.MorseInverse
import Mathlib.Tactic.LinearCombination
/-! Center the frequency at the critical point, divide twice, and
recover the exact value of the quadratic factor at the collision. -/
noncomputable section
namespace HPTBW.Morse
open Filter Topology
set_option maxHeartbeats 1200000

theorem critical {f : X → ℂ} (ha : AnalyticAt ℂ f 0) (h1 : dz f 0 = 0)
    (h2 : dz (dz f) 0 ≠ 0) :
    ∃ m : P → ℂ, AnalyticAt ℂ m 0 ∧ m 0 = 0 ∧
    (∀ᶠ p in 𝓝 (0:P), dz f (m p,p) = 0) ∧
    (∀ᶠ u in 𝓝 (0:X), dz f u = 0 → u.1 = m u.2) := by
  obtain ⟨r,hr⟩ := inverse (dz_analytic ha) h1 h2
  have hc : AnalyticAt ℂ (fun p : P => ((0:ℂ),p)) 0 :=
    analyticAt_const.prod analyticAt_id
  refine ⟨fun p => r (0,p),hr.an.comp (f := fun p => (0,p)) hc,hr.zero,
    hc.continuousAt.tendsto.eventually hr.right,?_⟩
  filter_upwards [hr.left] with u hu hz
  rw [hz] at hu
  exact hu.symm

private theorem shifted_dz {f g : X → ℂ} {m : P → ℂ}
    (ha : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (hm : AnalyticAt ℂ m 0)
    (hm0 : m 0 = 0)
    (he : ∀ᶠ u in 𝓝 (0:X), u.1 * g u = f (u.1+m u.2,u.2) - f (m u.2,u.2)) :
    ∀ᶠ u in 𝓝 (0:X), dz f (u.1+m u.2,u.2) = g u + u.1*dz g u := by
  have ht : Tendsto (fun u : X => (u.1+m u.2,u.2)) (𝓝 0) (𝓝 0) := by
    have h₁ : Tendsto (fun u : X => m u.2) (𝓝 0) (𝓝 0) := by
      have h := hm.continuousAt.tendsto
      rw [hm0] at h
      exact h.comp (continuousAt_snd (p := (0:X))).tendsto
    have h₂ : Tendsto (fun u : X => u.1) (𝓝 0) (𝓝 0) := continuousAt_fst
    have h := h₂.add h₁
    rw [zero_add] at h
    exact h.prodMk_nhds (continuousAt_snd (p := (0:X))).tendsto
  filter_upwards [he.eventually_nhds,hg.eventually_analyticAt,ht.eventually ha.eventually_analyticAt]
    with ⟨z,p⟩ h hg' ha'
  have hw : Tendsto (fun t : ℂ => (t,p)) (𝓝 z) (𝓝 (z,p)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have ht' : HasDerivAt (fun t : ℂ => (t + m p,p)) (1,0) z :=
    ((hasDerivAt_id' z).add_const (m p)).prodMk (hasDerivAt_const z p)
  have hd := (ha'.hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt z ht').sub_const (f (m p,p))
  have hl := (hasDerivAt_id' z).mul (dz_slice hg')
  have hi := hd.unique (hl.congr_of_eventuallyEq
    ((hw.eventually h).mono fun t ht => ht.symm))
  simpa only [dz,one_mul] using hi

theorem factor {f : X → ℂ} {m : P → ℂ} {k : ℝ}
    (ha : AnalyticAt ℂ f 0) (hm : AnalyticAt ℂ m 0) (hm0 : m 0 = 0)
    (hc : ∀ᶠ p in 𝓝 (0:P), dz f (m p,p) = 0)
    (h2 : dz (dz f) 0 = -2*(k:ℂ)) :
    ∃ H : X → ℂ, AnalyticAt ℂ H 0 ∧ H 0 = (k:ℂ) ∧
      ∀ᶠ u in 𝓝 (0:X), f u = f (m u.2,u.2) - (u.1-m u.2)^2*H u := by
  have hp : AnalyticAt ℂ (fun u : X => u.1) 0 := (ContinuousLinearMap.fst ℂ ℂ P).analyticAt _
  have hq : AnalyticAt ℂ (fun u : X => u.2) 0 := (ContinuousLinearMap.snd ℂ ℂ P).analyticAt _
  have hm' := hm.comp (f := fun u : X => u.2) hq
  let plus := fun u : X => (u.1+m u.2,u.2)
  let minus := fun u : X => (u.1-m u.2,u.2)
  have ap : AnalyticAt ℂ plus 0 := (hp.add hm').prod hq
  have am : AnalyticAt ℂ minus 0 := (hp.sub hm').prod hq
  have ep : plus 0 = 0 := by simp [plus,hm0]
  have em : minus 0 = 0 := by simp [minus,hm0]
  have af : AnalyticAt ℂ (f ∘ plus) 0 :=
    (show AnalyticAt ℂ f (plus 0) by rwa [ep]).comp ap
  obtain ⟨g,hg,he⟩ := local_quotient (z := 0) af
  have h : ∀ᶠ u in 𝓝 (0:X), u.1 * g u = f (u.1+m u.2,u.2) - f (m u.2,u.2) := by
    simpa [Function.comp_def,plus,smul_eq_mul] using! he
  have hz := shifted_dz ha hg hm hm0 h
  have h0 : ∀ᶠ p in 𝓝 (0:P), g (0,p) = 0 := by
    have ht : Tendsto (fun p : P => ((0:ℂ),p)) (𝓝 0) (𝓝 0) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually hz,hc] with p he' hc'
    simpa [hc'] using he'.symm
  have hder : dz (dz f) 0 = 2 * dz g 0 := by
    have ht : Tendsto (fun z : ℂ => (z,(0:P))) (𝓝 0) (𝓝 0) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    have hE : (fun z : ℂ => dz f (z,0)) =ᶠ[𝓝 0]
        (fun z => g (z,0) + z * dz g (z,0)) := by
      filter_upwards [ht.eventually hz] with z he'
      simpa only [hm0,add_zero] using he'
    have dg := dz_slice (z := 0) (p := 0) hg
    have ddg := dz_slice (z := 0) (p := 0) (dz_analytic hg)
    have ddf := dz_slice (z := 0) (p := 0) (dz_analytic ha)
    have eq := ddf.unique ((dg.add ((hasDerivAt_id' (0:ℂ)).mul ddg)).congr_of_eventuallyEq hE)
    simpa only [one_mul,zero_mul,add_zero,two_mul] using! eq
  obtain ⟨v,hv,ev⟩ := local_quotient (z := 0) hg
  have he' : ∀ᶠ u in 𝓝 (0:X), u.1 * v u = g u := by
    filter_upwards [ev,hq.continuousAt.tendsto.eventually h0] with u hu hu'
    simpa only [smul_eq_mul,hu',sub_zero] using hu
  have hv0 : v 0 = dz g 0 := by
    have ht : Tendsto (fun z : ℂ => (z,(0:P))) (𝓝 0) (𝓝 0) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    have dv := (hasDerivAt_id' (0:ℂ)).mul (dz_slice (z := 0) (p := 0) hv)
    have dg := dz_slice (z := 0) (p := 0) hg
    have eq := (dv.congr_of_eventuallyEq ((ht.eventually he').mono fun _ h => h.symm)).unique dg
    simpa only [one_mul,zero_mul,add_zero] using! eq
  have ht : Tendsto minus (𝓝 0) (𝓝 0) := by
    have h := am.continuousAt.tendsto
    rwa [em] at h
  refine ⟨fun u => -v (minus u),
    ((show AnalyticAt ℂ v (minus 0) by rwa [em]).comp am).neg,?_,?_⟩
  · change -v (minus 0) = _
    rw [em,hv0]
    apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
    rw [mul_neg,← hder,h2]; ring
  filter_upwards [ht.eventually h,ht.eventually he'] with u hu hu'
  simp only [minus,sub_add_cancel] at hu hu' ⊢
  rw [← hu'] at hu
  linear_combination -hu

end HPTBW.Morse
