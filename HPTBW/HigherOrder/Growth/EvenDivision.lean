import HPTBW.HigherOrder.Resonance.GeneralDivision
import HPTBW.ArcMain

/-! Analytic division in amplitude. The input limits in this lemma are
pointwise in depth. Joint analyticity is a separate, essential hypothesis. -/
noncomputable section
namespace HPTBW.Degenerate
open Filter Topology
set_option maxHeartbeats 1000000
abbrev Pair := ℝ × ℝ

theorem divide {a : ℝ} {b : ℝ → ℝ} {F : Pair → ℝ} {n : ℕ}
    (hF : AnalyticAt ℝ F (0,a))
    (h : ∀ᶠ x in 𝓝 a, Tendsto (fun e : ℝ => F (e,x) / e^n) (𝓝[≠] 0) (𝓝 (b x))) :
    ∃ G : Pair → ℝ, AnalyticAt ℝ G (0,a) ∧
      (∀ᶠ u in 𝓝 ((0:ℝ),a), F u = u.1^n * G u) ∧
      ∀ᶠ x in 𝓝 a, G (0,x) = b x := by
  have hs (H : Pair → ℝ) (hH : AnalyticAt ℝ H (0,a)) :
      ∀ᶠ x in 𝓝 a, Tendsto (fun e : ℝ => H (e,x)) (𝓝[≠] 0) (𝓝 (H (0,x))) := by
    have ht : Tendsto (fun x => ((0:ℝ),x)) (𝓝 a) (𝓝 (0,a)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually hH.eventually_analyticAt] with x hx
    exact hx.continuousAt.tendsto.comp
      ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)
  induction n generalizing F with
  | zero =>
    refine ⟨F,hF,by simp,?_⟩
    filter_upwards [hs F hF,h] with x ht hx
    exact tendsto_nhds_unique ht (by simpa using hx)
  | succ n ih =>
    have hz : ∀ᶠ x in 𝓝 a, F (0,x) = 0 := by
      filter_upwards [hs F hF,h] with x ht hx
      have he : Tendsto (fun e : ℝ => e^(n+1)) (𝓝[≠] 0) (𝓝 0) := by
        simpa using (show Tendsto (fun e : ℝ => e) (𝓝[≠] 0) (𝓝 0) from
          tendsto_id.mono_left nhdsWithin_le_nhds).pow (n+1)
      have hu := hx.mul he
      rw [mul_zero] at hu
      apply tendsto_nhds_unique ht
      apply hu.congr'
      filter_upwards [eventually_mem_nhdsWithin] with e hn
      exact div_mul_cancel₀ _ (pow_ne_zero _ (show e ≠ 0 from hn))
    obtain ⟨H,hH,hq⟩ := General.local_quotient hF
    have he : ∀ᶠ u in 𝓝 ((0:ℝ),a), F u = u.1 * H u := by
      filter_upwards [hq,(continuousAt_snd (p := ((0:ℝ),a))).tendsto.eventually hz] with u hu hx
      simpa only [hx,sub_zero,smul_eq_mul] using hu.symm
    have hline : ∀ᶠ x in 𝓝 a, ∀ᶠ e in 𝓝 (0:ℝ), F (e,x) = e * H (e,x) := by
      rw [nhds_prod_eq] at he
      obtain ⟨s,hs,t,ht,hst⟩ := Filter.mem_prod_iff.mp he
      filter_upwards [ht] with x hx
      filter_upwards [hs] with e he
      exact hst (show (e,x) ∈ s ×ˢ t from ⟨he,hx⟩)
    obtain ⟨G,hG,hg,hb⟩ := ih hH (by
      filter_upwards [hline,h] with x hx ht
      apply ht.congr'
      filter_upwards [hx.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with e he hn
      have hne : e ≠ 0 := hn
      rw [he,pow_succ]
      field_simp)
    refine ⟨G,hG,?_,hb⟩
    filter_upwards [he,hg] with u hu hv
    rw [hu,hv,pow_succ]
    ring

def remainder (f : ℝ → ℝ) (e : ℝ) :=
  (dslope (dslope f 0) 0 e + dslope (dslope f 0) 0 (-e))/2

theorem quadratic {f : ℝ → ℝ} (ha : AnalyticAt ℝ f 0)
    (he : ∀ᶠ e in 𝓝[≠] (0:ℝ), f (-e) = f e) :
    AnalyticAt ℝ (remainder f) 0 ∧
    ∀ᶠ e in 𝓝 (0:ℝ), f e = f 0 + e^2 * remainder f e := by
  have hd := (ha.dslope 0).dslope 0
  refine ⟨(hd.add (hd.comp_of_eq (f := fun e : ℝ => -e) analyticAt_id.neg
    (by simp))).div analyticAt_const (by norm_num),?_⟩
  have h (e : ℝ) : f e = f 0 + e * (dslope f 0 0 + e * dslope (dslope f 0) 0 e) := by
    have h₁ := sub_smul_dslope f 0 e
    have h₂ := sub_smul_dslope (dslope f 0) 0 e
    simp only [sub_zero,smul_eq_mul] at h₁ h₂
    rw [h₂,add_sub_cancel,h₁,add_sub_cancel]
  filter_upwards [eventually_nhdsWithin_iff.mp he] with e heq
  by_cases hn : e = 0
  · simp [hn]
  unfold remainder
  linear_combination (h e + h (-e) - heq hn) / 2

theorem two_more {f : ℝ → ℝ} {p : ℕ} (hf : AnalyticAt ℝ f 0)
    (hl : Tendsto (fun e => f e / e^p) (𝓝[≠] 0) (𝓝 0))
    (hp : ∀ᶠ e in 𝓝 (0:ℝ), f (-e) = (-1:ℝ)^p * f e) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ (∀ e, g (-e) = g e) ∧
      (∀ᶠ e in 𝓝 (0:ℝ), f e = e^(p+2) * g e) ∧
      Tendsto (fun e => f e / e^(p+2)) (𝓝[≠] 0) (𝓝 (g 0)) := by
  obtain ⟨G,hG,he,hb⟩ := divide (F := fun u => f u.1) (n:=p) (a:=0) (b:=fun _ => 0)
    (hf.comp (f:=Prod.fst) ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _))
    (Eventually.of_forall fun _ => hl)
  let H := fun e : ℝ => G (e,0)
  have ha : AnalyticAt ℝ H 0 := hG.comp (f:=fun e => (e,0)) (analyticAt_id.prod analyticAt_const)
  have h0 : H 0 = 0 := hb.self_of_nhds
  have hd : ∀ᶠ e in 𝓝 (0:ℝ), f e = e^p * H e :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually he
  have ht : Tendsto (fun e : ℝ => -e) (𝓝 0) (𝓝 0) := by simpa using
    (tendsto_id (α := ℝ) (x := 𝓝 0)).neg
  obtain ⟨hr,hr'⟩ := quadratic ha (by
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [hp,hd,ht.eventually hd] with e h he hn hne
    change e ≠ 0 at hne
    rw [hn,he,show (-e)^p = (-1:ℝ)^p * e^p by rw [neg_eq_neg_one_mul,mul_pow],← mul_assoc] at h
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hne)) h)
  have hq : ∀ᶠ e in 𝓝 (0:ℝ), f e = e^(p+2) * remainder H e := by
    filter_upwards [hd,hr'] with e he hu
    rw [he,hu,h0,zero_add,pow_add,mul_assoc]
  refine ⟨_,hr,fun e => by simp [remainder,add_comm],hq,?_⟩
  apply (hr.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [hq.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with e he hn
  have hne : e ≠ 0 := hn
  rw [he]
  field_simp

end HPTBW.Degenerate
