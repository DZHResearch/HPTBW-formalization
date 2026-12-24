import HPTBW.Analyticity.Eigenpairs.A1Graph

/-! Normalization (27) is imposed after lifting, on the surface component. -/
noncomputable section
open Filter Topology
namespace HPTBW.A1
open Island Paper Physical
set_option maxHeartbeats 1500000

def mode (α : ℝ) (S : Physical.Family) (e μ : ℝ) (lam : ℂ) (w : Fn × Fn) : Prop :=
  cf w.1 (-2) = 1 ∧ Domain w.1 ∧ Domain w.2 ∧
  Bloch α μ (var₁ (S.c e) (S.η e) (S.u e) w.1 w.2) (lam • emb w.1) ∧
  Bloch α μ (var₂ (S.c e) (S.u e) w.2) (lam • emb w.2 + Complex.I • disp α μ (emb w.1))

/-- One analytic eigenpair. The initial velocity coefficients in emit include c₀. -/
def DataBranch (α x : ℝ) (t : ℝ → ℝ) (Λ : ℝ → ℂ) : Prop :=
  AnalyticAt ℝ Λ 0 ∧ Λ 0 = freq α x ∧
  ∃ (w : ℝ → Fn × Fn) (u : ℝ → X) (γ : ℂ),
    AnalyticAt ℝ w 0 ∧ AnalyticAt ℝ u 0 ∧ γ ≠ 0 ∧
    u 0 = V α x (1,γ) ∧
    (∀ e, pair (w e).1 (w e).2 = emit α (u e)) ∧
    ∀ S, Physical.Stokes α S → ∀ᶠ e in 𝓝 (0:ℝ),
      Zone (-x+t e*e^2) ∧ mode α S e (-x+t e*e^2) (Λ e) (w e)

variable {α x : ℝ} {T : Paper.Stokes} {t : ℝ → ℝ} {z : ℝ → ℂ}

theorem matchAll (ha : 0 < α) (hT : Paper.Branch α T) {S : Physical.Family}
    (hs : Physical.Stokes α S) : ∀ᶠ e in 𝓝 (0:ℝ), Match S T e := by
  obtain ⟨U,hU,hm⟩ := (branch_equivalence ha S).mp hs
  filter_upwards [hm,eventually_nhdsWithin_iff.mp (local_unique ha hU hT)] with e he hh
  have eq : U.η e = T.η e ∧ U.u e = T.u e ∧ U.c e = T.c e := by
    by_cases hz : e = 0
    · subst e
      exact ⟨hU.profiles_zero.1.trans hT.profiles_zero.1.symm,
        hU.profiles_zero.2.trans hT.profiles_zero.2.symm,hU.1.trans hT.1.symm⟩
    exact hh hz
  unfold Match at he ⊢
  rw [eq.1,eq.2.1,eq.2.2] at he
  exact he

theorem toMode {e μ : ℝ} {lam : ℂ} {S : Physical.Family} (ha : 0 < α) (hm : Match S T e)
    {u : X} (hn : readN u = 1) (he : linearized α T e μ (emit α u) = lam • emit α u) :
    mode α S e μ lam (synthW α u) := by
  have hw := pair_synthW α u
  obtain ⟨h,r⟩ := (pair_H1 _ _).mp (hw.symm ▸ emit_H1 ha u :
    Paper.H1 (pair (synthW α u).1 (synthW α u).2))
  refine ⟨(congrArg Prod.fst (congrFun hw (-2))).trans ((readN_apply u).symm.trans hn),h,r,?_⟩
  rw [hm.1,pair_iff α ha T e μ lam _ _ hm.2.1 hm.2.2 _ _ h r,hw]
  exact he

theorem localAnalytic (α x : ℝ) (hz : AnalyticAt ℝ z 0) :
    AnalyticAt ℝ (fun e => localPoint α x e (z e)) 0 :=
  analyticAt_const.add (((Complex.ofRealCLM.analyticAt _).fun_pow 2).mul
    ((analyticAt_const (v := -Complex.I * (scale α:ℂ))).mul hz))

namespace Chart
variable (C : Chart α x T)

theorem dataBranch (ha : 0 < α) (hT : Paper.Branch α T)
    (hn : 0 < physicalN α x) (hm : physicalM α x < 0)
    (ht : AnalyticAt ℝ t 0) (hz : AnalyticAt ℝ z 0)
    (h : ∀ᶠ e in 𝓝 (0:ℝ), (z e - (middle C.A (e,t e):ℂ))^2 = -(gap C.A (e,t e):ℂ)) :
    DataBranch α x t (fun e => localPoint α x e (z e)) := by
  let v := fun e => vec (C.A (path t e)) (z e)
  let b := fun e => C.raw (path t e) (z e)
  have hb : AnalyticAt ℝ b 0 := C.raw_analytic ht hz
  have hv : b 0 = V α x (v 0) := by simp only [b,raw,v,path_zero,C.B_zero]
  have h₁ : (v 0).1 ≠ 0 := by
    change (C.A (path t 0) Blocks.e₂).1 ≠ 0
    rw [path_zero,(C.off _).1]
    exact Complex.ofReal_ne_zero.mpr hn.ne'
  have h₂ : (C.A (path t 0) Blocks.e₁).2 ≠ 0 := by
    rw [path_zero,(C.off _).2]
    exact Complex.ofReal_ne_zero.mpr hm.ne
  have hroot := C.complexRoot hn ht hz h
  have hγ : (v 0).2 ≠ 0 := vec_snd h₁ h₂ hroot.self_of_nhds
  have h0 : readN (b 0) = (v 0).1 := by
    rw [readN_apply,hv]
    simpa using congrArg Prod.fst (unpack_V α x (v 0) (-2))
  have hne : readN (b 0) ≠ 0 := h0.symm ▸ h₁
  have hr : AnalyticAt ℝ (fun e => readN (b e)) 0 :=
    ((readN.restrictScalars ℝ).analyticAt _).comp hb
  let u := fun e => (readN (b e))⁻¹ • b e
  have hu : AnalyticAt ℝ u 0 := (hr.inv hne).smul hb
  let w := fun e => synthW α (u e)
  have hw : AnalyticAt ℝ w 0 := (((synthW α).restrictScalars ℝ).analyticAt _).comp hu
  refine ⟨localAnalytic _ _ hz, by simp [localPoint],w,u,(v 0).1⁻¹ * (v 0).2,
    hw,hu,mul_ne_zero (inv_ne_zero h₁) hγ,?_,fun _ => pair_synthW _ _,?_⟩
  · unfold u
    rw [h0,hv,← map_smul]
    congr 1
    exact Prod.ext (inv_mul_cancel₀ h₁) rfl
  intro S hs
  have tp : Tendsto (fun e => (e,t e)) (𝓝 0) (𝓝 (0,t 0)) :=
    tendsto_id.prodMk_nhds ht.continuousAt
  have tq : Tendsto (fun e => Island.Family.atScale (path t e)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous Island.Family.atScale := by unfold Island.Family.atScale; fun_prop
    simpa [path_zero,Island.Family.atScale,Function.comp_def] using!
      (hc.continuousAt.comp (path_analytic ht).continuousAt).tendsto
  filter_upwards [matchAll ha hT hs, tp.eventually (C.ok (t 0)),tq.eventually C.fix,
    hr.continuousAt.eventually_ne hne,hroot] with e hS hp hg hn' he
  refine ⟨hp.1,toMode ha hS ?_ ?_⟩
  · simp only [u,map_smul,smul_eq_mul,inv_mul_cancel₀ hn']
  let a := (readN (b e))⁻¹
  have hv' : C.A (path t e) (a • v e) = z e • (a • v e) := by
    rw [map_smul,show C.A (path t e) (v e) = z e • v e from vec_eq _ _ he,smul_comm]
  have hl := C.lift (e,t e) (z e) (a • v e) hg hv' hp
  dsimp only at hl
  rw [map_smul] at hl
  exact hl

end Chart
end HPTBW.A1
