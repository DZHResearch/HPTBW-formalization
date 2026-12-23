import HPTBW.Implicit
import HPTBW.Resonance
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.DSlope

/-! The real-analytic version of analyticRoot_slice, at an arbitrary depth.
The first variable is preserved when inverting the joint map. -/
noncomputable section
open Filter Topology
namespace HPTBW.General

theorem analyticRoot_slice (f : ℝ × ℝ → ℝ) (θ z b : ℝ) (hb : b ≠ 0) (h0 : f (θ,z) = 0)
    (ha : AnalyticAt ℝ f (θ,z)) (hs : HasDerivAt (fun w => f (θ,w)) b z) :
    ∃ r : ℝ → ℝ, AnalyticAt ℝ r θ ∧ r θ = z ∧
      (∀ᶠ e in 𝓝 θ, f (e,r e) = 0) ∧
      ∀ᶠ p in 𝓝 (θ,z), f p = 0 → p.2 = r p.1 := by
  let D := fderiv ℝ f (θ,z)
  have hD : HasStrictFDerivAt f D (θ,z) := ha.hasStrictFDerivAt
  let p := ContinuousLinearMap.fst ℝ ℝ ℝ
  let q := ContinuousLinearMap.snd ℝ ℝ ℝ
  let a := D (1,0)
  have hi : HasDerivAt (fun w : ℝ => (θ,w)) (0,1) z :=
    (hasDerivAt_const z θ).prodMk (hasDerivAt_id z)
  have h₂ : D (0,1) = b := (hD.hasFDerivAt.comp_hasDerivAt z hi).unique hs
  have heq : D = a • p + b • q := by
    apply ContinuousLinearMap.ext
    intro x
    change D x = D (1,0) * x.1 + b * x.2
    calc
      D x = D (x.1 • ((1,0) : ℝ × ℝ) + x.2 • ((0,1) : ℝ × ℝ)) := by simp
      _ = _ := by rw [map_add, map_smul, map_smul, h₂, smul_eq_mul, smul_eq_mul,
        mul_comm x.1, mul_comm x.2]
  let A := p.prod (a • p + b • q)
  let B := p.prod (b⁻¹ • (q - a • p))
  have hl : Function.LeftInverse B A := by
    intro x
    refine Prod.ext rfl ?_
    change b⁻¹ * (a * x.1 + b * x.2 - a * x.1) = x.2
    rw [add_sub_cancel_left, inv_mul_cancel_left₀ hb]
  have hr : Function.RightInverse B A := by
    intro x
    refine Prod.ext rfl ?_
    change a * x.1 + b * (b⁻¹ * (x.2 - a * x.1)) = x.2
    rw [mul_inv_cancel_left₀ hb, add_sub_cancel]
  let L := ContinuousLinearEquiv.equivOfInverse A B hl hr
  let F : ℝ × ℝ → ℝ × ℝ := fun x => (x.1, f x)
  have hF : HasStrictFDerivAt F (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (θ,z) := by
    rw [heq] at hD
    exact hasStrictFDerivAt_fst.prodMk hD
  have hF0 : F (θ,z) = (θ,0) := Prod.ext rfl h0
  let J := hF.toOpenPartialHomeomorph F
  have hA : AnalyticAt ℝ F (θ,z) := (p.analyticAt _).prod ha
  have hinv : AnalyticAt ℝ J.symm (F (θ,z)) := by
    obtain ⟨s,hs'⟩ := hA
    have hd := hs'.hasFDerivAt.unique hF.hasFDerivAt
    apply (J.hasFPowerSeriesAt_symm (i := L) hF.mem_toOpenPartialHomeomorph_source hs' _).analyticAt
    exact (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) (ℝ × ℝ)).eq_symm_apply.mpr hd
  rw [hF0] at hinv
  let r := fun e : ℝ => (J.symm (e,0)).2
  have ht : AnalyticAt ℝ (fun e : ℝ => (e,(0:ℝ))) θ := analyticAt_id.prod analyticAt_const
  have hj : AnalyticAt ℝ (fun e : ℝ => J.symm (e,0)) θ :=
    hinv.comp (f := fun e : ℝ => (e,(0:ℝ))) ht
  have hr' : AnalyticAt ℝ r θ := (q.analyticAt _).comp hj
  have hg : J.symm (θ,0) = (θ,z) := hF0 ▸ hF.localInverse_apply_image
  refine ⟨r,hr',congrArg Prod.snd hg,?_,?_⟩
  · have hright : ∀ᶠ y in 𝓝 ((θ,0) : ℝ × ℝ), F (J.symm y) = y :=
      hF0 ▸ hF.eventually_right_inverse
    filter_upwards [ht.continuousAt.tendsto.eventually hright] with e he
    have h₁ : (J.symm (e,0)).1 = e := congrArg Prod.fst he
    have h₂' : f (J.symm (e,0)) = 0 := congrArg Prod.snd he
    exact (congrArg f (Prod.ext h₁.symm rfl : (e,r e) = J.symm (e,0))).trans h₂'
  · have hleft : ∀ᶠ x in 𝓝 (θ,z), J.symm (F x) = x := hF.eventually_left_inverse
    filter_upwards [hleft] with x hx he
    rw [show F x = (x.1,0) from Prod.ext rfl he] at hx
    exact congrArg Prod.snd hx.symm

theorem sqrt_analytic {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  let F := fun t : ℝ × ℝ => t.2^2-t.1
  have hf : AnalyticAt ℝ F (x,Real.sqrt x) :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).pow 2).sub
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _)
  have hd : HasDerivAt (fun y : ℝ => F (x,y)) (2*Real.sqrt x) (Real.sqrt x) := by
    simpa [F] using (((hasDerivAt_id' (Real.sqrt x)).pow 2).sub_const x)
  obtain ⟨r,hr,h0,he,_⟩ := analyticRoot_slice F x (Real.sqrt x) (2*Real.sqrt x)
    (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hx).ne')
    (sub_eq_zero.mpr (Real.sq_sqrt hx.le)) hf hd
  apply hr.congr
  filter_upwards [he, hr.continuousAt.eventually (lt_mem_nhds
    (show 0 < r x by rw [h0]; exact Real.sqrt_pos.mpr hx))] with y hy h
  have hsq : r y ^ 2 = y := sub_eq_zero.mp hy
  exact (Real.sqrt_sq h.le).symm.trans (congrArg Real.sqrt hsq)

theorem tanh_analytic (x : ℝ) : AnalyticAt ℝ Real.tanh x := by
  have h : AnalyticAt ℝ (fun t : ℝ => Real.exp (-t)) x :=
    analyticAt_id.neg.rexp'
  have hs : AnalyticAt ℝ Real.sinh x := by
    rw [show Real.sinh = fun t => (Real.exp t - Real.exp (-t)) / 2 from funext Real.sinh_eq]
    exact (analyticAt_rexp.sub h).div analyticAt_const (by norm_num)
  have hc : AnalyticAt ℝ Real.cosh x := by
    rw [show Real.cosh = fun t => (Real.exp t + Real.exp (-t)) / 2 from funext Real.cosh_eq]
    exact (analyticAt_rexp.add h).div analyticAt_const (by norm_num)
  rw [show Real.tanh = fun t => Real.sinh t / Real.cosh t from funext Real.tanh_eq_sinh_div_cosh]
  exact hs.div hc (Real.cosh_pos x).ne'

end HPTBW.General
