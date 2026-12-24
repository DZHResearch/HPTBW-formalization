import HPTBW.HigherOrder.Isola.ArcDivision
import HPTBW.HigherOrder.Isola.ArcBand

/-! The analytic divided difference of the two roots recovers the Floquet
coordinate even at a double root. -/
noncomputable section
namespace HPTBW.Arc
open Filter Topology Set Morse Center
set_option maxHeartbeats 1400000
abbrev Four := ℂ × X

theorem divided {f : X → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ G : Four → ℂ, AnalyticAt ℂ G 0 ∧
      (∀ᶠ w in 𝓝 (0:Four), w.1 * G w = f (w.1+w.2.1,w.2.2) - f w.2) ∧
      ∀ᶠ x in 𝓝 (0:X), G (0,x) = dz f x := by
  have ht : AnalyticAt ℂ (fun w : Four => (w.1+w.2.1,w.2.2)) 0 :=
    (analyticAt_fst.add (analyticAt_fst.comp analyticAt_snd)).prod
      (analyticAt_snd.comp analyticAt_snd)
  obtain ⟨G,hG,hh⟩ := Division.local_quotient (z := (0:X))
    (hf.comp_of_eq ht (by simp))
  have he : ∀ᶠ w in 𝓝 (0:Four), w.1 * G w = f (w.1+w.2.1,w.2.2) - f w.2 := by
    simpa only [Function.comp_def,zero_add,Prod.mk.eta,smul_eq_mul] using! hh
  refine ⟨G,hG,he,?_⟩
  have ht0 : Tendsto (fun x : X => ((0:ℂ),x)) (𝓝 0) (𝓝 (0:Four)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hf.eventually_analyticAt,ht0.eventually hG.eventually_analyticAt,
    ht0.eventually he.eventually_nhds] with x ha hb hc
  have hg : AnalyticAt ℂ (fun t : ℂ => G (t,x)) 0 :=
    hb.comp (f := fun t => (t,x)) (analyticAt_id.prod analyticAt_const)
  have hd := (hasDerivAt_id' (0:ℂ)).mul hg.differentiableAt.hasDerivAt
  have hz : HasDerivAt (fun t : ℂ => t+x.1) 1 0 := (hasDerivAt_id' _).add_const _
  have ha' : HasDerivAt (fun z => f (z,x.2)) (dz f x) (0+x.1) := by
    rw [zero_add]; exact dz_slice ha
  have hr : HasDerivAt (fun t : ℂ => t * G (t,x)) (dz f x * 1) 0 := by
    apply ((ha'.comp 0 hz).sub_const (f x)).congr_of_eventuallyEq
    exact (tendsto_id.prodMk_nhds (tendsto_const_nhds (x := x))).eventually hc
  simpa using hd.unique hr

theorem unique {G : Four → ℂ} (ha : AnalyticAt ℂ G 0)
    (h : fderiv ℂ G 0 (0,0,0,1) ≠ 0) :
    ∀ᶠ w in 𝓝 (0:Four × Four), w.1.1 = w.2.1 → w.1.2.1 = w.2.2.1 →
      w.1.2.2.1 = w.2.2.2.1 → G w.1 = G w.2 → w.1.2.2.2 = w.2.2.2.2 := by
  have hn := norm_pos_iff.mpr h
  filter_upwards [ha.hasStrictFDerivAt.isLittleO.def (half_pos hn)] with w he
  intro h₁ h₂ h₃ hg
  have hw : w.1-w.2 = (w.1.2.2.2-w.2.2.2.2) • ((0,0,0,1):Four) := by
    ext <;> simp [h₁,h₂,h₃]
  have hu : ‖((0,0,0,1):Four)‖ = 1 := by norm_num [Prod.norm_def]
  rw [hg,sub_self,zero_sub,norm_neg,hw,map_smul,norm_smul,norm_smul,hu] at he
  by_contra hh
  nlinarith [mul_pos hn (norm_pos_iff.mpr (sub_ne_zero.mpr hh))]

theorem direction {G : Four → ℂ} {f : X → ℂ}
    (ha : AnalyticAt ℂ G 0) (hf : AnalyticAt ℂ f 0)
    (hd : ∀ᶠ x in 𝓝 (0:X), G (0,x) = dz f x) :
    fderiv ℂ G 0 (0,0,0,1) = dy (dz f) := by
  have ht : HasDerivAt (fun t : ℂ => ((0:ℂ),(0:ℂ),t)) (0,0,1) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  have hs := (hasDerivAt_const (0:ℂ) (0:ℂ)).prodMk ht
  exact (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hs).unique
    ((Joint.slice_y (dz_analytic hf)).congr_of_eventuallyEq (ht.continuousAt.eventually hd))

variable {A D C : Entry} {a d v w : ℝ}
private theorem diff {u : X} (ha : AnalyticAt ℂ A u) (hd : AnalyticAt ℂ D u)
    (hc : AnalyticAt ℂ C u) :
    dz (det A D C) u = dz A u * D u + A u * dz D u - 2*C u*dz C u := by
  obtain ⟨z,p⟩ := u
  have h := (dz_slice ((ha.mul hd).sub (hc.pow 2))).unique
    (((dz_slice ha).mul (dz_slice hd)).sub ((dz_slice hc).pow 2))
  simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using! h


theorem mixed (s : Crossing A D C a d v w) (hvw : 0 < v+w) :
    dy (dz (det A D C)) ≠ 0 := by
  have ht : Tendsto (fun z : ℂ => ((0:ℂ),(0:ℂ),z)) (𝓝 0) (𝓝 (0:X)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  have he : (fun z : ℂ => dz (det A D C) (0,0,z)) =ᶠ[𝓝 0] fun z =>
      dz A (0,0,z)*D (0,0,z) + A (0,0,z)*dz D (0,0,z) - 2*C (0,0,z)*dz C (0,0,z) := by
    filter_upwards [ht.eventually s.hA.eventually_analyticAt,ht.eventually s.hD.eventually_analyticAt,
      ht.eventually s.hC.eventually_analyticAt] with z ha hd hc
    exact diff ha hd hc
  have h := (((Joint.slice_y (dz_analytic s.hA)).mul (Joint.slice_y s.hD)).add
    ((Joint.slice_y s.hA).mul (Joint.slice_y (dz_analytic s.hD)))).sub
    (((Joint.slice_y s.hC).const_mul 2).mul (Joint.slice_y (dz_analytic s.hC)))
  have hi := (Joint.slice_y (dz_analytic s.analytic_det)).unique (h.congr_of_eventuallyEq he)
  change dy (dz (det A D C)) = dy (dz A) * D 0 + dz A 0 * dy D +
    (dy A * dz D 0 + A 0 * dy (dz D)) -
      (2*dy C * dz C 0 + 2*C 0 * dy (dz C)) at hi
  have hw : dy (dz (det A D C)) = ((-(a*d)*(v+w):ℝ):ℂ) := by
    rw [hi,s.A0,s.D0,s.C0,s.Ay,s.Dy,s.Cy,s.Az,s.Dz,s.Cz]
    push_cast
    ring
  rw [hw]
  exact Complex.ofReal_ne_zero.mpr (mul_pos (neg_pos.mpr s.sign) hvw).ne'

end HPTBW.Arc
