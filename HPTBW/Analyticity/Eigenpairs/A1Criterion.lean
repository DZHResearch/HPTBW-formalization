import HPTBW.Analyticity.Eigenpairs.A1Lift
import HPTBW.Analyticity.Eigenpairs.A1Roots

/-! Exact local spectrum and obstruction at a change of sign. -/
noncomputable section
open Filter Topology
namespace HPTBW.A1
open Island Paper Physical
set_option maxHeartbeats 1200000

variable {α x : ℝ} {T : Paper.Stokes} {t : ℝ → ℝ}

def StableSign (d : ℝ → ℝ) :=
  (∀ᶠ e in 𝓝 (0:ℝ), 0 ≤ d e) ∨ (∀ᶠ e in 𝓝 (0:ℝ), d e ≤ 0)

def SpectralCurve (α x : ℝ) (t : ℝ → ℝ) : Prop :=
  ∃ (S : Physical.Family) (Λ : ℝ → ℂ), Physical.Stokes α S ∧
    AnalyticAt ℝ Λ 0 ∧ Λ 0 = freq α x ∧
    ∀ᶠ e in 𝓝[≠] (0:ℝ), Physical.Eigen α (S.c e) (S.η e) (S.u e) (-x+t e*e^2) (Λ e)

theorem DataBranch.eigen {Λ : ℝ → ℂ} (h : DataBranch α x t Λ) (ha : 0 < α)
    (S : Physical.Family) (hs : Physical.Stokes α S) :
    ∀ᶠ e in 𝓝 (0:ℝ), Physical.Eigen α (S.c e) (S.η e) (S.u e) (-x+t e*e^2) (Λ e) := by
  obtain ⟨_,_,w,_,_,_,_,_,_,_,hw⟩ := h
  filter_upwards [hw S hs] with e he
  obtain ⟨hn,hh,hr,hb⟩ := he.2
  apply (tangent_eigen_iff ha _ _ _ _ _).mpr
  refine ⟨_,_,hh,hr,Or.inl ?_,hb⟩
  intro hz
  rw [hz,cf_eq,map_zero,map_zero] at hn
  exact zero_ne_one hn

theorem loc_re (α x e : ℝ) (z : ℂ) :
    (localPoint α x e z).re = (e^2 * scale α) * z.im := by
  unfold localPoint
  simp only [← Complex.ofReal_pow]
  simp [freq,shift,-Complex.ofReal_pow]
  ring

theorem sign_of_eq {m d : ℝ} {z : ℂ} (h : (z-(m:ℂ))^2 = -(d:ℂ)) :
    (z.im = 0 → d ≤ 0) ∧ (z.im ≠ 0 → 0 ≤ d) := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [pow_two] at hr hi
  constructor
  · intro hz
    rw [hz] at hr
    nlinarith [sq_nonneg (z.re-m)]
  · intro hz
    have hm : (z.re-m)*z.im = 0 := by linarith
    rw [(mul_eq_zero.mp hm).resolve_right hz] at hr
    nlinarith [sq_nonneg z.im]

theorem rescale {e r : ℝ} {lam : ℂ} (ha : 0 < α) (he : e ≠ 0)
    (h : ‖lam - freq α x‖ < scale α * r) :
    ∃ z : ℂ, lam = localPoint α x e z ∧ ‖(e:ℂ)^2*z‖ < r := by
  have hp := scale_pos ha
  let b := -Complex.I * (scale α:ℂ)
  have hb : b ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hp.ne')
  let z := (lam - freq α x) / ((e:ℂ)^2*b)
  have hq := mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr he)) hb
  have hv : lam - freq α x = (e:ℂ)^2*b*z := (mul_div_cancel₀ _ hq).symm
  refine ⟨z,?_,?_⟩
  · change lam = freq α x + (e:ℂ)^2*(b*z)
    rw [← mul_assoc,← hv,add_sub_cancel]
  rw [hv,mul_comm _ b,mul_assoc,norm_mul,show ‖b‖ = scale α by
    simp [b,abs_of_pos hp]] at h
  exact lt_of_mul_lt_mul_left h hp.le

namespace Chart
variable (C : Chart α x T)

theorem spectrum (ha : 0 < α) (hT : Paper.Branch α T) (hn : 0 < physicalN α x)
    (ht : AnalyticAt ℝ t 0) {S : Physical.Family} (hs : Physical.Stokes α S) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ lam : ℂ, ‖lam - freq α x‖ < scale α * C.r →
      Physical.Eigen α (S.c e) (S.η e) (S.u e) (-x+t e*e^2) lam →
      ∃ z : ℂ, lam = localPoint α x e z ∧
        (z-(middle C.A (e,t e):ℂ))^2 = -(gap C.A (e,t e):ℂ) := by
  have tp : Tendsto (fun e => (e,t e)) (𝓝 0) (𝓝 (0,t 0)) :=
    tendsto_id.prodMk_nhds ht.continuousAt
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [matchAll ha hT hs,tp.eventually (local_spec C.red hn (t 0))] with e hS h he lam hl hE
  obtain ⟨z,rfl,hb⟩ := rescale ha he hl
  exact ⟨z,rfl,((h he).2 z).mp ⟨(spectrum_iff ha hS _ _).mp hE,hb⟩⟩

/-- Necessity uses only an analytic eigenvalue of the original problem.
No analytic eigenvector or a priori scaling is assumed. -/
theorem necessary (ha : 0 < α) (hT : Paper.Branch α T) (hn : 0 < physicalN α x)
    (ht : AnalyticAt ℝ t 0) (h : SpectralCurve α x t) :
    StableSign (fun e => gap C.A (e,t e)) := by
  obtain ⟨S,Λ,hs,hΛ,h0,he⟩ := h
  let d := fun e => gap C.A (e,t e)
  have hd : ContinuousAt d 0 :=
    (realAnalytic (analyticTrace (C.red.hol (t 0))).2).continuousAt.comp_of_eq
      (continuousAt_id.prodMk ht.continuousAt) rfl
  have hb : ∀ᶠ e in 𝓝 (0:ℝ), ‖Λ e - freq α x‖ < scale α * C.r :=
    (hΛ.continuousAt.sub continuousAt_const).norm.eventually
      (gt_mem_nhds (by simpa [h0] using mul_pos (scale_pos ha) C.red.rad))
  have H : ∀ᶠ e in 𝓝[≠] (0:ℝ), ((Λ e).re = 0 → d e ≤ 0) ∧ ((Λ e).re ≠ 0 → 0 ≤ d e) := by
    filter_upwards [C.spectrum ha hT hn ht hs,he,hb.filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin] with e hu hv hw he'
    obtain ⟨z,hz,hz'⟩ := hu _ hw hv
    have hp := mul_pos (sq_pos_of_ne_zero (show e ≠ 0 from he')) (scale_pos ha)
    rw [hz,loc_re]
    have hiff : e^2 * scale α * z.im = 0 ↔ z.im = 0 := mul_eq_zero.trans (or_iff_right hp.ne')
    simp only [ne_eq,hiff]
    exact sign_of_eq hz'
  have hc : AnalyticAt ℝ (fun e => (Λ e).re) 0 := (Complex.reCLM.analyticAt _).comp hΛ
  rcases hc.eventually_eq_zero_or_eventually_ne_zero with h|h
  · right
    have hh : ∀ᶠ e in 𝓝[≠] (0:ℝ), d e ≤ 0 :=
      (H.and (h.filter_mono nhdsWithin_le_nhds)).mono fun _ a => a.1.1 a.2
    filter_upwards [eventually_nhdsWithin_iff.mp hh] with e he'
    by_cases hz : e = 0
    · subst e
      exact le_of_tendsto (hd.tendsto.mono_left nhdsWithin_le_nhds) hh
    exact he' hz
  · left
    have hh : ∀ᶠ e in 𝓝[≠] (0:ℝ), 0 ≤ d e := (H.and h).mono fun _ a => a.1.2 a.2
    filter_upwards [eventually_nhdsWithin_iff.mp hh] with e he'
    by_cases hz : e = 0
    · subst e
      exact ge_of_tendsto (hd.tendsto.mono_left nhdsWithin_le_nhds) hh
    exact he' hz

end Chart
end HPTBW.A1
