import HPTBW.Instability.Isola.P2Statement

/-!
# Geometry and slopes of the two-mode branches

See `order` and `slope`.
-/

noncomputable section
open Filter Topology Set
namespace HPTBW.Island
abbrev Plane := ℝ × ℝ
abbrev Field2 := Plane → ℝ
def sectionAt (f : Field2) (e t : ℝ) := f (e,t)

theorem tube {a b : ℝ} {P : Plane → Prop}
    (h : ∀ t ∈ Icc a b, ∀ᶠ p in 𝓝 ((0:ℝ),t), P p) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ t ∈ Icc a b, P (e,t) := by
  have hm : {p | P p} ∈ 𝓝 (0:ℝ) ×ˢ 𝓝ˢ (Icc a b) := by
    apply isCompact_Icc.mem_prod_nhdsSet_of_forall
    intro t ht
    rw [← nhds_prod_eq]
    exact h t ht
  obtain ⟨u,hu,v,hv,he⟩ := Filter.mem_prod_iff.mp hm
  filter_upwards [hu] with e he'
  exact fun t ht => he (show (e,t) ∈ u ×ˢ v from ⟨he',subset_of_mem_nhdsSet hv ht⟩)

theorem slice_deriv {f : Field2} {t : ℝ} (h : AnalyticAt ℝ f (0,t)) :
    ContinuousAt (fun p : Plane => deriv (sectionAt f p.1) p.2) (0,t) := by
  have hc := (((ContinuousLinearMap.apply ℝ ℝ ((0,1):Plane)).analyticAt _).comp h.fderiv)
  apply hc.continuousAt.congr
  filter_upwards [h.eventually_analyticAt] with p hp
  have hd : HasDerivAt (fun r : ℝ => (p.1,r)) (0,1) p.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  exact (hp.differentiableAt.hasFDerivAt.comp_hasDerivAt _ hd).deriv.symm

theorem slice_cont {f : Field2} {a b : ℝ}
    (h : ∀ t, AnalyticAt ℝ f (0,t)) :
    ∀ᶠ e in 𝓝 (0:ℝ), ContinuousOn (sectionAt f e) (Icc a b) := by
  have ht := tube (a := a) (b := b) (P := fun p => ContinuousAt f p)
    (fun t _ => (h t).eventually_continuousAt)
  filter_upwards [ht] with e he t ht'
  exact ((he t ht').comp (f := fun r => (e,r)) (by fun_prop)).continuousWithinAt

theorem anti {f : Field2} {a b : ℝ}
    (h : ∀ t, AnalyticAt ℝ f (0,t))
    (hd : ∀ t ∈ Icc a b, deriv (sectionAt f 0) t < 0) :
    ∀ᶠ e in 𝓝 (0:ℝ), StrictAntiOn (sectionAt f e) (Icc a b) := by
  have ht := tube (a := a) (b := b) (P := fun p => deriv (sectionAt f p.1) p.2 < 0)
    (fun t hh => (slice_deriv (h t)).eventually (gt_mem_nhds (hd t hh)))
  filter_upwards [ht,slice_cont (a := a) (b := b) h] with e he hc
  exact strictAntiOn_of_deriv_neg (convex_Icc _ _) hc (fun t hh => he t (interior_subset hh))

theorem mono {f : Field2} {a b : ℝ}
    (h : ∀ t, AnalyticAt ℝ f (0,t))
    (hd : ∀ t ∈ Icc a b, 0 < deriv (sectionAt f 0) t) :
    ∀ᶠ e in 𝓝 (0:ℝ), StrictMonoOn (sectionAt f e) (Icc a b) := by
  have ht := tube (a := a) (b := b) (P := fun p => 0 < deriv (sectionAt f p.1) p.2)
    (fun t hh => (slice_deriv (h t)).eventually (lt_mem_nhds (hd t hh)))
  filter_upwards [ht,slice_cont (a := a) (b := b) h] with e he hc
  exact strictMonoOn_of_deriv_pos (convex_Icc _ _) hc (fun t hh => he t (interior_subset hh))

theorem uniform {f : Field2} {a b η : ℝ}
    (h : ∀ t, AnalyticAt ℝ f (0,t)) (hη : 0 < η) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ t ∈ Icc a b, |f (e,t)-f (0,t)| < η := by
  apply tube (P := fun p => |f p - f (0,p.2)| < η)
  intro t _
  have hs : ContinuousAt (fun p : Plane => |f p - f (0,p.2)|) (0,t) :=
    ((h t).continuousAt.sub ((h t).continuousAt.comp (f := fun p : Plane => ((0:ℝ),p.2))
      (by fun_prop))).abs
  exact hs.eventually (gt_mem_nhds (by simpa using hη))

structure Shape (ν L D B C : ℝ) (h d : Field2) : Prop where
  len : 0 < L
  height : B < 0
  width : 0 < C
  ah : ∀ t, AnalyticAt ℝ h (0,t)
  ad : ∀ t, AnalyticAt ℝ d (0,t)
  h0 : ∀ t, h (0,t) = D+B*(t-ν)
  d0 : ∀ t, d (0,t) = C^2*(1-((t-ν)/L)^2)

namespace Shape
variable {ν L D B C : ℝ} {h d : Field2} (s : Shape ν L D B C h d)
include s

theorem order : ∀ᶠ e in 𝓝 (0:ℝ), StrictAntiOn (sectionAt h e) (Icc (ν-2*L) (ν+2*L)) := by
  apply anti s.ah
  intro t _
  rw [show sectionAt h 0 = fun x => D+B*(x-ν) from funext s.h0]
  simpa using (show deriv (fun x => D+B*(x-ν)) t < 0 by
    rw [((((hasDerivAt_id' t).sub_const ν).const_mul B).const_add D).deriv]
    simpa using s.height)

theorem slope (t : ℝ) :
    deriv (sectionAt d 0) t = C^2 * (-(2*((t-ν)/L)*(1/L))) := by
  rw [show sectionAt d 0 = fun x => C^2*(1-((x-ν)/L)^2) from funext s.d0]
  convert (((((hasDerivAt_id' t).sub_const ν).div_const L).pow 2).const_sub 1).const_mul (C^2)
    |>.deriv using 1
  ring

end Shape
end HPTBW.Island
