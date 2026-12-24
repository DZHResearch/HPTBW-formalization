import HPTBW.HigherOrder.Morse.MorseDivision
import Mathlib.Analysis.Calculus.Deriv.Pow
import HPTBW.Reduction.AnalyticSplit
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Local inversion of the Morse coordinate

See `inverse` and `sqrt_germ`.
-/

noncomputable section
namespace HPTBW.Morse
open Filter Topology

def dz (f : X → ℂ) (x : X) := fderiv ℂ f x (1,0)

theorem dz_analytic {f : X → ℂ} {x : X} (h : AnalyticAt ℂ f x) : AnalyticAt ℂ (dz f) x :=
  ((ContinuousLinearMap.apply ℂ ℂ ((1,0) : X)).analyticAt _).comp h.fderiv

theorem dz_slice {f : X → ℂ} {z : ℂ} {p : P} (h : AnalyticAt ℂ f (z,p)) :
    HasDerivAt (fun w => f (w,p)) (dz f (z,p)) z := by
  have hi : HasDerivAt (fun w : ℂ => (w,p)) (1,0) z :=
    (hasDerivAt_id z).prodMk (hasDerivAt_const z p)
  exact h.hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt z hi

structure Inverse (f r : X → ℂ) : Prop where
  an : AnalyticAt ℂ r 0
  zero : r 0 = 0
  left : ∀ᶠ x in 𝓝 (0:X), r (f x,x.2) = x.1
  right : ∀ᶠ x in 𝓝 (0:X), f (r x,x.2) = x.1

theorem inverse {f : X → ℂ} (ha : AnalyticAt ℂ f 0) (h0 : f 0 = 0)
    (hb : dz f 0 ≠ 0) : ∃ r, Inverse f r := by
  let D := fderiv ℂ f 0
  let b := dz f 0
  let q := ContinuousLinearMap.snd ℂ ℂ P
  let p := ContinuousLinearMap.fst ℂ ℂ P
  let E := D.comp (ContinuousLinearMap.inr ℂ ℂ P)
  let A := D.prod q
  let B := (b⁻¹ • (p - E.comp q)).prod q
  have heq (x : X) : D x = b*x.1 + E x.2 := by
    calc
      D x = D (x.1 • ((1,0) : X) + (0,x.2)) := by simp
      _ = _ := by rw [map_add,map_smul,smul_eq_mul,mul_comm]; rfl
  have hl : Function.LeftInverse B A := by
    intro x
    refine Prod.ext ?_ rfl
    change b⁻¹ * (D x - E x.2) = x.1
    rw [heq,add_sub_cancel_right,inv_mul_cancel_left₀ hb]
  have hr : Function.RightInverse B A := by
    intro x
    refine Prod.ext ?_ rfl
    change D (B x) = x.1
    rw [heq]
    change b*(b⁻¹ * (x.1 - E x.2)) + E x.2 = x.1
    rw [mul_inv_cancel_left₀ hb,sub_add_cancel]
  let L := ContinuousLinearEquiv.equivOfInverse A B hl hr
  let F : X → X := fun x => (f x, x.2)
  have hF : HasStrictFDerivAt F (L : X →L[ℂ] X) 0 :=
    ha.hasStrictFDerivAt.prodMk hasStrictFDerivAt_snd
  have hF0 : F 0 = 0 := Prod.ext h0 rfl
  let J := hF.toOpenPartialHomeomorph F
  have hA : AnalyticAt ℂ F 0 := ha.prod (q.analyticAt _)
  have hinv : AnalyticAt ℂ J.symm (F 0) := by
    obtain ⟨s,hs'⟩ := hA
    have hd := hs'.hasFDerivAt.unique hF.hasFDerivAt
    apply (J.hasFPowerSeriesAt_symm (i := L) hF.mem_toOpenPartialHomeomorph_source hs' _).analyticAt
    exact (continuousMultilinearCurryFin1 ℂ X X).eq_symm_apply.mpr hd
  rw [hF0] at hinv
  have hg : J.symm (F 0) = 0 := hF.localInverse_apply_image
  rw [hF0] at hg
  refine ⟨fun u => (J.symm u).1, (p.analyticAt _).comp hinv,congrArg Prod.fst hg,?_,?_⟩
  · have hleft : ∀ᶠ x in 𝓝 (0:X), J.symm (F x) = x := hF.eventually_left_inverse
    exact hleft.mono fun _ hx => congrArg Prod.fst hx
  · have hright : ∀ᶠ y in 𝓝 (0:X), F (J.symm y) = y :=
      hF0 ▸ hF.eventually_right_inverse
    filter_upwards [hright] with y hy
    have h₂ := congrArg Prod.snd hy
    change (J.symm y).2 = y.2 at h₂
    exact (congrArg f (Prod.ext rfl h₂.symm : ((J.symm y).1,y.2) = J.symm y)).trans
      (congrArg Prod.fst hy)

theorem sqrt_germ {k : ℝ} (hk : 0 < k) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r 0 ∧ r 0 = Real.sqrt k ∧
      ∀ᶠ x in 𝓝 (0:ℂ), r x^2 = k + x := by
  let f : ℂ × ℂ → ℂ := fun u => u.2^2-((k:ℂ)+u.1)
  let z := (Real.sqrt k:ℂ)
  have hz : z^2 = (k:ℂ) := by unfold z; exact_mod_cast Real.sq_sqrt hk.le
  have hn : z ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hk).ne'
  have hf : AnalyticAt ℂ f (0,z) :=
    (((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).pow 2).sub
      (analyticAt_const.add ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _))
  have hd : HasDerivAt (fun w => f (0,w)) (2*z) z := by
    simpa [f] using (((hasDerivAt_id' z).pow 2).sub_const (k:ℂ))
  obtain ⟨r,hr,h0,he,_⟩ := analyticRoot_slice f z (2*z) (mul_ne_zero (by norm_num) hn)
    (by simp [f,hz]) hf hd
  exact ⟨r,hr,h0,he.mono (fun _ h => sub_eq_zero.mp h)⟩

end HPTBW.Morse
