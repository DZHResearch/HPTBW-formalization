import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Inverse

/-!
# Analytic fixed point with two parameters

For e = (ε,t), the equation is y = ε G(e,y). Only the first coordinate
multiplies the nonlinear term. The second records the detuning parameter.
-/

noncomputable section
open Filter Topology
namespace HPTBW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem p2_fixed (G : (ℂ × ℂ) × E → E) (h : AnalyticAt ℂ G (0,0)) :
    ∃ y : ℂ × ℂ → E, AnalyticAt ℂ y 0 ∧ y 0 = 0 ∧
      (∀ᶠ e in 𝓝 (0:ℂ × ℂ), y e = e.1 • G (e,y e)) ∧
      ∀ᶠ p : (ℂ × ℂ) × E in 𝓝 (0,0), p.2 = p.1.1 • G p → p.2 = y p.1 := by
  let P := ContinuousLinearMap.fst ℂ (ℂ × ℂ) E
  let Q := ContinuousLinearMap.snd ℂ (ℂ × ℂ) E
  let R := (ContinuousLinearMap.fst ℂ ℂ ℂ).comp P
  let A := P.prod (Q - R.smulRight (G (0,0)))
  let B := P.prod (Q + R.smulRight (G (0,0)))
  have h₁ : Function.LeftInverse B A := by
    intro x
    refine Prod.ext rfl ?_
    exact sub_add_cancel x.2 (x.1.1 • G (0,0))
  have h₂ : Function.RightInverse B A := by
    intro x
    refine Prod.ext rfl ?_
    exact add_sub_cancel_right x.2 (x.1.1 • G (0,0))
  let L := ContinuousLinearEquiv.equivOfInverse A B h₁ h₂
  let F := fun x : (ℂ × ℂ) × E => (x.1, x.2 - x.1.1 • G x)
  have hP : AnalyticAt ℂ (fun x : (ℂ × ℂ) × E => x.1) (0,0) := P.analyticAt _
  have hQ : AnalyticAt ℂ (fun x : (ℂ × ℂ) × E => x.2) (0,0) := Q.analyticAt _
  have ha : AnalyticAt ℂ F (0,0) := hP.prod (hQ.sub (((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _ |>.comp hP).smul h))
  have hD : HasStrictFDerivAt F (L : ((ℂ × ℂ) × E) →L[ℂ] (ℂ × ℂ) × E) (0,0) := by
    have hm := (R.hasStrictFDerivAt (x := (0,0))).smul h.hasStrictFDerivAt
    change HasStrictFDerivAt (fun u => u.1.1 • G u)
      ((0:ℂ) • _ + R.smulRight _) _ at hm
    simp only [zero_smul, zero_add] at hm
    exact hasStrictFDerivAt_fst.prodMk (hasStrictFDerivAt_snd.sub hm)
  let J := hD.toOpenPartialHomeomorph F
  have hzero : F (0,0) = (0,0) := by simp [F]
  have hinv : AnalyticAt ℂ J.symm (F (0,0)) := by
    obtain ⟨p,hp⟩ := ha
    have hp1 := hp.hasFDerivAt.unique hD.hasFDerivAt
    apply (J.hasFPowerSeriesAt_symm (i := L) hD.mem_toOpenPartialHomeomorph_source hp _).analyticAt
    exact (continuousMultilinearCurryFin1 ℂ ((ℂ × ℂ) × E) ((ℂ × ℂ) × E)).eq_symm_apply.mpr hp1
  rw [hzero] at hinv
  let y := fun e : ℂ × ℂ => (J.symm (e,0)).2
  have ht₀ : AnalyticAt ℂ (fun e : ℂ × ℂ => (e,(0:E))) 0 := analyticAt_id.prod analyticAt_const
  have hj₀ : AnalyticAt ℂ (fun e : ℂ × ℂ => J.symm (e,0)) 0 := hinv.comp (f := fun e : ℂ × ℂ => (e,(0:E))) ht₀
  have hy : AnalyticAt ℂ y 0 := (Q.analyticAt _).comp hj₀
  have hj : J.symm (0,0) = (0,0) := by
    have h' : J.symm (F (0,0)) = (0,0) := hD.localInverse_apply_image
    rwa [hzero] at h'
  refine ⟨y,hy,congrArg Prod.snd hj,?_,?_⟩
  · have ht : Tendsto (fun e : ℂ × ℂ => (e,(0:E))) (𝓝 0) (𝓝 (0,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    have hh : ∀ᶠ x in 𝓝 ((0:ℂ × ℂ),(0:E)), F (J.symm x) = x :=
      hzero ▸ hD.eventually_right_inverse
    filter_upwards [ht.eventually hh] with e he
    have hfst : (J.symm (e,0)).1 = e := congrArg Prod.fst he
    have heq : (J.symm (e,0)).2 - (J.symm (e,0)).1.1 • G (J.symm (e,0)) = 0 :=
      congrArg Prod.snd he
    rw [hfst] at heq
    have hh' : J.symm (e,0) = (e,y e) := Prod.ext hfst rfl
    exact (sub_eq_zero.mp heq).trans (by rw [hh'])
  · have hh : ∀ᶠ x in 𝓝 ((0:ℂ × ℂ),(0:E)), J.symm (F x) = x := hD.eventually_left_inverse
    filter_upwards [hh] with x hx he
    rw [show F x = (x.1,0) from Prod.ext rfl (sub_eq_zero.mpr he)] at hx
    exact congrArg Prod.snd hx.symm
end HPTBW
