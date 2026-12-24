import HPTBW.Analysis.Split
import HPTBW.Analysis.Fixed

/-! Local analyticity and uniqueness of the selected root of the exact
Schur determinant, obtained by inverting (e,w) ↦ (e,f(e,w)). -/
noncomputable section
open Filter Topology
namespace HPTBW

theorem analyticRoot_slice (f : ℂ × ℂ → ℂ) (z b : ℂ) (hb : b ≠ 0) (h0 : f (0,z) = 0)
    (ha : AnalyticAt ℂ f (0,z)) (hs : HasDerivAt (fun w => f (0,w)) b z) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r 0 ∧ r 0 = z ∧
      (∀ᶠ e in 𝓝 (0:ℂ), f (e,r e) = 0) ∧
      ∀ᶠ p in 𝓝 ((0:ℂ),z), f p = 0 → p.2 = r p.1 := by
  let D := fderiv ℂ f (0,z)
  have hD : HasStrictFDerivAt f D (0,z) := ha.hasStrictFDerivAt
  let p := ContinuousLinearMap.fst ℂ ℂ ℂ
  let q := ContinuousLinearMap.snd ℂ ℂ ℂ
  let a := D (1,0)
  have hi : HasDerivAt (fun w : ℂ => ((0:ℂ),w)) (0,1) z :=
    (hasDerivAt_const z (0:ℂ)).prodMk (hasDerivAt_id z)
  have h₂ : D (0,1) = b := (hD.hasFDerivAt.comp_hasDerivAt z hi).unique hs
  have heq : D = a • p + b • q := by
    apply ContinuousLinearMap.ext
    intro x
    change D x = D (1,0) * x.1 + b * x.2
    calc
      D x = D (x.1 • ((1,0) : ℂ × ℂ) + x.2 • ((0,1) : ℂ × ℂ)) := by simp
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
  let F : ℂ × ℂ → ℂ × ℂ := fun x => (x.1, f x)
  have hF : HasStrictFDerivAt F (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (0,z) := by
    rw [heq] at hD
    exact hasStrictFDerivAt_fst.prodMk hD
  have hF0 : F (0,z) = (0,0) := Prod.ext rfl h0
  let J := hF.toOpenPartialHomeomorph F
  have hA : AnalyticAt ℂ F (0,z) := (p.analyticAt _).prod ha
  have hinv : AnalyticAt ℂ J.symm (F (0,z)) := by
    obtain ⟨s,hs'⟩ := hA
    have hd := hs'.hasFDerivAt.unique hF.hasFDerivAt
    apply (J.hasFPowerSeriesAt_symm (i := L) hF.mem_toOpenPartialHomeomorph_source hs' _).analyticAt
    exact (continuousMultilinearCurryFin1 ℂ (ℂ × ℂ) (ℂ × ℂ)).eq_symm_apply.mpr hd
  rw [hF0] at hinv
  let r := fun e : ℂ => (J.symm (e,0)).2
  have ht : AnalyticAt ℂ (fun e : ℂ => (e,(0:ℂ))) 0 := analyticAt_id.prod analyticAt_const
  have hj : AnalyticAt ℂ (fun e : ℂ => J.symm (e,0)) 0 :=
    hinv.comp (f := fun e : ℂ => (e,(0:ℂ))) ht
  have hr' : AnalyticAt ℂ r 0 := (q.analyticAt _).comp hj
  have hg : J.symm (0,0) = (0,z) := hF0 ▸ hF.localInverse_apply_image
  refine ⟨r,hr',congrArg Prod.snd hg,?_,?_⟩
  · have hright : ∀ᶠ y in 𝓝 ((0,0) : ℂ × ℂ), F (J.symm y) = y :=
      hF0 ▸ hF.eventually_right_inverse
    filter_upwards [ht.continuousAt.tendsto.eventually hright] with e he
    have h₁ : (J.symm (e,0)).1 = e := congrArg Prod.fst he
    have h₂' : f (J.symm (e,0)) = 0 := congrArg Prod.snd he
    exact (congrArg f (Prod.ext h₁.symm rfl : (e,r e) = J.symm (e,0))).trans h₂'
  · have hleft : ∀ᶠ x in 𝓝 ((0:ℂ),z), J.symm (F x) = x := hF.eventually_left_inverse
    filter_upwards [hleft] with x hx he
    rw [show F x = (x.1,0) from Prod.ext rfl he] at hx
    exact congrArg Prod.snd hx.symm

namespace Blocks

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

theorem analytic_split (L : Blocks X) (δ b c : ℝ) (hs : b*c < 0)
    (hreg : L.Regular (0, root δ b c))
    (hn : ∀ w : ℂ, L.reduced (0,w) e₁ = (δ-w,(c:ℂ)))
    (hm : ∀ w : ℂ, L.reduced (0,w) e₂ = ((b:ℂ),δ-w))
    (han : AnalyticAt ℂ L.det (0,root δ b c)) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r 0 ∧ r 0 = root δ b c ∧
    (∀ᶠ e in 𝓝 (0:ℂ), ∃ v w, v ≠ 0 ∧ L.row (e,r e) v w = 0) ∧
    (∀ᶠ p in 𝓝 ((0:ℂ),root δ b c), L.det p = 0 → p.2 = r p.1) := by
  let z := root δ b c
  have hz : 0 < z.im := root_im hs
  have hb : (L.reduced (0,z) e₂).1 ≠ 0 := by
    rw [hm]
    exact Complex.ofReal_ne_zero.mpr (left_ne_zero_of_mul hs.ne)
  have hd : (fun w : ℂ => L.det (0,w)) =
      fun w : ℂ => (w - δ)*(w - δ) - b*c := by
    funext w
    simp only [det, hn w, hm w]
    ring
  have h0 : L.det (0,z) = 0 := by
    change (fun w => L.det (0,w)) z = 0
    rw [hd]
    have ht : (Real.sqrt (-(b*c)) : ℂ)^2 = -((b:ℂ)*c) := by
      exact_mod_cast Real.sq_sqrt (neg_pos.mpr hs).le
    simp only [z, root, add_sub_cancel_left]
    rw [← pow_two, mul_pow, Complex.I_sq, ht]
    ring
  have hder : HasDerivAt (fun w : ℂ => L.det (0,w)) (2*(z-δ)) z := by
    rw [hd]
    have k : HasDerivAt (fun t : ℂ => t - δ) 1 z := (hasDerivAt_id' z).sub_const (δ:ℂ)
    convert (k.mul k).sub_const ((b:ℂ)*c) using 1
    ring
  have hne : 2*(z-(δ:ℂ)) ≠ 0 := by
    apply mul_ne_zero (by norm_num)
    apply sub_ne_zero.mpr
    intro he
    simp [he] at hz
  obtain ⟨r,hr,hr0,hrf,huniq⟩ := analyticRoot_slice L.det z _ hne h0 han hder
  have ht : Tendsto (fun e => (e,r e)) (𝓝 (0:ℂ)) (𝓝 ((0:ℂ),z)) := by
    rw [← hr0]
    exact tendsto_id.prodMk_nhds hr.continuousAt
  refine ⟨r,hr,hr0,?_,huniq⟩
  filter_upwards [hrf,ht.eventually (L.local_lift hreg hb)] with e h1 h2
  exact h2 h1

end Blocks
end HPTBW
