import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Basic

/-!
# Implicit roots and their restrictions to slices

See `implicitRoot` and `implicitRoot_slice`.
-/

open Filter Topology
namespace HPTBW

/-- Apply the inverse function theorem to the map preserving the first coordinate.
The inverse evaluated at `(e,0)` supplies the required perturbed root. -/
theorem implicitRoot (f : ℂ × ℂ → ℂ) (z a b : ℂ) (hb : b ≠ 0) (h0 : f (0,z) = 0)
    (hd : HasStrictFDerivAt f (a • (ContinuousLinearMap.fst ℂ ℂ ℂ) +
      b • (ContinuousLinearMap.snd ℂ ℂ ℂ)) (0,z)) :
    ∃ r : ℂ → ℂ, ContinuousAt r 0 ∧ r 0 = z ∧ ∀ᶠ e in 𝓝 (0:ℂ), f (e,r e) = 0 := by
  let p := ContinuousLinearMap.fst ℂ ℂ ℂ
  let q := ContinuousLinearMap.snd ℂ ℂ ℂ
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
  have hF : HasStrictFDerivAt F (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (0,z) :=
    hasStrictFDerivAt_fst.prodMk hd
  have hF0 : F (0,z) = (0,0) := Prod.ext rfl h0
  let g := hF.localInverse F L (0,z)
  have hg : g (0,0) = (0,z) := hF0 ▸ hF.localInverse_apply_image
  have hgc : ContinuousAt g (0,0) := hF0 ▸ hF.localInverse_continuousAt
  have hi : Tendsto (fun e : ℂ => (e,(0:ℂ))) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  refine ⟨fun e => (g (e,0)).2, continuous_snd.continuousAt.tendsto.comp (hgc.tendsto.comp hi),
    congrArg Prod.snd hg, ?_⟩
  have hinv : ∀ᶠ y in 𝓝 ((0,0) : ℂ × ℂ), F (g y) = y := hF0 ▸ hF.eventually_right_inverse
  filter_upwards [hi.eventually hinv] with e he
  have h₁ : (g (e,0)).1 = e := congrArg Prod.fst he
  have h₂ : f (g (e,0)) = 0 := congrArg Prod.snd he
  exact (congrArg f (Prod.ext h₁.symm rfl : (e,(g (e,0)).2) = g (e,0))).trans h₂

/-- A nonzero derivative of the unperturbed slice suffices, given joint strict
differentiability. No explicit formula for the parameter derivative is required. -/
theorem implicitRoot_slice (f : ℂ × ℂ → ℂ) (z b : ℂ) (hb : b ≠ 0) (h0 : f (0,z) = 0)
    (hd : ∃ D : ℂ × ℂ →L[ℂ] ℂ, HasStrictFDerivAt f D (0,z)) (hs : HasDerivAt (fun w => f (0,w)) b z) :
    ∃ r : ℂ → ℂ, ContinuousAt r 0 ∧ r 0 = z ∧ ∀ᶠ e in 𝓝 (0:ℂ), f (e,r e) = 0 := by
  obtain ⟨D, hD⟩ := hd
  have hi : HasDerivAt (fun w : ℂ => ((0:ℂ),w)) (0,1) z :=
    (hasDerivAt_const z (0:ℂ)).prodMk (hasDerivAt_id z)
  have h₂ : D (0,1) = b := (hD.hasFDerivAt.comp_hasDerivAt z hi).unique hs
  have heq : D = D (1,0) • ContinuousLinearMap.fst ℂ ℂ ℂ +
      b • ContinuousLinearMap.snd ℂ ℂ ℂ := by
    apply ContinuousLinearMap.ext
    intro x
    change D x = D (1,0) * x.1 + b * x.2
    calc
      D x = D (x.1 • ((1,0) : ℂ × ℂ) + x.2 • ((0,1) : ℂ × ℂ)) := by simp
      _ = _ := by rw [map_add, map_smul, map_smul, h₂, smul_eq_mul, smul_eq_mul,
        mul_comm x.1, mul_comm x.2]
  apply implicitRoot f z (D (1,0)) b hb h0
  rw [← heq]
  exact hD

end HPTBW

