import HPTBW.Reduction.Schur
import Mathlib.Tactic.Module

/-!
# Regularity and base columns of the block pencil

See `regular` and `base_column`.
-/

noncomputable section
namespace HPTBW
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The divided pencil T + εN + ε²M, with V,J the resonant injection
and dual map. R restores the two row weights. -/
structure PencilData (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] where
  V : Two →L[ℂ] X
  J : X →L[ℂ] Two
  T : X →L[ℂ] X
  N : X →L[ℂ] X
  M : Two → X →L[ℂ] X
  R : Two →L[ℂ] Two
  S : Two →L[ℂ] Two
  jv : ∀ v, J (V v) = v
  tv : ∀ v, T (V v) = 0
  jt : ∀ u, J (T u) = 0
  jnv : ∀ v, J (N (V v)) = 0
  sr : ∀ v, S (R v) = v
  unit : IsUnit (T + V.comp J)
  reg : ∀ z : ℂ, StrictAt M (0,z)

namespace PencilData
variable (F : PencilData X)
def Q : X →L[ℂ] X := ContinuousLinearMap.id ℂ X - F.V.comp F.J
def U (p : Two) := F.N + p.1 • F.M p
def E (p : Two) := F.T + p.1 • F.U p
def input (v : Two) (w : X) := F.V v + F.Q w
def output (r : Two × X) := F.V (F.S r.1) + F.Q r.2
def blocks : Blocks X where
  A p := F.R.comp (F.J.comp ((F.M p).comp F.V))
  B p := F.R.comp (F.J.comp ((F.U p).comp F.Q))
  C p := (F.U p).comp F.V
  D p := F.T + F.V.comp F.J + p.1 • (F.U p).comp F.Q

theorem Q_apply (w : X) : F.Q w = w - F.V (F.J w) := rfl
theorem recover (v : Two) (w : X) : F.J (F.input v w) = v := by
  simp [input,Q_apply,F.jv]

theorem factor (p : Two) (v : Two) (w : X) :
    F.E p (F.input v w) = F.output (F.blocks.row p v w) := by
  have hj (v : Two) : F.J (F.U p (F.V v)) = p.1 • F.J (F.M p (F.V v)) := by
    simp only [U,add_apply,smul_apply,map_add,map_smul,F.jnv,zero_add]
  have ht : F.T (F.Q w) = F.T w := by rw [Q_apply,map_sub,F.tv,sub_zero]
  simp only [E,input,output,blocks,Blocks.row,add_apply,smul_apply,
    ContinuousLinearMap.comp_apply,map_add,map_smul,F.sr,F.tv,ht]
  rw [F.Q_apply (F.U p (F.V v)), F.Q_apply (F.T w), F.Q_apply (F.V (F.J w)),
      F.Q_apply (F.U p (F.Q w)),F.jt,F.jv,hj,map_smul,map_zero]
  module

theorem regular (z : ℂ) : F.blocks.Regular (0,z) := by
  let p : Two := (0,z)
  obtain ⟨_,hM⟩ := F.reg z
  have he : HasStrictFDerivAt (fun p : Two => p.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) p :=
    hasStrictFDerivAt_fst
  have hu : StrictAt F.U p := ⟨_, (hasStrictFDerivAt_const F.N p).add (he.smul hM)⟩
  obtain ⟨_,hU⟩ := hu
  have hV := hasStrictFDerivAt_const (𝕜 := ℂ) F.V p
  have hQ := hasStrictFDerivAt_const (𝕜 := ℂ) F.Q p
  have hR := hasStrictFDerivAt_const (𝕜 := ℂ) F.R p
  have hJ := hasStrictFDerivAt_const (𝕜 := ℂ) F.J p
  refine ⟨⟨_,hR.clm_comp (hJ.clm_comp (hM.clm_comp hV))⟩,
    ⟨_,hR.clm_comp (hJ.clm_comp (hU.clm_comp hQ))⟩,⟨_,hU.clm_comp hV⟩,
    ⟨_,(hasStrictFDerivAt_const (F.T+F.V.comp F.J) p).add (he.smul (hU.clm_comp hQ))⟩,?_⟩
  simpa only [blocks,zero_smul,add_zero] using F.unit

theorem base_column (z : ℂ) (v : Two) :
    F.blocks.reduced (0,z) v = F.R (F.J (F.M (0,z) (F.V v) -
      F.N (F.Q (Ring.inverse (F.T+F.V.comp F.J) (F.N (F.V v)))))) := by
  simp only [Blocks.reduced,blocks,U,zero_smul,add_zero,sub_apply,
    ContinuousLinearMap.comp_apply,map_sub]
end PencilData
end HPTBW
