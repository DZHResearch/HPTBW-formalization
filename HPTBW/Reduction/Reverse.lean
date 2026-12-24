import HPTBW.Reduction.Factory
import Mathlib.Tactic.LinearCombination

/-! Recover a zero of the divided determinant from a kernel vector.
This direction is required for transport through a half-period shift. -/
noncomputable section
namespace HPTBW
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private theorem Blocks.det_of_null (L : Blocks X) (p : Two) (v : Two) (hv : v ≠ 0)
    (h : L.reduced p v = 0) : L.det p = 0 := by
  let A := L.reduced p Blocks.e₁
  let B := L.reduced p Blocks.e₂
  have ht : v.1 • A + v.2 • B = 0 := by
    unfold A B
    rw [← map_smul, ← map_smul, ← map_add]
    simpa [Blocks.e₁,Blocks.e₂] using h
  have ha : v.1 * A.1 + v.2 * B.1 = 0 := congrArg Prod.fst ht
  have hb : v.1 * A.2 + v.2 * B.2 = 0 := congrArg Prod.snd ht
  change A.1 * B.2 - B.1 * A.2 = 0
  by_cases h₁ : v.1 = 0
  · have h₂ : v.2 ≠ 0 := fun h₂ => hv (Prod.ext h₁ h₂)
    apply mul_left_cancel₀ h₂
    linear_combination A.1 * hb - A.2 * ha
  · apply mul_left_cancel₀ h₁
    linear_combination B.2 * ha - B.1 * hb

theorem PencilData.det_of_kernel (P : PencilData X) (p : Two) (hp : p.1 ≠ 0)
    (hd : IsUnit (P.blocks.D p)) {u : X} (hu : u ≠ 0) (h : P.E p u = 0) :
    P.blocks.det p = 0 := by
  let v := P.J u
  let w := P.Q u
  have hj : P.J w = 0 := by simp [w,P.Q_apply,P.jv]
  have hq : P.Q w = w := by rw [P.Q_apply,hj,map_zero,sub_zero]
  have hs : P.V v + w = u := by simp [v,w,P.Q_apply]
  have hh : P.T w + p.1 • P.U p (P.V v + w) = 0 := by
    rw [hs, show P.T w = P.T u by rw [show w = _ from P.Q_apply u,map_sub,P.tv,sub_zero]]
    exact h
  have hrow : P.blocks.row p v w = 0 := by
    apply Prod.ext
    · have he := congrArg (fun t => P.R (P.J t)) hh
      have hm : P.J (P.U p (P.V v)) = p.1 • P.J (P.M p (P.V v)) := by
        simp only [PencilData.U, add_apply,smul_apply,map_add,map_smul,P.jnv,zero_add]
      simp only [map_add,map_smul,P.jt,map_zero,zero_add,hm,smul_add,smul_smul] at he
      simp only [Blocks.row, PencilData.blocks, ContinuousLinearMap.comp_apply, hq,
        pow_two, Prod.fst_zero]
      exact he
    · simp only [Blocks.row,PencilData.blocks,add_apply,smul_apply,
        ContinuousLinearMap.comp_apply,hj,hq,map_zero,add_zero,Prod.snd_zero]
      rw [map_add,smul_add] at hh
      rwa [add_left_comm]
  obtain ⟨hk,hw⟩ := (P.blocks.kernel_iff hd hp v w).mp hrow
  apply P.blocks.det_of_null p v _ hk
  intro hz
  rw [hz,Blocks.liftQ,map_zero,map_zero,smul_zero,neg_zero] at hw
  rw [hz,hw,map_zero,zero_add] at hs
  exact hu hs.symm

end HPTBW
