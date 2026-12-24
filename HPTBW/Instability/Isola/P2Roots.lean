import HPTBW.Instability.Isola.P2Kernel
import HPTBW.Reduction.Reverse
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Roots from the trace and discriminant

See `disc` and `roots`.
-/

noncomputable section
open Filter Topology
namespace HPTBW.Island
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
namespace Family
variable (F : Family X)

theorem onto (p : Two) (y : Col X) (z : ℂ)
    (hg : y = F.H p (p.1 • F.step p y)) (hu : IsUnit (F.test p y z))
    (hn : ¬ ∃ v : Two, v ≠ 0 ∧ p.1 • F.R (y v) = z • v) :
    Function.Surjective (F.pencil p z) := by
  let A := z • (1 : Mat) - p.1 • F.R.comp y
  have hi : Function.Injective A := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v h
    by_contra hv
    exact hn ⟨v,hv,(sub_eq_zero.mp h).symm⟩
  have hs := (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hi
  intro u
  let w := Ring.inverse (F.test p y z) u
  have hw : F.test p y z w = u := by
    change (F.test p y z * Ring.inverse (F.test p y z)) u = u
    rw [Ring.mul_inverse_cancel _ hu]
    rfl
  obtain ⟨v,hv⟩ := hs ((p.1 • F.R.comp y - z • (1 : Mat) - F.P.R) (F.P.J w))
  change z • v - p.1 • F.R (y v) = _ at hv
  refine ⟨w + F.lift p y v,?_⟩
  rw [map_add,F.lift_eq p y z hg,hv]
  exact hw
end Family

def tr (A : Mat) : ℂ := ((A Blocks.e₁).1 + (A Blocks.e₂).2)/2
def disc (A : Mat) : ℂ :=
  -(((A Blocks.e₁).1 - (A Blocks.e₂).2)/2)^2 - (A Blocks.e₂).1 * (A Blocks.e₁).2

theorem roots (A : Mat) (z : ℂ) (hb : (A Blocks.e₂).1 ≠ 0) :
    (∃ v : Two, v ≠ 0 ∧ A v = z • v) ↔ (z-tr A)^2 = -disc A := by
  let B := A - z • (1 : Mat)
  have hdet : (B Blocks.e₁).1 * (B Blocks.e₂).2 - (B Blocks.e₂).1 * (B Blocks.e₁).2 =
      (z-tr A)^2 + disc A := by
    simp only [B,tr,disc,sub_apply,smul_apply,one_apply_eq_self,Prod.fst_sub,
      Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Blocks.e₁,Blocks.e₂]
    ring
  rw [← add_eq_zero_iff_eq_neg,← hdet]
  have hh (v : Two) : B v = v.1 • B Blocks.e₁ + v.2 • B Blocks.e₂ := by
    rw [← map_smul,← map_smul,← map_add]
    simp [Blocks.e₁,Blocks.e₂]
  have hb' : (B Blocks.e₂).1 ≠ 0 := by simpa [B,Blocks.e₂] using hb
  constructor
  · rintro ⟨v,hv,he⟩
    have h : B v = 0 := sub_eq_zero.mpr he
    rw [hh] at h
    have h₁ : v.1 * (B Blocks.e₁).1 + v.2 * (B Blocks.e₂).1 = 0 := congrArg Prod.fst h
    have h₂ : v.1 * (B Blocks.e₁).2 + v.2 * (B Blocks.e₂).2 = 0 := congrArg Prod.snd h
    have hn : v.1 ≠ 0 := by
      intro hz
      rw [hz,zero_mul,zero_add] at h₁
      exact hv (Prod.ext hz ((mul_eq_zero.mp h₁).resolve_right hb'))
    apply mul_left_cancel₀ hn
    linear_combination (B Blocks.e₂).2 * h₁ - (B Blocks.e₂).1 * h₂
  · intro hd
    refine ⟨((B Blocks.e₂).1,-(B Blocks.e₁).1),fun h => hb' (congrArg Prod.fst h),?_⟩
    apply sub_eq_zero.mp
    change B _ = 0
    rw [hh]
    apply Prod.ext
    · exact show (B Blocks.e₂).1 * (B Blocks.e₁).1 + -(B Blocks.e₁).1 * (B Blocks.e₂).1 = 0 by ring
    · change (B Blocks.e₂).1 * (B Blocks.e₁).2 + -(B Blocks.e₁).1 * (B Blocks.e₂).2 = 0
      linear_combination -hd

end HPTBW.Island
