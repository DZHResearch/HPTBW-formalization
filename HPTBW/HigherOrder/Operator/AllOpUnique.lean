import HPTBW.HigherOrder.Operator.AllOpSchur
import HPTBW.HigherOrder.Operator.SchurSym

/-! Uniqueness of the two normalised columns in the weighted Wiener space. -/
noncomputable section
open Filter Topology
namespace HPTBW.AllOp
open Paper Five
set_option maxHeartbeats 650000

variable {a x : ℝ} {Y : YType} {k : ℤ} {p : ℕ}

def Solves (p : ℕ) (a x : ℝ) (Y : YType) (k : ℤ) (w : RealPt) (v : W × W) :=
  ∀ j : ℤ,
    let V := velN Y (ep (embed w))
    let H := eta Y (ep (embed w))
    (U a x w j * unpack v.1 j + Q x w j *
      (unpack v.2 j + unpack (wc V v.1) j + unpack (wc H v.2) j) = 0) ∧
    (if j = 0 ∨ j = -(p:ℤ) then unpack v.1 j = if j = k then 1 else 0
      else K a x Y w j * unpack v.1 j +
        U a x w j * unpack v.2 j + Q x w j * unpack (wc V v.2) j = 0)

private theorem border_unpack (T : WOp2) (p : ℕ) (v : W × W) (j : ℤ) :
    unpack (border p T v).1 j = unpack (T v).1 j ∧
    unpack (border p T v).2 j = (if j = 0 ∨ j = -(p:ℤ) then
      unpack v.1 j else unpack (T v).2 j) := by
  have h := border_at p T v j
  have h₁ : (border p T v).1 j = (T v).1 j := congrArg Prod.fst h
  have h₂ : (border p T v).2 j =
      (if j = 0 ∨ j = -(p:ℤ) then v.1 j else (T v).2 j) := congrArg Prod.snd h
  unfold unpack
  rw [h₁,h₂]
  split <;> exact ⟨rfl,rfl⟩

theorem unique_column (ha : 0 < a) (hx : 0 < x) (hp : 1 < (p:ℝ))
    (hr : wave a x + wave a (x+p) = p) (hY : Germ a Y)
    (A : Col p a x Y k) :
    ∀ᶠ w : RealPt in 𝓝 0, ∀ v, Solves p a x Y k w v → vector A (embed w) = v := by
  obtain ⟨F⟩ := pencil_exists ha hx hp hr hY
  have hu : ∀ᶠ w : Point in 𝓝 0, IsUnit (border p (F.T w)) :=
    (border_an F.an p).continuousAt.eventually (Units.isOpen.eventually_mem F.unit)
  filter_upwards [F.eqn, A.eqn, embed_lim.eventually hu] with w hw hA hi
  intro v hv
  apply (ContinuousLinearMap.isUnit_iff_bijective.mp hi).1
  apply Prod.ext
  · apply unpack_injective
    funext j
    rw [(border_unpack _ _ _ _).1,(border_unpack _ _ _ _).1,
      (hw _ j).1,(hw _ j).1,(hv j).1]
    exact (hA j).1
  · apply unpack_injective
    funext j
    rw [(border_unpack _ _ _ _).2,(border_unpack _ _ _ _).2]
    have h₁ := (hA j).2.2
    have h₂ := (hv j).2
    split
    next h =>
      rw [ite_eq_left h] at h₁ h₂
      exact h₁.trans h₂.symm
    next h =>
      rw [ite_eq_right h] at h₁ h₂
      rw [(hw _ j).2,(hw _ j).2,h₂]
      exact (hA j).2.1.symm.trans h₁

end HPTBW.AllOp
