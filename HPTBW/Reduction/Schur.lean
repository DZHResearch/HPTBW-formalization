import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-!
# Schur reduction on a Banach complement

For invertible complement block and ε ≠ 0, `kernel_iff` determines the
complement coordinate from the two resonant coordinates. The off-diagonal
nonvanishing condition in `lift_det_zero` gives a nonzero kernel vector.
-/

/-! Exact Schur reduction with a Banach complement. Parameters are
  (ε, ζ) after the rescaling ξ = s + ε² ζ. The complement row has
  been preconditioned by an isomorphism Y_Q → X_Q at the base point. -/
noncomputable section
open Filter Topology
namespace HPTBW
abbrev Two := ℂ × ℂ

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

def StrictAt (f : Two → X) (p : Two) := ∃ D : Two →L[ℂ] X, HasStrictFDerivAt f D p

structure Blocks (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] where
  A : Two → Two →L[ℂ] Two
  B : Two → X →L[ℂ] Two
  C : Two → Two →L[ℂ] X
  D : Two → X →L[ℂ] X

namespace Blocks
variable (L : Blocks X)

def Regular (p : Two) : Prop :=
  StrictAt L.A p ∧ StrictAt L.B p ∧ StrictAt L.C p ∧ StrictAt L.D p ∧ IsUnit (L.D p)

/-- Actual two rows before division by ε². -/
def row (p : Two) (v : Two) (w : X) : Two × X :=
  (p.1^2 • L.A p v + p.1 • L.B p w, p.1 • L.C p v + L.D p w)

def reduced (p : Two) : Two →L[ℂ] Two :=
  L.A p - (L.B p).comp ((Ring.inverse (L.D p)).comp (L.C p))

def liftQ (p : Two) (v : Two) := -(p.1 • (Ring.inverse (L.D p)) (L.C p v))

theorem row_lift {p : Two} (hd : IsUnit (L.D p)) (v : Two) :
    L.row p v (L.liftQ p v) = (p.1^2 • L.reduced p v, 0) := by
  have hinv (x : X) : L.D p (Ring.inverse (L.D p) x) = x := by
    change (L.D p * Ring.inverse (L.D p)) x = x
    rw [Ring.mul_inverse_cancel _ hd]
    rfl
  simp only [row, liftQ, reduced, sub_apply,
    ContinuousLinearMap.comp_apply, map_neg, map_smul, hinv, smul_neg,
    smul_smul, pow_two, smul_sub, add_neg_cancel]
  simp only [sub_eq_add_neg]

theorem kernel_iff {p : Two} (hd : IsUnit (L.D p)) (he : p.1 ≠ 0) (v : Two) (w : X) :
    L.row p v w = 0 ↔ L.reduced p v = 0 ∧ w = L.liftQ p v := by
  have hinv (x : X) : Ring.inverse (L.D p) (L.D p x) = x := by
    change (Ring.inverse (L.D p) * L.D p) x = x
    rw [Ring.inverse_mul_cancel _ hd]
    rfl
  constructor
  · intro h
    have hw : p.1 • L.C p v + L.D p w = 0 := congrArg Prod.snd h
    have eq := congrArg (fun x : X => Ring.inverse (L.D p) x) hw
    simp only [map_add, map_smul, hinv, map_zero] at eq
    have hw' : w = L.liftQ p v := eq_neg_of_add_eq_zero_right eq
    rw [hw', L.row_lift hd] at h
    exact ⟨(smul_eq_zero.mp (show p.1^2 • L.reduced p v = 0 from congrArg Prod.fst h)).resolve_left
      (pow_ne_zero _ he), hw'⟩
  · rintro ⟨hv, rfl⟩
    rw [L.row_lift hd, hv, smul_zero]
    rfl

def e₁ : Two := (1,0)
def e₂ : Two := (0,1)
def det (p : Two) : ℂ :=
  (L.reduced p e₁).1 * (L.reduced p e₂).2 - (L.reduced p e₂).1 * (L.reduced p e₁).2

theorem lift_det_zero {p : Two} (hd : IsUnit (L.D p)) (hz : L.det p = 0)
    (hb : (L.reduced p e₂).1 ≠ 0) :
    ∃ v w, v ≠ 0 ∧ L.row p v w = 0 := by
  let T := L.reduced p
  let v := (T e₂).1 • e₁ - (T e₁).1 • e₂
  have hn : v ≠ 0 := by
    intro h
    apply hb
    simpa [v, e₁, e₂, T] using congrArg Prod.fst h
  have hv : T v = 0 := by
    unfold v
    rw [map_sub, map_smul, map_smul]
    apply Prod.ext
    · simp [mul_comm]
    · change (T e₂).1 * (T e₁).2 - (T e₁).1 * (T e₂).2 = 0
      exact sub_eq_zero.mpr (sub_eq_zero.mp hz).symm
  refine ⟨v, L.liftQ p v, hn, ?_⟩
  rw [L.row_lift hd, show L.reduced p v = 0 from hv, smul_zero]
  rfl

variable [CompleteSpace X]

theorem regular_reduced {p : Two} (h : L.Regular p) : StrictAt L.reduced p := by
  obtain ⟨⟨_,ha⟩, ⟨_,hb⟩, ⟨_,hc⟩, ⟨_,hd⟩, hu⟩ := h
  have hi := (hasStrictFDerivAt_ringInverse (𝕜 := ℂ) hu.unit).comp p hd
  exact ⟨_, ha.sub (hb.clm_comp (hi.clm_comp hc))⟩

theorem regular_eval {p : Two} (h : L.Regular p) (v : Two) :
    StrictAt (fun t => L.reduced t v) p := by
  obtain ⟨_,hr⟩ := L.regular_reduced h
  exact ⟨_, hr.clm_apply (hasStrictFDerivAt_const v p)⟩

theorem regular_det {p : Two} (h : L.Regular p) : StrictAt L.det p := by
  obtain ⟨_,h₁⟩ := L.regular_eval h e₁
  obtain ⟨_,h₂⟩ := L.regular_eval h e₂
  exact ⟨_, (h₁.fst.mul h₂.snd).sub (h₂.fst.mul h₁.snd)⟩

theorem local_lift {p : Two} (h : L.Regular p) (hb : (L.reduced p e₂).1 ≠ 0) :
    ∀ᶠ t in 𝓝 p, L.det t = 0 → ∃ v w, v ≠ 0 ∧ L.row t v w = 0 := by
  obtain ⟨_,hr⟩ := L.regular_eval h e₂
  obtain ⟨_,_,_,⟨_,hd⟩,hu⟩ := h
  have hu' : ∀ᶠ t in 𝓝 p, IsUnit (L.D t) :=
    hd.continuousAt.eventually (Units.isOpen.eventually_mem hu)
  filter_upwards [hu',hr.fst.continuousAt.eventually_ne hb] with t ht hbt hz
  exact L.lift_det_zero ht hz hbt
end Blocks
end HPTBW
