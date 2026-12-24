import HPTBW.Foundations.Model
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Fourier synthesis and uniqueness on the periodic domain

See `cf_syn` and `cf_inj`.
-/

noncomputable section
open MeasureTheory AddCircle
namespace HPTBW.Physical

abbrev T := 2 * Real.pi
instance periodPos : Fact (0 < T) := ⟨by unfold T; positivity⟩
abbrev Circle := AddCircle T
abbrev Fn := C(Circle, ℂ)
abbrev L := Lp ℂ 2 (@haarAddCircle T _)
def emb : Fn →L[ℂ] L := ContinuousMap.toLp 2 haarAddCircle ℂ
def cf (f : Fn) (j : ℤ) := fourierCoeff f j
def D (f g : Fn) : Prop := ∀ x : ℝ, HasDerivAt (fun t : ℝ => f (t : Circle)) (g (x : Circle)) x
def Sob (a : ℤ → ℂ) := Summable (fun j : ℤ => (1+(j:ℝ)^2)*‖a j‖^2)
def Smooth (f : Fn) := ∃ u : ℕ → Fn, u 0 = f ∧ ∀ n, D (u n) (u (n+1))
def Rapid (a : ℤ → ℂ) := ∀ n : ℕ, Summable (fun j : ℤ => (1+|(j:ℝ)|)^n * ‖a j‖)
def syn (a : ℤ → ℂ) : Fn := ∑' j, a j • fourier j

theorem cf_emb (f : Fn) (j : ℤ) : fourierCoeff (emb f) j = cf f j :=
  fourierCoeff_toLp f j

theorem syn_sum {a : ℤ → ℂ} (ha : Summable (fun j => ‖a j‖)) :
    HasSum (fun j => a j • (fourier j : Fn)) (syn a) := by
  apply Summable.hasSum
  apply Summable.of_norm
  simpa only [norm_smul, fourier_norm, mul_one] using ha

theorem cf_syn {a : ℤ → ℂ} (ha : Summable (fun j => ‖a j‖)) (j : ℤ) :
    cf (syn a) j = a j := by
  have h (x : Circle) : HasSum (fun i => fourier i x • a i) (syn a x) := by
    simpa [smul_eq_mul, mul_comm] using (ContinuousMap.evalCLM ℂ x).hasSum (syn_sum ha)
  exact congrFun (fourierCoeff_eq_of_hasSum h) j

theorem cf_inj : Function.Injective cf := by
  intro f g h
  apply ContinuousMap.toLp_injective (μ := (@haarAddCircle T _)) (p := 2) (𝕜 := ℂ)
  apply fourierBasis.repr.injective
  ext j
  rw [fourierBasis_repr, fourierBasis_repr, fourierCoeff_toLp, fourierCoeff_toLp]
  exact congrFun h j
end HPTBW.Physical
