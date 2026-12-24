import HPTBW.Foundations.Model
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Weighted bounds for Fourier coordinates

See `unpack_abs_re_le` and `unpack_small`.
-/

noncomputable section
namespace HPTBW

/-- Coordinates in ℓ¹ after multiplying Fourier coefficients by 2^|j|. -/
abbrev W := lp (fun _ : ℤ => ℂ) 1
def wt (j : ℤ) : ℝ := 2^j.natAbs
def unpack (f : W) (j : ℤ) := (f j : ℂ) / (wt j : ℂ)

theorem wt_pos (j : ℤ) : 0 < wt j := by unfold wt; positivity

theorem wt_ge_one (j : ℤ) : 1 ≤ wt j :=
  one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

@[simp] theorem wt_neg (j : ℤ) : wt (-j) = wt j := by simp [wt]

theorem unpack_norm (f : W) (j : ℤ) : ‖unpack f j‖ = ‖f j‖ / wt j := by
  rw [unpack, norm_div, Complex.norm_real, Real.norm_of_nonneg (wt_pos j).le]

theorem unpack_norm_le (f : W) (j : ℤ) : ‖unpack f j‖ ≤ ‖f‖ := by
  rw [unpack_norm]
  exact (div_le_self (norm_nonneg _) (wt_ge_one j)).trans (lp.norm_apply_le_norm one_ne_zero f j)

/-- A single term of the convergent polynomial-geometric series, taken at
|j|+1, controls the ratio uniformly, including j = 0. -/
theorem polynomial_weight_bound (n : ℕ) :
    ∃ C : ℝ, ∀ j : ℤ, (1+|(j:ℝ)|)^n / wt j ≤ C := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one n
    (show ‖(1/2:ℝ)‖ < 1 by norm_num)
  refine ⟨2 * ∑' k : ℕ, (k:ℝ)^n * (1/2:ℝ)^k, ?_⟩
  intro j
  have he : (j.natAbs : ℝ) = |(j:ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hb := hs.le_tsum (j.natAbs+1) (fun k _ => by positivity)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2))
  rw [Nat.cast_add, Nat.cast_one, he, pow_succ, div_pow, one_pow, wt]
  ring

theorem unpack_summable (f : W) (n : ℕ) :
    Summable (fun j : ℤ => (1+|(j:ℝ)|)^n * ‖unpack f j‖) := by
  obtain ⟨C, hc⟩ := polynomial_weight_bound n
  have hs : Summable (fun j : ℤ => ‖f j‖) := by
    simpa using (lp.memℓp f).summable (by simp)
  refine (hs.mul_left C).of_nonneg_of_le (fun j => by positivity) ?_
  intro j
  rw [unpack_norm, ← mul_div_assoc, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (hc j) (norm_nonneg _)

private theorem unpack_scalar_H1 (f : W) :
    Summable (fun j : ℤ => (1+(j:ℝ)^2)*‖unpack f j‖^2) := by
  refine ((unpack_summable f 2).mul_right ‖f‖).of_nonneg_of_le (fun j => by positivity) ?_
  intro j
  have hj : 1 + (j:ℝ)^2 ≤ (1 + |(j:ℝ)|)^2 := by
    nlinarith [sq_abs (j:ℝ), abs_nonneg (j:ℝ)]
  rw [mul_assoc, sq ‖unpack f j‖]
  exact mul_le_mul hj (mul_le_mul_of_nonneg_left (unpack_norm_le f j) (norm_nonneg _))
    (by positivity) (by positivity)

theorem unpack_H1 (f g : W) : Paper.H1 (fun j => (unpack f j, unpack g j)) := by
  unfold Paper.H1
  simp only [mul_add]
  exact (unpack_scalar_H1 f).add (unpack_scalar_H1 g)

theorem unpack_smoothEven (f : W) (he : ∀ j : ℤ, f (-j) = f j) :
    Paper.SmoothEven (fun j => (unpack f j).re) := by
  constructor
  · intro j
    simp only [unpack, wt_neg, he]
  · intro n
    refine (unpack_summable f n).of_nonneg_of_le (fun j => by positivity) ?_
    intro j
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)

theorem wt_sub_mul (j k : ℤ) : wt j ≤ wt (j-k)*wt k := by
  unfold wt
  rw [← pow_add]
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  simpa using Int.natAbs_add_le (j-k) k

theorem unpack_abs_re_le (f : W) : ∑' j : ℤ, |(unpack f j).re| ≤ ‖f‖ := by
  have hf : HasSum (fun j => ‖f j‖) ‖f‖ := by
    simpa using lp.hasSum_norm (by simp : 0 < (1 : ENNReal).toReal) f
  have hb (j : ℤ) : |(unpack f j).re| ≤ ‖f j‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [unpack_norm]
    exact div_le_self (norm_nonneg _) (wt_ge_one j)
  exact hasSum_le hb (hf.summable.of_nonneg_of_le (fun j => abs_nonneg _) hb).hasSum hf

open Filter Topology in
theorem unpack_small {f : ℝ → W} (hf : Tendsto f (𝓝 0) (𝓝 0)) :
    Paper.small (fun e j => (unpack (f e) j).re) := by
  unfold Paper.small
  have ht : Tendsto (fun e => ‖f e‖) (𝓝 0) (𝓝 0) := by simpa using hf.norm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun e => tsum_nonneg (fun j => abs_nonneg _)) (fun e => unpack_abs_re_le _)

#check unpack_H1
#check unpack_summable
#print axioms unpack_H1
#print axioms unpack_smoothEven
#print axioms unpack_small

end HPTBW
