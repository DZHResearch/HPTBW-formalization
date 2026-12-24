import HPTBW.Foundations.Model
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-amplitude limits of the Fourier profiles

See `Branch.profiles_zero` and `Branch.linearized_zero`.
-/

open Filter Topology
namespace HPTBW.Paper

def L2 (f : Vector) : Prop :=
  Summable (fun j : ℤ => ‖(f j).1‖^2 + ‖(f j).2‖^2)

/-- One order of decay in the inverse gains one derivative. Summability
is unaffected by the two excluded frequencies, regardless of their values. -/
theorem h1_of_inverse_bound {u f : Vector} {C : ℝ} (hf : L2 f)
    (hb : ∀ j : ℤ, j ≠ 0 → j ≠ -2 →
      (1 + |(j:ℝ)|) * (‖(u j).1‖ + ‖(u j).2‖) ≤ C * (‖(f j).1‖ + ‖(f j).2‖)) :
    H1 u := by
  unfold L2 at hf
  unfold H1
  refine (hf.mul_left (C^2 * 2)).of_norm_bounded_eventually ?_
  filter_upwards [eventually_cofinite_ne (0 : ℤ), eventually_cofinite_ne (-2 : ℤ)]
    with j hj hk
  rw [Real.norm_of_nonneg (by positivity)]
  have hw : 1 + (j:ℝ)^2 ≤ (1 + |(j:ℝ)|)^2 := by
    nlinarith [sq_abs (j:ℝ), abs_nonneg (j:ℝ)]
  have hu : ‖(u j).1‖^2 + ‖(u j).2‖^2 ≤ (‖(u j).1‖ + ‖(u j).2‖)^2 := by
    nlinarith [mul_nonneg (norm_nonneg (u j).1) (norm_nonneg (u j).2)]
  have hv : (‖(f j).1‖ + ‖(f j).2‖)^2 ≤ 2 * (‖(f j).1‖^2 + ‖(f j).2‖^2) := by
    nlinarith [sq_nonneg (‖(f j).1‖ - ‖(f j).2‖)]
  calc
    _ ≤ (1 + |(j:ℝ)|)^2 * (‖(u j).1‖ + ‖(u j).2‖)^2 :=
      mul_le_mul hw hu (by positivity) (by positivity)
    _ = ((1 + |(j:ℝ)|) * (‖(u j).1‖ + ‖(u j).2‖))^2 := (mul_pow _ _ _).symm
    _ ≤ (C * (‖(f j).1‖ + ‖(f j).2‖))^2 := pow_le_pow_left₀ (by positivity) (hb j hj hk) 2
    _ = C^2 * (‖(f j).1‖ + ‖(f j).2‖)^2 := mul_pow _ _ _
    _ ≤ C^2 * (2 * (‖(f j).1‖^2 + ‖(f j).2‖^2)) := mul_le_mul_of_nonneg_left hv (sq_nonneg C)
    _ = _ := (mul_assoc _ _ _).symm

/-- Smoothness supplies summability at the base point, so a vanishing
absolute sum forces every Fourier coefficient to vanish. -/
theorem small.zero_of_smooth {f : ℝ → Profile} (h : small f) (hs : SmoothEven (f 0)) :
    f 0 = 0 := by
  have hz : (∑' j : ℤ, |f 0 j|) = 0 := by
    by_contra hn
    exact (h.eventually (eventually_ne_nhds (Ne.symm hn))).self_of_nhds rfl
  have ha : Summable (fun j : ℤ => |f 0 j|) := by simpa using hs.2 0
  funext j
  have hj := ha.le_tsum j (fun k _ => abs_nonneg (f 0 k))
  exact abs_eq_zero.mp (le_antisymm (hj.trans_eq hz) (abs_nonneg _))

theorem Branch.profiles_zero {α : ℝ} {S : Stokes} (h : Branch α S) :
    S.η 0 = 0 ∧ S.u 0 = 0 := by
  have h0 : Steady α 0 S := h.2.2.2.2.self_of_nhds
  exact ⟨h.2.2.1.zero_of_smooth h0.1, h.2.2.2.1.zero_of_smooth h0.2.1⟩

/-- At zero amplitude, both convolutions vanish and each mode decouples. -/
theorem Branch.linearized_zero {α : ℝ} {S : Stokes} (h : Branch α S)
    (μ : ℝ) (v : Vector) (j : ℤ) :
    linearized α S 0 μ v j =
      let q : ℝ := j + μ
      let a := Complex.I * (α:ℂ) * (q:ℂ)
      (a * (c₀ α * (v j).1 - (v j).2),
       a * (c₀ α * (v j).2) - Complex.I * Real.tanh (α*q) * (v j).1) := by
  simp [linearized, cross, h.profiles_zero.1, h.profiles_zero.2, h.1]

end HPTBW.Paper



