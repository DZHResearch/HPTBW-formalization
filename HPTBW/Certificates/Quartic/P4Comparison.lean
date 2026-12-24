import HPTBW.Foundations.Resonance

/-! Discrete comparison for the rational slice of the leading coupling.
The real recursion has been multiplied through by i(p-i). -/
noncomputable section
namespace HPTBW.P4

def weight (p i : ℕ) : ℝ := (i : ℝ) * ((p : ℝ) - (i : ℝ))

theorem comparison {p : ℕ} (S : ℕ → ℝ) (zero : S 0 = 0) (one : S 1 = 1)
    (rec : ∀ i : ℕ, i+1 < p →
      weight p (i+1) * (S (i+2) - 2*S (i+1) + S i) = -(2/3)*S (i+1)) :
    ∀ n : ℕ, n < p → 0 < S (n+1) ∧
      0 ≤ S (n+1) * weight p n - S n * weight p (n+1) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [zero, one, weight]
  | succ n ih =>
    intro hn
    obtain ⟨hs, hw⟩ := ih (by omega)
    have hf : weight p (n+2) - 2*weight p (n+1) + weight p n = -2 := by
      unfold weight
      push_cast
      ring
    have hpos : 0 < S (n+2)*weight p (n+1) - S (n+1)*weight p (n+2) := by
      linarith only [hw, hs, rec n hn, congrArg (fun r : ℝ => S (n+1)*r) hf]
    have hf1 : 0 ≤ weight p (n+1) :=
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hn.le))
    have hf2 : 0 ≤ weight p (n+2) :=
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast (show n+2 ≤ p by omega)))
    exact ⟨pos_of_mul_pos_left ((mul_nonneg hs.le hf2).trans_lt (sub_pos.mp hpos)) hf1, hpos.le⟩

theorem last_positive {p : ℕ} (hp : 1 ≤ p) (S : ℕ → ℝ) (zero : S 0 = 0) (one : S 1 = 1)
    (rec : ∀ i : ℕ, i+1 < p →
      weight p (i+1) * (S (i+2) - 2*S (i+1) + S i) = -(2/3)*S (i+1)) :
    0 < S p := by
  have h := (comparison S zero one rec (p-1) (by omega)).1
  rwa [Nat.sub_add_cancel hp] at h

end HPTBW.P4
