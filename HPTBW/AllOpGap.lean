import HPTBW.Gap
import HPTBW.GeneralResonance

/-! Isolation on the entire Fourier lattice for any integer gap p ≥ 2.
In particular q = 0 is a regular block of the unscaled pencil. -/
noncomputable section
namespace HPTBW.AllOp
theorem modes {α x : ℝ} {p : ℕ} (hα : 0 < α) (hx : 0 < x) (hp : 1 < (p:ℝ))
    (he : wave α x + wave α (x + p) = p) (j : ℤ) :
    (x - j + wave α (x - j) = x + wave α x ↔ j = 0) ∧
    (x - j - wave α (x - j) = x + wave α x ↔ j = -(p:ℤ)) := by
  have hu := wave_pos hα hx
  constructor
  · constructor
    · intro h
      rcases lt_trichotomy j 0 with hj | hj | hj
      · have hn : (j : ℝ) < 0 := by exact_mod_cast hj
        linarith [wave_mono hα hx (show x < x - j by linarith)]
      · exact hj
      · have hp : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
        rcases lt_trichotomy (x-j:ℝ) 0 with hq|hq|hq
        · have hq' := neg_pos.mpr hq
          rw [← wave_neg α (x - j)] at h
          rcases lt_trichotomy (-(x - j)) 1 with h₁ | h₁ | h₁
          · linarith [wave_mono hα hq' h₁, wave_one hα]
          · rw [h₁, wave_one hα] at h
            linarith
          · linarith [wave_lt_self hα h₁]
        · rw [hq,wave_zero] at h
          linarith
        · linarith [wave_mono hα hq (by linarith : x-j < x)]
    · rintro rfl
      simp
  · constructor
    · intro h
      have hn : j < 0 := by
        by_contra! hj
        have hnn : (0 : ℝ) ≤ j := by exact_mod_cast hj
        have hw : 0 ≤ wave α (x - j) := Real.sqrt_nonneg _
        linarith
      have hj : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
      have hm : x - (j : ℝ) - wave α (x - j) = x + p - wave α (x + p) := by linarith
      have eq : x - (j : ℝ) = x + p :=
        (minus_strictMono hα).injOn
          (show 1 < x - (j : ℝ) by linarith) (show 1 < x + p by linarith) hm
      exact_mod_cast (show (j : ℝ) = -(p:ℝ) by linarith)
    · rintro rfl
      norm_num
      linarith

theorem gap_zero {α x : ℝ} {p : ℕ} (ha : 0 < α) (hx : 0 < x) (hp : 1 < (p:ℝ))
    (hr : wave α x + wave α (x + p) = p) (j : ℤ) :
    modeGap α x j = 0 ↔ j = 0 ∨ j = -(p:ℤ) := by
  obtain ⟨hp, hm⟩ := modes ha hx hp hr j
  rw [modeGap, ← wave_sq_all ha, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg, ← hp, ← hm]
  exact or_congr (by constructor <;> intro h <;> linarith) (by constructor <;> intro h <;> linarith)

/-- Explicit cutoff: the determinant dominates the weight with a depth-independent
constant once the mode number exceeds the indicated depth-dependent threshold. -/
private theorem gap_large {α x : ℝ} (ha : 0 < α) (hx : 0 < x)
    (j : ℤ) (hj : 16 * (1 + x + wave α x + 1 / Real.tanh α) ≤ |(j : ℝ)|) :
    1 / 4 * (1 + (j : ℝ)^2) ≤ modeGap α x j := by
  have hw := wave_pos ha hx
  have ht := tanh_pos ha
  have hi : 0 < 1 / Real.tanh α := by positivity
  have hk : 1 ≤ |(j : ℝ)| := by linarith
  have hsq : 1 ≤ (j : ℝ)^2 := by nlinarith [sq_abs (j : ℝ)]
  have hq : |x - j| ≤ 2 * |(j : ℝ)| := by
    linarith [abs_sub x (j : ℝ), abs_of_pos hx]
  have hsh : |(j : ℝ) * wave α x| = |(j : ℝ)| * wave α x := by
    rw [abs_mul,abs_of_pos hw]
  have hb : (x - j) * Real.tanh (α * (x - j)) / Real.tanh α ≤
      2 * |(j : ℝ)| * (1 / Real.tanh α) := by
    rw [← mul_div_assoc, mul_one]
    apply div_le_div_of_nonneg_right _ ht.le
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_tanh_lt_one _).le).trans hq
  have hh := mul_le_mul_of_nonneg_left hj (abs_nonneg (j : ℝ))
  rw [← sq, sq_abs] at hh
  unfold modeGap
  linarith only [hh, hsq, hb, (abs_le.mp hsh.le).1, mul_nonneg (abs_nonneg (j:ℝ)) hx.le, mul_nonneg (abs_nonneg (j:ℝ)) hw.le, abs_nonneg (j:ℝ), sq_nonneg (wave α x), mul_nonneg (abs_nonneg (j:ℝ)) hi.le]

/-- The finitely many smaller nonresonant modes also have a positive normalized
minimum. The constant is allowed to depend on the fixed depth and root. -/
theorem uniform {α x : ℝ} {p : ℕ} (ha : 0 < α) (hx : 0 < x) (hp : 1 < (p:ℝ))
    (hr : wave α x + wave α (x + p) = p) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℤ, j ≠ 0 → j ≠ -(p:ℤ) →
      c * (1 + (j : ℝ)^2) ≤ |modeGap α x j| := by
  obtain ⟨N, hN⟩ := exists_int_gt (16 * (1 + x + wave α x + 1 / Real.tanh α))
  have hi : 0 < 1 / Real.tanh α := one_div_pos.mpr (tanh_pos ha)
  have hw := wave_pos ha hx
  have hn : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ N by linarith)
  let S := (Finset.Icc (-N) N).filter (fun j => j ≠ 0 ∧ j ≠ -(p:ℤ))
  have hS : S.Nonempty := by
    refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hn⟩, by constructor <;> omega⟩⟩
  let d (j : ℤ) := |modeGap α x j| / (1 + (j : ℝ)^2)
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image S d hS
  have hne : modeGap α x k ≠ 0 := by
    rw [Ne, gap_zero ha hx hp hr, not_or]
    exact (Finset.mem_filter.mp hk).2
  have hd : 0 < d k := div_pos (abs_pos.mpr hne) (by positivity)
  refine ⟨min (1 / 4) (d k), lt_min (by norm_num) hd, ?_⟩
  intro j hj hj'
  by_cases h : 16 * (1 + x + wave α x + 1 / Real.tanh α) ≤ |(j : ℝ)|
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      ((gap_large ha hx j h).trans (le_abs_self _))
  · have hjN : |j| ≤ N := by
      exact_mod_cast (show |(j : ℝ)| ≤ N by linarith)
    have hm : j ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr (abs_le.mp hjN), hj, hj'⟩
    exact (le_div_iff₀ (by positivity : 0 < 1 + (j : ℝ)^2)).mp
      ((min_le_right _ _).trans (hmin j hm))


def weight (j : ℤ) : ℝ := 1 + |(j:ℝ)|

theorem weight_pos (j : ℤ) : 0 < weight j := by unfold weight; positivity

theorem weighted_gap {a x : ℝ} {p : ℕ} (ha : 0 < a) (hx : 0 < x)
    (hp : 1 < (p:ℝ)) (hr : wave a x + wave a (x+p) = p) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℤ, j ≠ 0 → j ≠ -(p:ℤ) →
      c ≤ |modeGap a x j / weight j ^ 2| := by
  obtain ⟨c,hc,h⟩ := uniform ha hx hp hr
  refine ⟨c/2,by positivity,?_⟩
  intro j hj hk
  rw [abs_div,abs_of_pos (sq_pos_of_pos (weight_pos j)),le_div_iff₀ (sq_pos_of_pos (weight_pos j))]
  have hw : weight j ^ 2 ≤ 2 * (1 + (j:ℝ)^2) := by
    unfold weight
    nlinarith [sq_nonneg (1-|(j:ℝ)|),sq_abs (j:ℝ)]
  linarith [mul_le_mul_of_nonneg_left hw hc.le,h j hj hk]

end HPTBW.AllOp
