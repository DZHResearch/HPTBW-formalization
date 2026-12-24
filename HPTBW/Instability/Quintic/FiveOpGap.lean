import HPTBW.Instability.Quintic.FiveBase
import HPTBW.Reduction.Gap
import HPTBW.Stokes.Harmonic

/-! Third collision. The nonresonant determinant, after division by q²,
is bounded away from zero over all other integer Fourier indices. -/
noncomputable section
namespace HPTBW.Five
private theorem modes3 {α x : ℝ} (hα : 0 < α) (hx : 0 < x) (hx' : x < 1)
    (he : wave α x + wave α (x + 3) = 3) (j : ℤ) :
    (x - j + wave α (x - j) = x + wave α x ↔ j = 0) ∧
    (x - j - wave α (x - j) = x + wave α x ↔ j = -3) := by
  have hu := wave_pos hα hx
  constructor
  · constructor
    · intro h
      rcases lt_trichotomy j 0 with hj | hj | hj
      · have hn : (j : ℝ) < 0 := by exact_mod_cast hj
        linarith [wave_mono hα hx (show x < x - j by linarith)]
      · exact hj
      · have hp : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
        have hq : 0 < -(x - j) := by linarith
        rw [← wave_neg α (x - j)] at h
        rcases lt_trichotomy (-(x - j)) 1 with h₁ | h₁ | h₁
        · linarith [wave_mono hα hq h₁, wave_one hα]
        · rw [h₁, wave_one hα] at h
          linarith
        · linarith [wave_lt_self hα h₁]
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
      have hm : x - (j : ℝ) - wave α (x - j) = x + 3 - wave α (x + 3) := by linarith
      have eq : x - (j : ℝ) = x + 3 :=
        (minus_strictMono hα).injOn
          (show 1 < x - (j : ℝ) by linarith) (show 1 < x + 3 by linarith) hm
      exact_mod_cast (show (j : ℝ) = -3 by linarith)
    · rintro rfl
      norm_num
      linarith

theorem gapZero3 {α x : ℝ} (ha : 0 < α) (hx : 0 < x) (hx' : x < 1)
    (hr : wave α x + wave α (x + 3) = 3) (j : ℤ) :
    modeGap α x j = 0 ↔ j = 0 ∨ j = -3 := by
  obtain ⟨hp, hm⟩ := modes3 ha hx hx' hr j
  rw [modeGap, ← wave_sq_all ha, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg, ← hp, ← hm]
  exact or_congr (by constructor <;> intro h <;> linarith) (by constructor <;> intro h <;> linarith)

private theorem wave_lt_one {α x : ℝ} (ha : 0 < α) (hx : 0 < x) (hx' : x < 1) :
    wave α x < 1 := by
  simpa [wave_one ha] using wave_mono ha hx (show x < 1 by linarith)

/-- Explicit cutoff: the determinant dominates the weight with a depth-independent
constant once the mode number exceeds the indicated depth-dependent threshold. -/
private theorem gapLarge3 {α x : ℝ} (ha : 0 < α) (hx : 0 < x) (hx' : x < 1)
    (j : ℤ) (hj : 8 * (1 + 1 / Real.tanh α) ≤ |(j : ℝ)|) :
    1 / 4 * (1 + (j : ℝ)^2) ≤ modeGap α x j := by
  have ht := tanh_pos ha
  have hi : 0 < 1 / Real.tanh α := by positivity
  have hk : 1 ≤ |(j : ℝ)| := by linarith
  have hsq : 1 ≤ (j : ℝ)^2 := by nlinarith [sq_abs (j : ℝ)]
  have hq : |x - j| ≤ 2 * |(j : ℝ)| := by
    linarith [abs_sub x (j : ℝ), abs_of_pos hx]
  have hsh : |(j : ℝ) * wave α x| ≤ |(j : ℝ)| := by
    rw [abs_mul, abs_of_pos (wave_pos ha hx)]
    exact mul_le_of_le_one_right (abs_nonneg _) (wave_lt_one ha hx hx').le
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
  linarith only [hh, hsq, hb, (abs_le.mp hsh).1, sq_nonneg (wave α x)]

/-- The finitely many smaller nonresonant modes also have a positive normalized
minimum. The constant is allowed to depend on the fixed depth and root. -/
private theorem uniform3 {α x : ℝ} (ha : 0 < α) (hx : 0 < x) (hx' : x < 1)
    (hr : wave α x + wave α (x + 3) = 3) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℤ, j ≠ 0 → j ≠ -3 →
      c * (1 + (j : ℝ)^2) ≤ |modeGap α x j| := by
  obtain ⟨N, hN⟩ := exists_int_gt (8 * (1 + 1 / Real.tanh α))
  have hi : 0 < 1 / Real.tanh α := one_div_pos.mpr (tanh_pos ha)
  have hn : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ N by linarith)
  let S := (Finset.Icc (-N) N).filter (fun j => j ≠ 0 ∧ j ≠ -3)
  have hS : S.Nonempty := by
    refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hn⟩, by norm_num⟩⟩
  let d (j : ℤ) := |modeGap α x j| / (1 + (j : ℝ)^2)
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image S d hS
  have hne : modeGap α x k ≠ 0 := by
    rw [Ne, gapZero3 ha hx hx' hr, not_or]
    exact (Finset.mem_filter.mp hk).2
  have hd : 0 < d k := div_pos (abs_pos.mpr hne) (by positivity)
  refine ⟨min (1 / 4) (d k), lt_min (by norm_num) hd, ?_⟩
  intro j hj hj'
  by_cases h : 8 * (1 + 1 / Real.tanh α) ≤ |(j : ℝ)|
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      ((gapLarge3 ha hx hx' j h).trans (le_abs_self _))
  · have hjN : |j| ≤ N := by
      exact_mod_cast (show |(j : ℝ)| ≤ N by linarith)
    have hm : j ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr (abs_le.mp hjN), hj, hj'⟩
    exact (le_div_iff₀ (by positivity : 0 < 1 + (j : ℝ)^2)).mp
      ((min_le_right _ _).trans (hmin j hm))


theorem qNonzero {x : ℝ} (hx : 0 < x) (hx' : x < 1) (j : ℤ) :
    x - 1 - (j:ℝ) ≠ 0 := by
  rcases le_or_gt j (-1) with h|h
  · have : (j:ℝ) ≤ -1 := by exact_mod_cast h
    linarith
  · have : (0:ℝ) ≤ j := by exact_mod_cast (show 0 ≤ j by omega)
    linarith

def diagGap (α x : ℝ) (j : ℤ) :=
  let q := x - 1 - (j:ℝ)
  scaledK α q - ((x + wave α x)/q-1)^2

theorem off_gap {α x : ℝ} (ha : 0 < α) (hx : 0 < x) (hx' : x < 1)
    (hr : wave α x + wave α (x + 3) = 3) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℤ, j ≠ -1 → j ≠ -4 → c ≤ |diagGap α x j| := by
  obtain ⟨c,hc,hb⟩ := uniform3 ha hx hx' hr
  refine ⟨c/2,by positivity,fun j h1 h4 => ?_⟩
  have hj := hb (j+1) (by omega) (by omega)
  have hq := qNonzero hx hx' j
  have ht := tanh_pos ha
  have he : modeGap α x (j+1) = -diagGap α x j * (x-1-(j:ℝ))^2 := by
    unfold modeGap diagGap scaledK
    rw [show x-((j+1:ℤ):ℝ) = x-1-(j:ℝ) by push_cast; ring]
    dsimp only
    field_simp
    ring
  have hsq : (x-1-(j:ℝ))^2 ≤ 2 * (1 + ((j+1:ℤ):ℝ)^2) := by
    push_cast
    nlinarith [sq_nonneg (x+((j:ℝ)+1)),mul_pos hx (sub_pos.mpr hx')]
  rw [he, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (x-1-(j:ℝ)))] at hj
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hq)
  linarith [mul_le_mul_of_nonneg_left hsq hc.le]

theorem off_ne {α x : ℝ} (ha : 0 < α) (hx : 0 < x) (hx' : x < 1)
    (hr : wave α x + wave α (x + 3) = 3) (j : ℤ) (h1 : j ≠ -1) (h4 : j ≠ -4) :
    diagGap α x j ≠ 0 := by
  obtain ⟨_,hp,h⟩ := off_gap ha hx hx' hr
  exact abs_pos.mp (hp.trans_le (h j h1 h4))

theorem q_ne {a : ℝ} (ha : 0 < a) (_hx : 1/2 < P3.loc a) (j : ℤ) :
    q0 a j ≠ 0 :=
  qNonzero (P3.loc_spec ha).1.1 (P3.loc_spec ha).1.2 j

theorem denom {a : ℝ} (ha : 0 < a) (_hx : 1/2 < P3.loc a) (j : ℤ)
    (hj : ¬ (j = -1 ∨ j = -4)) :
    scaledK a (q0 a j) - (1-s0 a/q0 a j)^2 ≠ 0 := by
  obtain ⟨⟨hx,hx'⟩,he⟩ := P3.loc_spec ha
  have e := off_ne ha hx hx' (sub_eq_zero.mp he) j (not_or.mp hj).1 (not_or.mp hj).2
  rw [show (1-s0 a/q0 a j)^2 = (s0 a/q0 a j - 1)^2 by ring]
  exact e

end HPTBW.Five
