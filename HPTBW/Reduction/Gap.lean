import HPTBW.Foundations.Resonance

/-!
# Inverting the shifted blocks away from resonance

See `blockInv_shiftedBlock` and `blockInv_bound`.
-/

noncomputable section
namespace HPTBW

/-- Determinant of sI − H₀(q) for q = x − j, s = x + wave α x. -/
def modeGap (α x : ℝ) (j : ℤ) :=
  (x + wave α x - (x - j))^2 - (x - j) * Real.tanh (α * (x - j)) / Real.tanh α

theorem wave_sq_all {α : ℝ} (ha : 0 < α) (q : ℝ) :
    wave α q ^ 2 = q * Real.tanh (α * q) / Real.tanh α := by
  rcases lt_trichotomy q 0 with h | h | h
  · simpa only [wave_neg, mul_neg, Real.tanh_neg, neg_mul, neg_neg] using
      wave_sq ha (neg_pos.mpr h)
  · simp [h, wave_zero]
  · exact wave_sq ha h

theorem modeGap_zero_iff {α x : ℝ} (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2)
    (hr : wave α x + wave α (x + 2) = 2) (j : ℤ) :
    modeGap α x j = 0 ↔ j = 0 ∨ j = -2 := by
  obtain ⟨hp, hm⟩ := modes ha hx hx' hr j
  rw [modeGap, ← wave_sq_all ha, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg, ← hp, ← hm]
  exact or_congr (by constructor <;> intro h <;> linarith) (by constructor <;> intro h <;> linarith)

private theorem wave_lt_one {α x : ℝ} (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2) :
    wave α x < 1 := by
  simpa [wave_one ha] using wave_mono ha hx (show x < 1 by linarith)

/-- Explicit cutoff: the determinant dominates the weight with a depth-independent
constant once the mode number exceeds the indicated depth-dependent threshold. -/
theorem modeGap_large {α x : ℝ} (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2)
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
theorem uniform_gap {α x : ℝ} (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2)
    (hr : wave α x + wave α (x + 2) = 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℤ, j ≠ 0 → j ≠ -2 →
      c * (1 + (j : ℝ)^2) ≤ |modeGap α x j| := by
  obtain ⟨N, hN⟩ := exists_int_gt (8 * (1 + 1 / Real.tanh α))
  have hi : 0 < 1 / Real.tanh α := one_div_pos.mpr (tanh_pos ha)
  have hn : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ N by linarith)
  let S := (Finset.Icc (-N) N).filter (fun j => j ≠ 0 ∧ j ≠ -2)
  have hS : S.Nonempty := by
    refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hn⟩, by norm_num⟩⟩
  let d (j : ℤ) := |modeGap α x j| / (1 + (j : ℝ)^2)
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image S d hS
  have hne : modeGap α x k ≠ 0 := by
    rw [Ne, modeGap_zero_iff ha hx hx' hr, not_or]
    exact (Finset.mem_filter.mp hk).2
  have hd : 0 < d k := div_pos (abs_pos.mpr hne) (by positivity)
  refine ⟨min (1 / 4) (d k), lt_min (by norm_num) hd, ?_⟩
  intro j hj hj'
  by_cases h : 8 * (1 + 1 / Real.tanh α) ≤ |(j : ℝ)|
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      ((modeGap_large ha hx hx' j h).trans (le_abs_self _))
  · have hjN : |j| ≤ N := by
      exact_mod_cast (show |(j : ℝ)| ≤ N by linarith)
    have hm : j ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr (abs_le.mp hjN), hj, hj'⟩
    exact (le_div_iff₀ (by positivity : 0 < 1 + (j : ℝ)^2)).mp
      ((min_le_right _ _).trans (hmin j hm))

private theorem entry_bound {j g a c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hg : c * (1 + j^2) ≤ |g|) (ha : |a| ≤ D * (1 + |j|)) :
    (1 + |j|) * |a / g| ≤ 2 * D / c := by
  have hg' : 0 < |g| := lt_of_lt_of_le (by positivity) hg
  have hs : (1 + |j|)^2 ≤ 2 * (1 + j^2) := by
    nlinarith [sq_nonneg (1 - |j|), sq_abs j]
  rw [abs_div, ← mul_div_assoc, div_le_div_iff₀ hg' hc]
  calc
    _ ≤ (1 + |j|) * (D * (1 + |j|)) * c := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by positivity)) hc.le
    _ = D * c * (1 + |j|)^2 := by ring
    _ ≤ D * c * (2 * (1 + j^2)) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 2 * D * (c * (1 + j^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity)

/-- Action of the real matrix with diagonal entries a, upper entry b, lower entry d. -/
def blockApply (a b d : ℝ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (a * v.1 + b * v.2, d * v.1 + a * v.2)

/-- sI − H₀(x−j) acting on a complex Fourier coefficient. -/
def shiftedBlock (α x : ℝ) (j : ℤ) (v : ℂ × ℂ) : ℂ × ℂ :=
  blockApply (x + wave α x - (x - j)) (x - j) (Real.tanh (α * (x - j)) / Real.tanh α) v

/-- Adjugate divided by the determinant, used on j ≠ 0, −2. -/
def blockInv (α x : ℝ) (j : ℤ) (v : ℂ × ℂ) : ℂ × ℂ :=
  blockApply ((x + wave α x - (x - j)) / modeGap α x j)
    (-(x - j) / modeGap α x j)
    (-(Real.tanh (α * (x - j)) / Real.tanh α) / modeGap α x j) v

private theorem block_inverse {a b d g : ℝ} (h : g = a^2 - b*d) (hg : g ≠ 0)
    (v : ℂ × ℂ) :
    blockApply a b d (blockApply (a/g) (-b/g) (-d/g) v) = v ∧
    blockApply (a/g) (-b/g) (-d/g) (blockApply a b d v) = v := by
  have hn : (g:ℂ) ≠ 0 := by exact_mod_cast hg
  constructor <;> apply Prod.ext <;> simp only [blockApply]
    <;> push_cast <;> field_simp [hn] <;> rw [h] <;> push_cast <;> ring

theorem shiftedBlock_blockInv {α x : ℝ} (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2)
    (hr : wave α x + wave α (x + 2) = 2)
    (j : ℤ) (hj : j ≠ 0) (hj' : j ≠ -2) (v : ℂ × ℂ) :
    shiftedBlock α x j (blockInv α x j v) = v := by
  have hne : modeGap α x j ≠ 0 := fun h =>
    ((modeGap_zero_iff ha hx hx' hr j).mp h).elim hj hj'
  unfold shiftedBlock blockInv
  exact (block_inverse (a := x + wave α x - (x - j)) (b := x - j)
    (d := Real.tanh (α * (x - j)) / Real.tanh α) (by rw [modeGap, mul_div_assoc]) hne v).1

theorem blockInv_shiftedBlock {α x : ℝ} (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2)
    (hr : wave α x + wave α (x + 2) = 2)
    (j : ℤ) (hj : j ≠ 0) (hj' : j ≠ -2) (v : ℂ × ℂ) :
    blockInv α x j (shiftedBlock α x j v) = v := by
  have hne : modeGap α x j ≠ 0 := fun h =>
    ((modeGap_zero_iff ha hx hx' hr j).mp h).elim hj hj'
  unfold shiftedBlock blockInv
  exact (block_inverse (a := x + wave α x - (x - j)) (b := x - j)
    (d := Real.tanh (α * (x - j)) / Real.tanh α) (by rw [modeGap, mul_div_assoc]) hne v).2

private theorem blockApply_est {R A a b d : ℝ} (hR : 0 ≤ R)
    (ha : R*|a| ≤ A) (hb : R*|b| ≤ A) (hd : R*|d| ≤ A) (v : ℂ × ℂ) :
    R * (‖(blockApply a b d v).1‖ + ‖(blockApply a b d v).2‖) ≤
      (2*A)*(‖v.1‖+‖v.2‖) := by
  have h := mul_le_mul_of_nonneg_left
    (add_le_add (norm_add_le ((a:ℂ)*v.1) ((b:ℂ)*v.2))
                (norm_add_le ((d:ℂ)*v.1) ((a:ℂ)*v.2))) hR
  refine h.trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  linarith only [mul_le_mul_of_nonneg_right ha (norm_nonneg v.1),
    mul_le_mul_of_nonneg_right ha (norm_nonneg v.2),
    mul_le_mul_of_nonneg_right hb (norm_nonneg v.2),
    mul_le_mul_of_nonneg_right hd (norm_nonneg v.1)]

theorem blockInv_bound {α x : ℝ} (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2)
    (hr : wave α x + wave α (x + 2) = 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℤ, j ≠ 0 → j ≠ -2 → ∀ v : ℂ × ℂ,
      (1 + |(j:ℝ)|) * (‖(blockInv α x j v).1‖ + ‖(blockInv α x j v).2‖) ≤
        C * (‖v.1‖ + ‖v.2‖) := by
  obtain ⟨c,hc,hg⟩ := uniform_gap ha hx hx' hr
  let D := 1 + 1 / Real.tanh α
  have ht := tanh_pos ha
  have hi : 0 < 1 / Real.tanh α := by positivity
  have hD : 0 < D := by unfold D; positivity
  refine ⟨2*(2*D/c),by positivity,?_⟩
  intro j hj hk v
  have h₁ : 1 + |(j:ℝ)| ≤ D*(1+|(j:ℝ)|) :=
    le_mul_of_one_le_left (by positivity) (by unfold D; linarith)
  apply blockApply_est (by positivity)
  · apply entry_bound hc hD (hg j hj hk)
    apply le_trans _ h₁
    rw [show x + wave α x - (x - ↑j) = wave α x + j by ring]
    exact (abs_add_le _ _).trans (by rw [abs_of_pos (wave_pos ha hx)]; linarith [wave_lt_one ha hx hx'])
  · apply entry_bound hc hD (hg j hj hk)
    rw [abs_neg]
    linarith [abs_sub x (j:ℝ), abs_of_pos hx]
  · apply entry_bound hc hD (hg j hj hk)
    rw [abs_neg, abs_div,abs_of_pos ht]
    have h := div_le_div_of_nonneg_right (Real.abs_tanh_lt_one (α*(x-j))).le ht.le
    exact h.trans ((show 1 / Real.tanh α ≤ D by unfold D; linarith).trans
      (le_mul_of_one_le_right hD.le (by simp)))
end HPTBW

