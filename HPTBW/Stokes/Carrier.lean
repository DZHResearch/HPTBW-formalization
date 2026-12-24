import HPTBW.Fourier.Wiener
import HPTBW.Foundations.Resonance
import HPTBW.Fourier.Weight
import HPTBW.Fourier.Multipliers

/-!
# Carrier modes in weighted Fourier coordinates

See `Rop_apply` and `unpack_Rop`.
-/

noncomputable section
namespace HPTBW
open Paper

/-- The fundamental cosine in exponentially weighted coordinates. -/
def phi : W := lp.single 1 1 (1 : ℂ) + lp.single 1 (-1) (1 : ℂ)

theorem phi_apply (j : ℤ) : phi j = if j = 1 ∨ j = -1 then 1 else 0 := by
  change (lp.single 1 1 (1:ℂ) : W) j + (lp.single 1 (-1) (1:ℂ) : W) j = _
  by_cases hp : j = 1
  · subst j
    norm_num [lp.single_apply]
  by_cases hm : j = -1
  · subst j
    norm_num [lp.single_apply]
  simp [lp.single_apply, hp, hm]

theorem unpack_phi (j : ℤ) : unpack phi j = if j = 1 ∨ j = -1 then (1/2 : ℂ) else 0 := by
  rw [unpack, phi_apply]
  split
  · next h => rcases h with rfl | rfl <;> norm_num [wt]
  · simp

def mean1 : W →L[ℂ] ℂ :=
  (wt 1 : ℂ)⁻¹ • lp.evalCLM ℂ (fun _ : ℤ => ℂ) 1 1

theorem mean1_apply (f : W) : mean1 f = unpack f 1 := by
  change (wt 1 : ℂ)⁻¹ * f 1 = f 1 / (wt 1 : ℂ)
  rw [div_eq_mul_inv, mul_comm]

theorem symbol_neg (α : ℝ) (j : ℤ) : symbol α (-j) = symbol α j := by
  simp [symbol, Real.tanh_neg]

variable {α : ℝ}

theorem carrier_c₀_sq (ha : 0 < α) : c₀ α ^ 2 = Real.tanh α / α :=
  Real.sq_sqrt (div_pos (tanh_pos ha) ha).le

theorem carrier_c₀_pos (ha : 0 < α) : 0 < c₀ α :=
  Real.sqrt_pos.mpr (div_pos (tanh_pos ha) ha)

theorem carrier_c₀_lt (ha : 0 < α) : c₀ α ^ 2 < 1 := by
  obtain ⟨c, hc, ec⟩ :=
    exists_hasDerivAt_eq_slope Real.tanh (fun r => 1 - Real.tanh r ^ 2)
      ha continuous_tanh.continuousOn (fun r _ => hasDerivAt_tanh r)
  simp only [Real.tanh_zero, sub_zero] at ec
  rw [carrier_c₀_sq ha, ← ec]
  exact sub_lt_self _ (sq_pos_of_pos (tanh_pos hc.1))

theorem carrier_K0_gt_one (ha : 0 < α) : 1 < symbol α 0 / c₀ α ^ 2 := by
  rw [lt_div_iff₀ (sq_pos_of_pos (carrier_c₀_pos ha)), one_mul]
  simpa [symbol] using carrier_c₀_lt ha

private theorem ratio_decreasing {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Real.tanh b / b < Real.tanh a / a := by
  rw [div_lt_div_iff₀ (ha.trans hab) ha, mul_comm (Real.tanh b), mul_comm (Real.tanh a)]
  exact tanh_ratio ha hab

private theorem symbol_two_lt (ha : 0 < α) : symbol α 2 < c₀ α ^ 2 := by
  rw [carrier_c₀_sq ha]
  norm_num [symbol]
  exact ratio_decreasing ha (by linarith)

private theorem symbol_le_two_pos (ha : 0 < α) {j : ℤ} (hj : 2 ≤ j) :
    symbol α j ≤ symbol α 2 := by
  rcases hj.eq_or_lt with h | h
  · exact le_of_eq (congrArg (symbol α) h.symm)
  have hj0 : j ≠ 0 := by omega
  have h' : (2:ℝ) < j := by exact_mod_cast h
  norm_num [symbol, hj0]
  exact (ratio_decreasing (by positivity) (mul_lt_mul_of_pos_left h' ha)).le

/-- A uniform gap on the complement of the two carrier harmonics. The
zero mode is above resonance and all higher modes lie below resonance. -/
theorem carrier_gap (ha : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j : ℤ, j ≠ 1 → j ≠ -1 → δ ≤ |1 - symbol α j / c₀ α ^ 2| := by
  have hpos := sq_pos_of_pos (carrier_c₀_pos ha)
  have ht : symbol α 2 / c₀ α ^ 2 < 1 :=
    (div_lt_one hpos).mpr (symbol_two_lt ha)
  refine ⟨min (symbol α 0 / c₀ α ^ 2 - 1) (1 - symbol α 2 / c₀ α ^ 2),
    lt_min (sub_pos.mpr (carrier_K0_gt_one ha)) (sub_pos.mpr ht), ?_⟩
  intro j hj hk
  by_cases hz : j = 0
  · subst j
    exact (min_le_left _ _).trans (by rw [← neg_sub]; exact neg_le_abs _)
  have hle : symbol α j ≤ symbol α 2 := by
    rcases lt_or_gt_of_ne hz with h | h
    · rw [← symbol_neg α j]
      exact symbol_le_two_pos ha (by omega)
    · exact symbol_le_two_pos ha (by omega)
  exact (min_le_right _ _).trans ((sub_le_sub_left (div_le_div_of_nonneg_right hle hpos.le) 1).trans
    (le_abs_self _))

theorem carrier_ne (ha : 0 < α) {j : ℤ} (hj : j ≠ 1) (hk : j ≠ -1) :
    (1:ℂ) - (symbol α j : ℂ) / (c₀ α : ℂ)^2 ≠ 0 := by
  obtain ⟨δ, hδ, h⟩ := carrier_gap ha
  have hne := abs_pos.mp (hδ.trans_le (h j hj hk))
  exact_mod_cast hne

private def rinv (α : ℝ) (j : ℤ) : ℂ :=
  if j = 1 ∨ j = -1 then 0 else (1 - (symbol α j : ℂ) / (c₀ α : ℂ)^2)⁻¹

private theorem rinv_bound (ha : 0 < α) : ∃ C : ℝ, ∀ j, ‖rinv α j‖ ≤ C := by
  obtain ⟨δ, hδ, h⟩ := carrier_gap ha
  refine ⟨δ⁻¹, ?_⟩
  intro j
  unfold rinv
  split
  · rw [norm_zero]
    positivity
  · next hj =>
    have he : (1:ℂ) - (symbol α j : ℂ) / (c₀ α : ℂ)^2 =
        ((1 - symbol α j / c₀ α ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [he, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    simpa only [one_div] using one_div_le_one_div_of_le hδ (h j (not_or.mp hj).1 (not_or.mp hj).2)

/-- Invert the scalar linearized traveling-wave equation off the carrier.
Only positive depths are used. -/
def Rop (α : ℝ) : W →L[ℂ] W :=
  if ha : 0 < α then multiplier (rinv α) (rinv_bound ha).choose_spec else 0

theorem Rop_apply (ha : 0 < α) (f : W) (j : ℤ) :
    Rop α f j = if j = 1 ∨ j = -1 then 0
      else f j / (1 - (symbol α j : ℂ) / (c₀ α : ℂ)^2) := by
  rw [Rop, dite_eq_left ha, multiplier_apply, rinv]
  split
  · exact zero_mul _
  · rw [div_eq_mul_inv (f j), mul_comm]

theorem unpack_Rop (ha : 0 < α) (f : W) (j : ℤ) :
    unpack (Rop α f) j = if j = 1 ∨ j = -1 then 0
      else unpack f j / (1 - (symbol α j : ℂ) / (c₀ α : ℂ)^2) := by
  rw [unpack, Rop_apply ha]
  split
  · exact zero_div _
  · exact div_right_comm _ _ _

end HPTBW

