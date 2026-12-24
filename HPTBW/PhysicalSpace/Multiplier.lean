import HPTBW.Fourier.Weak
import HPTBW.Fourier.CircleProduct
import HPTBW.Fourier.SmoothCircle
import HPTBW.Foundations.Collision

/-!
# Periodic dispersion operators and their Fourier symbols

See `K` and `K_cf`.
-/
noncomputable section
namespace HPTBW.Physical
open MeasureTheory AddCircle

theorem continuous_rep {f g : L} (h : WeakD f g) : ∃! u : Fn, emb u = f := by
  have hs := sob_abs (sob_of_weak h)
  refine ⟨syn (fourierCoeff f), extL (fun j => ?_), ?_⟩
  · rw [cf_emb, cf_syn hs]
  intro y hy
  apply cf_inj
  funext j
  rw [cf_syn hs, ← cf_emb, hy]

theorem disp_exists (α μ : ℝ) (f : L) : ∃ g : L, ∀ j : ℤ,
    fourierCoeff g j = (Real.tanh (α*(j+μ)) : ℂ) * fourierCoeff f j := by
  apply realize_L
  refine (hasSum_sq_fourierCoeff f).summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_
  intro j
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_tanh_lt_one _).le

def disp (α μ : ℝ) (f : L) : L := (disp_exists α μ f).choose
theorem disp_cf (α μ : ℝ) (f : L) (j : ℤ) :
    fourierCoeff (disp α μ f) j = (Real.tanh (α*(j+μ)) : ℂ) * fourierCoeff f j :=
  (disp_exists α μ f).choose_spec j

def K (α : ℝ) (f : Fn) := syn (fun j => (Paper.symbol α j : ℂ) * cf f j)

theorem K_cf {α : ℝ} (ha : 0 < α) {f : Fn} (hf : Smooth f) (j : ℤ) :
    cf (K α f) j = (Paper.symbol α j : ℂ) * cf f j := by
  apply cf_syn
  have h : Summable (fun j => ‖cf f j‖) := by simpa using (smooth_iff f).mp hf 0
  refine (h.mul_left (1+α⁻¹)).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro k
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  by_cases hk : k = 0
  · simp [Paper.symbol, hk, ha.le]
  have hl : 1 ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk
  rw [Paper.symbol, ite_eq_right hk, abs_div, abs_mul, abs_of_pos ha]
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  rw [← one_div]
  exact div_le_div₀ zero_le_one (Real.abs_tanh_lt_one _).le ha
    (le_mul_of_one_le_right ha.le hl)

end HPTBW.Physical
