import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Absolute summability and convolution bounds

See `norm_convL_le` and `opNorm_convL_le`.
-/

noncomputable section
namespace HPTBW
/-- Complex absolutely summable Fourier coefficients, indexed by all integers. -/
abbrev Wiener := lp (fun _ : ℤ => ℂ) 1

theorem wiener_hasSum_norm (u : Wiener) : HasSum (fun j => ‖u j‖) ‖u‖ := by
  simpa using lp.hasSum_norm (by simp) u

section Kernel

variable (coeff : ℤ → ℤ → ℂ) (h : ∀ j k, ‖coeff j k‖ ≤ 1)

private theorem shifted_hasSum (u : Wiener) (k : ℤ) :
    HasSum (fun j => ‖u (j-k)‖) ‖u‖ :=
  (Equiv.subRight k).hasSum_iff.mpr (wiener_hasSum_norm u)

include h in
private theorem shift_bound (u : Wiener) (j k : ℤ) :
    ‖coeff j k * u (j-k)‖ ≤ ‖u (j-k)‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (h j k)

/-- The weighted translate at displacement k. -/
private def shiftK (h : ∀ j k, ‖coeff j k‖ ≤ 1) (k : ℤ) (u : Wiener) : Wiener :=
  ⟨fun j => coeff j k * u (j-k), by
    apply memℓp_gen
    simpa using (Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => shift_bound coeff h u j k)
      (shifted_hasSum u k).summable)⟩

private theorem shiftK_le (k : ℤ) (u : Wiener) : ‖shiftK coeff h k u‖ ≤ ‖u‖ :=
  hasSum_le (fun j => shift_bound coeff h u j k)
    (wiener_hasSum_norm (shiftK coeff h k u)) (shifted_hasSum u k)

private def terms (u v : Wiener) (k : ℤ) : Wiener := v k • shiftK coeff h k u

private theorem terms_bound (u v : Wiener) (k : ℤ) : ‖terms coeff h u v k‖ ≤ ‖u‖ * ‖v k‖ := by
  rw [terms, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (shiftK_le coeff h k u) (norm_nonneg _)

private theorem terms_abs (u v : Wiener) :
    Summable (fun k => ‖terms coeff h u v k‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (terms_bound coeff h u v)
    ((wiener_hasSum_norm v).summable.mul_left ‖u‖)

private theorem terms_sum (u v : Wiener) : Summable (terms coeff h u v) :=
  (terms_abs coeff h u v).of_norm

private def productK (u v : Wiener) : Wiener := ∑' k, terms coeff h u v k

private theorem productK_norm (u v : Wiener) : ‖productK coeff h u v‖ ≤ ‖u‖ * ‖v‖ :=
  (norm_tsum_le_tsum_norm (terms_abs coeff h u v)).trans <|
    hasSum_le (terms_bound coeff h u v) (terms_abs coeff h u v).hasSum
      ((wiener_hasSum_norm v).mul_left ‖u‖)

private theorem productK_apply (u v : Wiener) (j : ℤ) :
    productK coeff h u v j = ∑' k : ℤ, coeff j k * u (j-k) * v k := by
  let ev := lp.evalCLM ℂ (fun _ : ℤ => ℂ) 1 j
  change ev (∑' k, terms coeff h u v k) = _
  rw [ev.map_tsum (terms_sum coeff h u v)]
  apply tsum_congr
  intro k
  exact mul_comm (v k) (coeff j k * u (j-k))

include h in
theorem summable_norm_convK (u v : Wiener) (j : ℤ) :
    Summable (fun k : ℤ => ‖coeff j k * u (j-k) * v k‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ ((wiener_hasSum_norm v).summable.mul_left ‖u‖)
  intro k
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((shift_bound coeff h u j k).trans (lp.norm_apply_le_norm one_ne_zero u _)) (norm_nonneg _)

include h in
theorem summable_convK (u v : Wiener) (j : ℤ) :
    Summable (fun k : ℤ => coeff j k * u (j-k) * v k) :=
  (summable_norm_convK coeff h u v j).of_norm

private def productBilin : Wiener →ₗ[ℂ] Wiener →ₗ[ℂ] Wiener :=
  LinearMap.mk₂ ℂ (productK coeff h)
    (by
      intro x y v
      apply lp.ext
      funext j
      simp only [lp.coeFn_add, Pi.add_apply, productK_apply, mul_add, add_mul]
      exact (summable_convK coeff h x v j).tsum_add (summable_convK coeff h y v j))
    (by
      intro a u v
      apply lp.ext
      funext j
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, productK_apply]
      rw [← (summable_convK coeff h u v j).tsum_mul_left a]
      apply tsum_congr
      intro k
      ac_rfl)
    (by
      intro u x y
      apply lp.ext
      funext j
      simp only [lp.coeFn_add, Pi.add_apply, productK_apply, mul_add]
      exact (summable_convK coeff h u x j).tsum_add (summable_convK coeff h u y j))
    (by
      intro a u v
      apply lp.ext
      funext j
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, productK_apply]
      rw [← (summable_convK coeff h u v j).tsum_mul_left a]
      apply tsum_congr
      intro k
      ac_rfl)

/-- Convolution with a contractive two-index kernel, as a continuous bilinear map. -/
def convK : Wiener →L[ℂ] Wiener →L[ℂ] Wiener :=
  (productBilin coeff h).mkContinuous₂ 1 (fun u v => by
    rw [one_mul]
    exact productK_norm coeff h u v)

theorem convK_apply (u v : Wiener) (j : ℤ) :
    convK coeff h u v j = ∑' k : ℤ, coeff j k * u (j-k) * v k :=
  productK_apply coeff h u v j

theorem norm_convK_le (u v : Wiener) :
    ‖convK coeff h u v‖ ≤ ‖u‖ * ‖v‖ :=
  productK_norm coeff h u v

theorem opNorm_convK_le : ‖convK coeff h‖ ≤ 1 :=
  (productBilin coeff h).mkContinuous₂_norm_le zero_le_one (fun u v => by
    rw [one_mul]
    exact productK_norm coeff h u v)

end Kernel

private theorem unitKernel_le (j k : ℤ) : ‖(fun _ _ : ℤ => (1 : ℂ)) j k‖ ≤ 1 := by simp

/-- Ordinary convolution on the unweighted Wiener algebra. -/
def convL : Wiener →L[ℂ] Wiener →L[ℂ] Wiener :=
  convK (fun _ _ => 1) unitKernel_le

theorem convL_apply (u v : Wiener) (j : ℤ) :
    convL u v j = ∑' k : ℤ, u (j-k) * v k := by
  simp only [convL, convK_apply, one_mul]

theorem summable_norm_convL (u v : Wiener) (j : ℤ) :
    Summable (fun k : ℤ => ‖u (j-k) * v k‖) := by
  simpa only [one_mul] using summable_norm_convK (fun _ _ => 1) unitKernel_le u v j

theorem summable_convL (u v : Wiener) (j : ℤ) :
    Summable (fun k : ℤ => u (j-k) * v k) :=
  (summable_norm_convL u v j).of_norm

theorem norm_convL_le (u v : Wiener) : ‖convL u v‖ ≤ ‖u‖ * ‖v‖ :=
  norm_convK_le (fun _ _ => 1) unitKernel_le u v

theorem opNorm_convL_le : ‖convL‖ ≤ 1 :=
  opNorm_convK_le (fun _ _ => 1) unitKernel_le

end HPTBW

