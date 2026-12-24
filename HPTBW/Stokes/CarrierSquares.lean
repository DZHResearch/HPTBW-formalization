import HPTBW.Fourier.WeightedConv
import HPTBW.Stokes.Carrier
import HPTBW.Stokes.Harmonic

/-!
# Second harmonics of the squared carrier

See `unpack_R_square_two` and `unpack_R_square_neg_two`.
-/

noncomputable section
namespace HPTBW

/-- Multiplication by the fundamental cosine shifts indices in both directions. -/
theorem unpack_wc_phi (v : W) (j : ℤ) :
    unpack (wc phi v) j = (unpack v (j-1) + unpack v (j+1))/2 := by
  rw [wc_comm, unpack_wc, tsum_eq_sum (s := ({1, -1} : Finset ℤ))]
  · norm_num [Finset.sum_insert, unpack_phi, sub_neg_eq_add]
    ring
  · intro k hk
    have hk' : ¬ (k = 1 ∨ k = -1) := by simpa using hk
    rw [unpack_phi, ite_eq_right hk', mul_zero]

theorem unpack_square (j : ℤ) :
    unpack (wc phi phi) j =
      if j = 0 then (1/2 : ℂ) else if j = 2 ∨ j = -2 then (1/4 : ℂ) else 0 := by
  rw [unpack_wc_phi, unpack_phi, unpack_phi]
  split_ifs <;> first | omega | norm_num

private theorem square_smul (j : ℤ) :
    unpack ((3/2 : ℂ) • wc phi phi) j = (3/2 : ℂ) * unpack (wc phi phi) j := by
  simp only [unpack, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc]

variable {α : ℝ}

theorem carrier_symbol_two (ha : 0 < α) :
    Paper.symbol α 2 / Paper.c₀ α ^ 2 = scaledK α 2 := by
  rw [carrier_c₀_sq ha]
  have ht := tanh_pos ha
  norm_num [Paper.symbol, scaledK]
  field_simp

/-- The true second Fourier coefficient from the bounded inverse agrees
with the coefficient obtained from the two scalar harmonic equations. -/
theorem unpack_R_square_two (ha : 0 < α) :
    unpack (Rop α ((3/2 : ℂ) • wc phi phi)) 2 = (harmonicE α : ℂ) := by
  have hv := ((harmonic_iff ha (harmonicE α) (harmonicE α-1/4)).mpr ⟨rfl, rfl⟩).2
  have he : (3/2:ℝ) * (1/4) =
      harmonicE α * (1 - Paper.symbol α 2 / Paper.c₀ α ^ 2) := by
    rw [carrier_symbol_two ha]
    linarith
  rw [unpack_Rop ha, ite_eq_right (by norm_num), square_smul, unpack_square,
    ite_eq_right (by norm_num), ite_eq_left (by norm_num)]
  apply (div_eq_iff (carrier_ne ha (by norm_num) (by norm_num))).mpr
  simpa only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_one, Complex.ofReal_ofNat] using congrArg Complex.ofReal he

theorem unpack_R_square_neg_two (ha : 0 < α) :
    unpack (Rop α ((3/2 : ℂ) • wc phi phi)) (-2) = (harmonicE α : ℂ) := by
  rw [← unpack_R_square_two ha, unpack_Rop ha, unpack_Rop ha, symbol_neg]
  norm_num [square_smul, unpack_square]

end HPTBW

