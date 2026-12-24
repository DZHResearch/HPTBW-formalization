import HPTBW.Instability.Quintic.FiveRaw

/-!
# Stationary coefficient identities (p = 3)

See `stat3` and `stat4`.
-/
noncomputable section
namespace HPTBW.Five
open Raw Paper

theorem tanhPlus (a b : ℝ) :
    Real.tanh (a+b) = (Real.tanh a + Real.tanh b)/(Real.tanh a * Real.tanh b+1) := by
  have hm : |Real.tanh a * Real.tanh b| < 1 := by
    rw [abs_mul]
    calc
      _ ≤ |Real.tanh a| * 1 := mul_le_mul_of_nonneg_left (Real.abs_tanh_lt_one b).le (abs_nonneg _)
      _ < 1 := by rw [mul_one]; exact Real.abs_tanh_lt_one a
  apply (eq_div_iff (show Real.tanh a * Real.tanh b + 1 ≠ 0 by linarith [(abs_lt.mp hm).1])).mpr
  simp only [Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos a).ne', (Real.cosh_pos b).ne', (Real.cosh_pos (a+b)).ne']
  rw [Real.cosh_add, Real.sinh_add]
  ring

theorem stat0 (a : ℝ) (ha : 0 < a) : stat a 0 = v10 a := by
  simp [stat,symbol,carrier_c₀_sq ha,v10,v9,t,div_eq_mul_inv]

private theorem stat_pos (a : ℝ) (ha : 0 < a) (j : ℤ) (hj : j ≠ 0) : stat a j = scaledK a j := by
  have ht := tanh_pos ha
  have h : (j:ℝ) ≠ 0 := by exact_mod_cast hj
  rw [stat,symbol,ite_eq_right hj,carrier_c₀_sq ha,scaledK]
  field_simp

private theorem th2 (a : ℝ) : Real.tanh (a*2) = v23 a := by
  rw [mul_two,tanhPlus]
  norm_num [v23,v22,v21,v20,v19,v18,v17,v0,t,div_eq_mul_inv]

private theorem th3 (a : ℝ) : Real.tanh (a*3) = v56 a := by
  rw [show a*3 = a*2+a by ring,tanhPlus,th2]
  norm_num only [v56,v55,v54,v53,v52,v0,t,div_eq_mul_inv,Int.cast_one]

private theorem th4 (a : ℝ) : Real.tanh (a*4) = v107 a := by
  rw [show a*4 = a*3+a by ring,tanhPlus,th3]
  norm_num only [v107,v106,v105,v104,v103,v0,t,div_eq_mul_inv,Int.cast_one]

theorem stat2 (a : ℝ) (ha : 0 < a) : stat a 2 = v26 a := by
  rw [stat_pos a ha _ (by decide),scaledK]
  push_cast
  rw [th2]
  norm_num only [v26,v25,v24,t,v1,Int.cast_ofNat,div_eq_mul_inv]

theorem stat3 (a : ℝ) (ha : 0 < a) : stat a 3 = v60 a := by
  rw [stat_pos a ha _ (by decide),scaledK]
  push_cast
  rw [th3]
  norm_num only [v60,v59,v58,t,v57,Int.cast_ofNat,div_eq_mul_inv]

theorem stat4 (a : ℝ) (ha : 0 < a) : stat a 4 = v110 a := by
  rw [stat_pos a ha _ (by decide),scaledK]
  push_cast
  rw [th4]
  norm_num only [v110,v109,v108,t,v41,Int.cast_ofNat,div_eq_mul_inv]

end HPTBW.Five
