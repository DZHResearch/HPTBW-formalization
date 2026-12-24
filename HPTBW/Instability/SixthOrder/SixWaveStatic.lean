import HPTBW.Instability.Quintic.FiveWave
import HPTBW.Instability.Quintic.FiveRawK
import HPTBW.Certificates.Quartic.P4Formula

/-! Match the stationary symbol to the certified formula with the continuous
value at zero and the exact tanh addition law for modes 2 through 5. -/
noncomputable section
namespace HPTBW.Six
open P4 Paper
open Five (stat tanhPlus)

theorem waveStat0 (a : ℝ) (ha : 0 < a) : stat a 0 = node105 a := by
  simp [stat,symbol,carrier_c₀_sq ha,node105,node104,div_eq_mul_inv]

private theorem stat_pos (a : ℝ) (ha : 0 < a) (j : ℤ) (hj : j ≠ 0) : stat a j = scaledK a j := by
  have ht := tanh_pos ha
  have h : (j:ℝ) ≠ 0 := by exact_mod_cast hj
  rw [stat,symbol,ite_eq_right hj,carrier_c₀_sq ha,scaledK]
  field_simp

theorem waveTh2 (a : ℝ) : Real.tanh (a*2) = node13 a := by
  rw [mul_two,tanhPlus]
  norm_num [node13,node12,node11,node10,node9,node8,node7,node0,div_eq_mul_inv]

theorem waveTh3 (a : ℝ) : Real.tanh (a*3) = node34 a := by
  rw [show a*3 = a*2+a by ring,tanhPlus,waveTh2]
  norm_num only [node34,node33,node32,node31,node30,node0,div_eq_mul_inv,Int.cast_one]

theorem waveTh4 (a : ℝ) : Real.tanh (a*4) = node60 a := by
  rw [show a*4 = a*3+a by ring,tanhPlus,waveTh3]
  norm_num only [node60,node59,node58,node57,node56,node0,div_eq_mul_inv,Int.cast_one]

theorem waveTh5 (a : ℝ) : Real.tanh (a*5) = node90 a := by
  rw [show a*5 = a*4+a by ring,tanhPlus,waveTh4]
  norm_num only [node90,node89,node88,node87,node86,node0,div_eq_mul_inv,Int.cast_one]

theorem waveStat2 (a : ℝ) (ha : 0 < a) : stat a 2 = node16 a := by
  rw [stat_pos a ha _ (by decide),scaledK]
  push_cast
  rw [waveTh2]
  norm_num only [node16,node15,node14,node1,Int.cast_ofNat,div_eq_mul_inv]

theorem waveStat3 (a : ℝ) (ha : 0 < a) : stat a 3 = node38 a := by
  rw [stat_pos a ha _ (by decide),scaledK]
  push_cast
  rw [waveTh3]
  norm_num only [node38,node37,node36,node35,Int.cast_ofNat,div_eq_mul_inv]

theorem waveStat4 (a : ℝ) (ha : 0 < a) : stat a 4 = node64 a := by
  rw [stat_pos a ha _ (by decide),scaledK]
  push_cast
  rw [waveTh4]
  norm_num only [node64,node63,node62,node61,Int.cast_ofNat,div_eq_mul_inv]

theorem waveStat5 (a : ℝ) (ha : 0 < a) : stat a 5 = node94 a := by
  rw [stat_pos a ha _ (by decide),scaledK]
  push_cast
  rw [waveTh5]
  norm_num only [node94,node93,node92,node91,Int.cast_ofNat,div_eq_mul_inv]

end HPTBW.Six
