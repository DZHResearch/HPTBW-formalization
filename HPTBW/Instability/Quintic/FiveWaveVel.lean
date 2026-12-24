import HPTBW.Instability.Quintic.FiveWave
/-! Explicit coefficients of the normalized velocity and of the
quadratic source in the stationary equation. -/
noncomputable section
namespace HPTBW.Five
open Finset
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false
attribute [local irreducible] etaC velC tauC

private theorem waveIcc1 : Icc (-1:ℤ) 1 = {-1, 0, 1} := by
  ext i
  simp
  omega

private theorem waveIcc2 : Icc (-2:ℤ) 2 = {-2, -1, 0, 1, 2} := by
  ext i
  simp
  omega

private theorem waveIcc3 : Icc (-3:ℤ) 3 = {-3, -2, -1, 0, 1, 2, 3} := by
  ext i
  simp
  omega

private theorem waveIcc4 : Icc (-4:ℤ) 4 = {-4, -3, -2, -1, 0, 1, 2, 3, 4} := by
  ext i
  simp
  omega

private theorem carrier31 (a : ℝ) : etaC a 3 1 = 0 := by
  rw [etaC_carrier a 3 (.inl rfl)]
  norm_num

theorem vel20 (a : ℝ) : velC a 2 0 =
    etaC a 2 0 - 1/2 := by
  rw [velC_eq, evaC]
  norm_num [waveMul, Finset.sum_range_succ, waveIcc1, waveIcc2, waveIcc3, waveIcc4,
    etaC_one, velC_one, etaC_neg, velC_neg, carrier31]

theorem source20 (a : ℝ) : evaC a 2 0 + vvaC a 2 0 / 2 =
    3/4 := by
  rw [evaC, vvaC]
  norm_num [waveMul, Finset.sum_range_succ, waveIcc1, waveIcc2, waveIcc3, waveIcc4,
    etaC_one, velC_one, etaC_neg, velC_neg, carrier31]

theorem vel22 (a : ℝ) : velC a 2 2 =
    etaC a 2 2 - 1/4 := by
  rw [velC_eq, evaC]
  norm_num [waveMul, Finset.sum_range_succ, waveIcc1, waveIcc2, waveIcc3, waveIcc4,
    etaC_one, velC_one, etaC_neg, velC_neg, carrier31]

theorem source22 (a : ℝ) : evaC a 2 2 + vvaC a 2 2 / 2 =
    3/8 := by
  rw [evaC, vvaC]
  norm_num [waveMul, Finset.sum_range_succ, waveIcc1, waveIcc2, waveIcc3, waveIcc4,
    etaC_one, velC_one, etaC_neg, velC_neg, carrier31]

theorem vel31 (a : ℝ) : velC a 3 1 =
    -etaC a 2 0 - etaC a 2 2 + 3/8 := by
  rw [velC_eq, evaC]
  norm_num [waveMul, Finset.sum_range_succ, waveIcc1, waveIcc2, waveIcc3, waveIcc4,
    etaC_one, velC_one, etaC_neg, velC_neg, carrier31]
  simp (disch := decide) only [etaC_parity, velC_parity, etaC_out, velC_out,
    vel20, vel22, zero_mul, mul_zero, add_zero, zero_add]
  ring

theorem source31 (a : ℝ) : evaC a 3 1 + vvaC a 3 1 / 2 =
    3*etaC a 2 0/2 + 3*etaC a 2 2/2 - 3/4 := by
  rw [evaC, vvaC]
  norm_num [waveMul, Finset.sum_range_succ, waveIcc1, waveIcc2, waveIcc3, waveIcc4,
    etaC_one, velC_one, etaC_neg, velC_neg, carrier31]
  simp (disch := decide) only [etaC_parity, velC_parity, etaC_out, velC_out,
    vel20, vel22, zero_mul, mul_zero, add_zero, zero_add]
  ring

theorem vel33 (a : ℝ) : velC a 3 3 =
    -etaC a 2 2 + etaC a 3 3 + 1/8 := by
  rw [velC_eq, evaC]
  norm_num [waveMul, Finset.sum_range_succ, waveIcc1, waveIcc2, waveIcc3, waveIcc4,
    etaC_one, velC_one, etaC_neg, velC_neg, carrier31]
  simp (disch := decide) only [etaC_parity, velC_parity, etaC_out, velC_out,
    vel20, vel22, zero_mul, mul_zero, add_zero, zero_add]
  ring

theorem source33 (a : ℝ) : evaC a 3 3 + vvaC a 3 3 / 2 =
    3*etaC a 2 2/2 - 1/4 := by
  rw [evaC, vvaC]
  norm_num [waveMul, Finset.sum_range_succ, waveIcc1, waveIcc2, waveIcc3, waveIcc4,
    etaC_one, velC_one, etaC_neg, velC_neg, carrier31]
  simp (disch := decide) only [etaC_parity, velC_parity, etaC_out, velC_out,
    vel20, vel22, zero_mul, mul_zero, add_zero, zero_add]
  ring

theorem vel42 (a : ℝ) : velC a 4 2 =
    -2*etaC a 2 0*etaC a 2 2 + 3*etaC a 2 0/4 + 3*etaC a 2 2/2 - etaC a 3 3 + etaC a 4 2 - 1/4 := by
  rw [velC_eq, evaC]
  norm_num [waveMul, Finset.sum_range_succ, waveIcc1, waveIcc2, waveIcc3, waveIcc4,
    etaC_one, velC_one, etaC_neg, velC_neg, carrier31]
  simp (disch := decide) only [etaC_parity, velC_parity, etaC_out, velC_out,
    vel20, vel22, vel31, vel33, zero_mul, mul_zero, add_zero, zero_add]
  ring

theorem source42 (a : ℝ) : evaC a 4 2 + vvaC a 4 2 / 2 =
    3*etaC a 2 0*etaC a 2 2 - 3*etaC a 2 0/2 - 3*etaC a 2 2 + 3*etaC a 3 3/2 + 5/8 := by
  rw [evaC, vvaC]
  norm_num [waveMul, Finset.sum_range_succ, waveIcc1, waveIcc2, waveIcc3, waveIcc4,
    etaC_one, velC_one, etaC_neg, velC_neg, carrier31]
  simp (disch := decide) only [etaC_parity, velC_parity, etaC_out, velC_out,
    vel20, vel22, vel31, vel33, zero_mul, mul_zero, add_zero, zero_add]
  ring

theorem vel44 (a : ℝ) : velC a 4 4 =
    -etaC a 2 2^2 + 3*etaC a 2 2/4 - etaC a 3 3 + etaC a 4 4 - 1/16 := by
  rw [velC_eq, evaC]
  norm_num [waveMul, Finset.sum_range_succ, waveIcc1, waveIcc2, waveIcc3, waveIcc4,
    etaC_one, velC_one, etaC_neg, velC_neg, carrier31]
  simp (disch := decide) only [etaC_parity, velC_parity, etaC_out, velC_out,
    vel20, vel22, vel31, vel33, zero_mul, mul_zero, add_zero, zero_add]
  ring

theorem source44 (a : ℝ) : evaC a 4 4 + vvaC a 4 4 / 2 =
    3*etaC a 2 2^2/2 - 3*etaC a 2 2/2 + 3*etaC a 3 3/2 + 5/32 := by
  rw [evaC, vvaC]
  norm_num [waveMul, Finset.sum_range_succ, waveIcc1, waveIcc2, waveIcc3, waveIcc4,
    etaC_one, velC_one, etaC_neg, velC_neg, carrier31]
  simp (disch := decide) only [etaC_parity, velC_parity, etaC_out, velC_out,
    vel20, vel22, vel31, vel33, zero_mul, mul_zero, add_zero, zero_add]
  ring

theorem vel53 (a : ℝ) : velC a 5 3 =
    3*etaC a 2 0*etaC a 2 2 - 2*etaC a 2 0*etaC a 3 3 - etaC a 2 0/2 + 3*etaC a 2 2^2/2 - 3*etaC a 2 2/2 + 3*etaC a 3 3/2 - etaC a 4 2 - etaC a 4 4 + etaC a 5 3 + 5/32 := by
  rw [velC_eq, evaC]
  norm_num [waveMul, Finset.sum_range_succ, waveIcc1, waveIcc2, waveIcc3, waveIcc4,
    etaC_one, velC_one, etaC_neg, velC_neg, carrier31]
  simp (disch := decide) only [etaC_parity, velC_parity, etaC_out, velC_out,
    vel20, vel22, vel31, vel33, vel42, vel44, zero_mul, mul_zero, add_zero, zero_add]
  ring

theorem source53 (a : ℝ) : evaC a 5 3 + vvaC a 5 3 / 2 =
    -6*etaC a 2 0*etaC a 2 2 + 3*etaC a 2 0*etaC a 3 3 + 5*etaC a 2 0/4 - 3*etaC a 2 2^2 + 15*etaC a 2 2/4 - 3*etaC a 3 3 + 3*etaC a 4 2/2 + 3*etaC a 4 4/2 - 15/32 := by
  rw [evaC, vvaC]
  norm_num [waveMul, Finset.sum_range_succ, waveIcc1, waveIcc2, waveIcc3, waveIcc4,
    etaC_one, velC_one, etaC_neg, velC_neg, carrier31]
  simp (disch := decide) only [etaC_parity, velC_parity, etaC_out, velC_out,
    vel20, vel22, vel31, vel33, vel42, vel44, zero_mul, mul_zero, add_zero, zero_add]
  ring

end HPTBW.Five
