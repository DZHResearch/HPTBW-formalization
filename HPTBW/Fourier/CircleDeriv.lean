import HPTBW.Fourier.CircleBase

/-!
# Differentiation of periodic Fourier modes

See `D_mode` and `D.cf_eq`.
-/
noncomputable section
open MeasureTheory AddCircle
namespace HPTBW.Physical

theorem D_mode (j : ℤ) : D (fourier j) ((Complex.I * (j:ℂ)) • fourier j) := by
  intro x
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have he : 2 * (Real.pi:ℂ) * Complex.I * j / (T:ℂ) = Complex.I * j := by
    unfold T
    push_cast
    field_simp
  simpa only [he, ContinuousMap.smul_apply, smul_eq_mul] using hasDerivAt_fourier T j x

theorem D.cf_eq {f g : Fn} (h : D f g) (j : ℤ) :
    cf g j = Complex.I * (j:ℂ) * cf f j := by
  let k := Complex.I * (j:ℂ)
  let p : Fn := fourier (-j)
  let F := fun t : ℝ => p (t : Circle) * f (t : Circle)
  let G := fun t : ℝ => p (t : Circle) * g (t : Circle) - k * (p (t : Circle) * f (t : Circle))
  have hd (t : ℝ) : HasDerivAt F (G t) t := by
    convert ((D_mode (-j)) t).mul (h t) using 1
    simp only [G, p, k, ContinuousMap.smul_apply, smul_eq_mul, Int.cast_neg]
    ring
  have hc (a : Fn) : Continuous (fun t : ℝ => a (t : Circle)) :=
    a.continuous.comp (AddCircle.continuous_mk' T)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := T) (f := F) (f' := G) (fun x _ => hd x)
    (((hc p).mul (hc g) |>.sub (((hc p).mul (hc f)).const_mul k)).intervalIntegrable _ _)
  have ht : (T : Circle) = ((0:ℝ) : Circle) := by simp
  have hh : F T = F 0 := by unfold F; rw [ht]
  rw [hh, sub_self] at he
  unfold G at he
  have h₁ : Continuous (fun t : ℝ => p (t:Circle)*g (t:Circle)) := (hc p).mul (hc g)
  have h₂ : Continuous (fun t : ℝ => k*(p (t:Circle)*f (t:Circle))) :=
    ((hc p).mul (hc f)).const_mul k
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, sub_eq_zero] at he
  unfold cf
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
  simp only [smul_eq_mul, Complex.real_smul]
  unfold p k at he
  rw [he]
  ring

end HPTBW.Physical
