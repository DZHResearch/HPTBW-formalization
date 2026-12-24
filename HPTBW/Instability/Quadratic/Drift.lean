import HPTBW.Reduction.SpectralFamily

/-! Projection of the physical detuning derivative onto the two resonant
directions, using the unsigned dispersion on the positive half-line. -/

noncomputable section
open Filter Topology
namespace HPTBW

private theorem wave_sq_scaledK {α q : ℝ} (ha : 0 < α) (hq : 0 < q) :
    (wave α q)^2 = q^2 * scaledK α q := by
  rw [wave_sq ha hq, scaledK]
  have ht := tanh_pos ha
  field_simp

theorem dispersion_derivative {α q : ℝ} (ha : 0 < α) (hq : 0 < q) :
    2*q*wave α q*deriv (wave α) q =
      2*(wave α q)^2 + q^3*deriv (scaledK α) q := by
  have hw := differentiableAt_of_deriv_ne_zero (wave_deriv_pos ha hq).ne'
  have hk := differentiable_scaledK ha hq.ne'
  have he : (fun t => (wave α t)^2) =ᶠ[𝓝 q] (fun t => t^2 * scaledK α t) := by
    filter_upwards [lt_mem_nhds hq] with t ht
    exact wave_sq_scaledK ha ht
  have hd := (hw.hasDerivAt.pow 2).unique
    ((((hasDerivAt_id' q).pow 2).mul hk.hasDerivAt).congr_of_eventuallyEq he)
  norm_num at hd
  rw [wave_sq_scaledK ha hq]
  linarith only [congrArg (q * ·) hd]

theorem drift_m {α x : ℝ} (ha : 0 < α) (hx : 0 < x) :
    -((x+wave α x)/x) + x/(2*slopeB x (wave α x)) * deriv (scaledK α) x =
      -1 - deriv (wave α) x := by
  have hw := wave_pos ha hx
  unfold slopeB
  field_simp
  linarith only [dispersion_derivative ha hx]

theorem drift_n {α x : ℝ} (ha : 0 < α) (hx : 0 < x)
    (hr : wave α x + wave α (x+2) = 2) :
    -((x+wave α x)/(x+2)) +
      (x+2)/(2*slopeA x (wave α x)) * deriv (scaledK α) (x+2) =
      -1 + deriv (wave α) (x+2) := by
  have hy : 0 < x+2 := by positivity
  have hw := wave_pos ha hy
  unfold slopeA
  rw [show 2-wave α x = wave α (x+2) by linarith,
    show x+wave α x = (x+2)-wave α (x+2) by linarith]
  field_simp
  linarith only [dispersion_derivative ha hy]

#check drift_m
#check drift_n
#print axioms drift_m
#print axioms drift_n
end HPTBW
