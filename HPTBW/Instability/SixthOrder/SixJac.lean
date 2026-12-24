import HPTBW.Instability.SixthOrder.SixData

/-!
# Nonvanishing Jacobian and separation of the modes (p = 4)

See `gap` and `res_gap`.
-/
noncomputable section
namespace HPTBW.Six
open HPTBW.Five

theorem jac_ne {a : ℝ} (ha : 0 < a) : jac a ≠ 0 := by
  let x := P4.loc a
  have hx : 0 < x := (P4.loc_spec ha).1.1
  have hy : 0 < x+4 := by linarith
  have he : x+wave a x = (x+4)-wave a (x+4) := by
    have h := (P4.loc_spec ha).2
    change wave a x + wave a (x+4) - 4 = 0 at h
    linarith
  have hL : driftB a (-1) = driftA a (-1)*(-1-deriv (wave a) x) := by
    simp only [driftB,driftA,qL,P4.slope,s0]
    change kp a x - (x+wave a x)/x * (2*(1-(x+wave a x)/x)/x) =
      2*(1-(x+wave a x)/x)/x * (-1-deriv (wave a) x)
    rw [← kp_deriv ha hx.ne']
    field_simp
    linarith only [dispersion_derivative ha hx]
  have hR : driftB a (-5) = driftA a (-5)*(-1+deriv (wave a) (x+4)) := by
    simp only [driftB,driftA,qR,P4.slope,show s0 a = x+wave a x from rfl,he]
    rw [← kp_deriv ha hy.ne']
    change deriv (scaledK a) (x+4) - ((x+4)-wave a (x+4))/(x+4) *
      (2*(1-((x+4)-wave a (x+4))/(x+4))/(x+4)) =
      2*(1-((x+4)-wave a (x+4))/(x+4))/(x+4) * (-1+deriv (wave a) (x+4))
    field_simp
    linarith only [dispersion_derivative ha hy]
  have hj : jac a = P4.product a * (deriv (wave a) (x+4)+deriv (wave a) x) := by
    rw [jac,hL,hR,← slopes]
    ring
  rw [hj]
  exact mul_ne_zero (P4.opposite ha).ne (add_pos (wave_deriv_pos ha hy) (wave_deriv_pos ha hx)).ne'

def gap (a : ℝ) (j : ℤ) := scaledK a (q0 a j) - (1-u0 a j)^2
theorem res_gap {a : ℝ} (ha : 0 < a) {j : ℤ} (hj : j = -1 ∨ j = -5) : gap a j = 0 := by
  obtain ⟨⟨hx,_⟩,he⟩ := P4.loc_spec ha
  have ht := tanh_pos ha
  have hh (q : ℝ) (hp : 0 < q) : scaledK a q = (wave a q / q)^2 := by
    rw [div_pow,wave_sq ha hp,scaledK]
    field_simp
  rcases hj with rfl|rfl
  · rw [gap,u0,qL,hh _ hx,s0]
    field_simp
    ring
  · have hy : 0 < P4.loc a + 4 := by linarith
    unfold P4.balance at he
    rw [gap,u0,qR,hh _ hy,s0,show wave a (P4.loc a+4) = 4 - wave a (P4.loc a) by linarith]
    field_simp
    ring

end HPTBW.Six
