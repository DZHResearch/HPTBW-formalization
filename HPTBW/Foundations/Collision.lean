import HPTBW.Foundations.Model
import HPTBW.Foundations.Resonance

/-!
# Nonzero collision frequency for the two resonant modes

See `collision` and `collision_exists`.
-/

noncomputable section
namespace HPTBW.Paper

def scale (α : ℝ) := α * c₀ α
def freq (α x : ℝ) : ℂ := -Complex.I * (scale α * (x + wave α x) : ℝ)

theorem scale_pos {α : ℝ} (ha : 0 < α) : 0 < scale α :=
  mul_pos ha (Real.sqrt_pos.mpr (div_pos (tanh_pos ha) ha))

theorem scale_sq {α : ℝ} (ha : 0 < α) : scale α ^2 = α*Real.tanh α := by
  unfold scale c₀
  rw [mul_pow,Real.sq_sqrt (div_pos (tanh_pos ha) ha).le]
  field_simp

theorem omega_neg {α q : ℝ} (ha : 0 < α) (hq : 0 < q) :
    ω α (-q) = -(scale α * wave α q) := by
  have ht := tanh_pos ha
  have hg := scale_pos ha
  have hw := wave_pos ha hq
  unfold ω
  rw [ite_eq_left (neg_neg_of_pos hq), neg_one_mul, mul_neg, Real.tanh_neg, neg_mul_neg]
  congr 1
  have he : (scale α * wave α q)^2 = α * q * Real.tanh (α * q) := by
    rw [mul_pow, scale_sq ha, wave_sq ha hq]
    field_simp
  rw [← he,Real.sqrt_sq (mul_pos hg hw).le]

theorem freq_ne {α x : ℝ} (ha : 0 < α) (hx : 0 < x) : freq α x ≠ 0 := by
  have hp := mul_pos (scale_pos ha) (add_pos hx (wave_pos ha hx))
  exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hp.ne')

theorem collision {α x : ℝ} (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2)
    (hr : wave α x + wave α (x+2) = 2) : Collision α (-x) (freq α x) := by
  refine ⟨⟨by linarith,by linarith⟩,freq_ne ha hx,-2,0,by decide,?_,?_⟩
  · unfold freq Ω
    rw [show ((-2:ℤ):ℝ) + -x = -(x+2) by push_cast; ring, omega_neg ha (by linarith : 0 < x+2)]
    rw [show wave α (x+2) = 2-wave α x by linarith]
    unfold scale
    push_cast
    ring
  · unfold freq Ω
    rw [Int.cast_zero,zero_add,omega_neg ha hx]
    unfold scale
    push_cast
    ring

theorem collision_exists {α : ℝ} (ha : 0 < α) :
    ∃ x : ℝ, 0 < x ∧ x < 1/2 ∧ Collision α (-x) (freq α x) := by
  obtain ⟨x,hx,hx',hr,_⟩ := resonance ha
  exact ⟨x,hx,hx',collision ha hx hx' hr⟩

end HPTBW.Paper
