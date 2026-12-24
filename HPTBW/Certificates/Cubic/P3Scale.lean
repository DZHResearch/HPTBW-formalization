import HPTBW.Certificates.Cubic.P3Modes
import HPTBW.Certificates.Cubic.P3Split

/-!
# Normalization of the cubic coefficient

See `normalized_zero` and `radicand`.
-/

noncomputable section
namespace HPTBW.P3
open Paper

/-- Magnitude convention obtained from the radicand of CDT (52) at μ₃=0.
No claim about the sign convention in the authors' separate notebook. -/
def normalized (a b : ℝ) := (scale a)^2 * loc a * (loc a + 3) * b

theorem normalized_zero {a : ℝ} (ha : 0 < a) (b : ℝ) :
    normalized a b = 0 ↔ b = 0 := by
  have hx := (loc_spec ha).1.1
  have h : (scale a)^2 * loc a * (loc a + 3) ≠ 0 := by
    have hg := scale_pos ha
    positivity
  unfold normalized
  rw [mul_eq_zero, or_iff_right h]

theorem radicand {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (scale a*b)^2 / (-product a) =
      (normalized a b)^2 / (4 * ω a (-(loc a)) * ω a (-(loc a+3))) := by
  obtain ⟨⟨hx,_⟩,he⟩ := loc_spec ha
  have hy : 0 < loc a + 3 := by linarith
  have hu := wave_pos ha hx
  have hv := wave_pos ha hy
  have hg := scale_pos ha
  have h1 : slope (loc a) (loc a+wave a (loc a)) = -2 * wave a (loc a)/(loc a)^2 := by
    unfold slope
    field_simp
    ring
  have h2 : slope (loc a+3) (loc a+wave a (loc a)) = 2 * wave a (loc a+3)/(loc a+3)^2 := by
    unfold balance at he
    unfold slope
    rw [show wave a (loc a+3) = 3-wave a (loc a) by linarith]
    field_simp
    ring
  rw [omega_neg ha hx,omega_neg ha hy]
  unfold product normalized
  dsimp only
  rw [h1,h2]
  field_simp
  <;> ring

end HPTBW.P3
