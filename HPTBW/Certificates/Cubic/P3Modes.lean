import HPTBW.Certificates.Cubic.P3Location
import HPTBW.Foundations.Collision

/-!
# Resonance at mode gap three

See `Third` and `third`.
-/

noncomputable section
namespace HPTBW.P3
open Paper

/-- Third resonance, with indices in the original first Brillouin zone. -/
def Third (a x : ℝ) : Prop :=
  Zone (1-x) ∧ freq a x ≠ 0 ∧
    freq a x = -Complex.I * Ω a 1 ((-4:ℤ)+(1-x)) ∧
    freq a x = -Complex.I * Ω a (-1) ((-1:ℤ)+(1-x))

theorem third {a : ℝ} (ha : 0 < a) (h : 1/2 < loc a) : Third a (loc a) := by
  obtain ⟨⟨hx,h1⟩,he⟩ := loc_spec ha
  unfold balance at he
  refine ⟨⟨by linarith,by linarith⟩,freq_ne ha hx,?_,?_⟩
  · unfold freq Ω
    rw [show ((-4:ℤ):ℝ) + (1-loc a) = -(loc a+3) by push_cast; ring,
        omega_neg ha (by linarith : 0 < loc a+3)]
    rw [show wave a (loc a+3) = 3-wave a (loc a) by linarith]
    unfold scale
    push_cast
    ring
  · unfold freq Ω
    rw [show ((-1:ℤ):ℝ) + (1-loc a) = -(loc a) by push_cast; ring, omega_neg ha hx]
    unfold scale
    push_cast
    ring

end HPTBW.P3
