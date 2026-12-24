import HPTBW.HigherOrder.Resonance.GeneralResonance
import HPTBW.Foundations.Collision

/-!
# Signed collision equation

The two arguments in `collisionAt` differ by p. The normalization of
`k` accounts for the sign of p before the absolute value is taken.
-/

/-! Appendix B, (A9). The first wave number in the signed collision is k,
the second is k+p. The positive argument of General.loc is the smaller
absolute wave number when p > 1. -/
noncomputable section
namespace HPTBW.P5
open Paper General

def k (a p : ℝ) : ℝ :=
  if p < 0 then loc (-p) a + (-p) else -(loc p a + p)

def collisionAt (a p q : ℝ) : Prop :=
  Ω a 1 q = Ω a (-1) (q+p) ∧ Ω a 1 q ≠ 0

private theorem odd_omega (a q : ℝ) : ω a (-q) = -ω a q := by
  rcases lt_trichotomy q 0 with h|h|h
  · simp [ω,h,not_lt.mpr (neg_nonneg.mpr h.le),Real.tanh_neg]
  · simp [ω,h]
  · simp [ω,not_lt.mpr h.le,neg_neg_of_pos h,Real.tanh_neg]

private theorem pos_omega {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    ω a q = scale a * wave a q := by
  exact neg_injective ((odd_omega a q).symm.trans (omega_neg ha hq))

theorem strict_omega {a : ℝ} (ha : 0 < a) : StrictMono (ω a) := by
  have hpos {x : ℝ} (h : 0 < x) : 0 < ω a x := by
    rw [pos_omega ha h]
    exact mul_pos (scale_pos ha) (wave_pos ha h)
  have hneg {x : ℝ} (h : x < 0) : ω a x < 0 := by
    have ht := hpos (neg_pos.mpr h)
    rw [odd_omega] at ht
    exact neg_pos.mp ht
  have hzero : ω a 0 = 0 := by simp [ω]
  intro x y h
  rcases lt_trichotomy x 0 with hx|hx|hx
  · rcases lt_trichotomy y 0 with hy|hy|hy
    · have hl := mul_lt_mul_of_pos_left
        (wave_mono ha (neg_pos.mpr hy) (neg_lt_neg h)) (scale_pos ha)
      rw [← pos_omega ha (neg_pos.mpr hy),← pos_omega ha (neg_pos.mpr hx),
        odd_omega,odd_omega] at hl
      exact neg_lt_neg_iff.mp hl
    · rw [hy,hzero]; exact hneg hx
    · exact (hneg hx).trans (hpos hy)
  · subst x; rw [hzero]; exact hpos h
  · rw [pos_omega ha hx,pos_omega ha (hx.trans h)]
    exact mul_lt_mul_of_pos_left (wave_mono ha hx h) (scale_pos ha)

private theorem positive_collision {a p : ℝ} (ha : 0 < a) (hp : 1 < p) :
    collisionAt a p (-(loc p a + p)) := by
  obtain ⟨hx,he⟩ := loc_spec hp ha
  unfold sumWave at he
  have hw := wave_pos ha hx
  have hg := scale_pos ha
  unfold collisionAt Ω
  rw [show -(loc p a + p) + p = -loc p a by ring,
      omega_neg ha (add_pos hx (zero_lt_one.trans hp)),omega_neg ha hx,
      show wave a (loc p a + p) = p-wave a (loc p a) by linarith]
  have hv : 0 < scale a * (loc p a + wave a (loc p a)) := mul_pos hg (add_pos hx hw)
  unfold scale at *
  constructor
  · ring
  · linarith

private theorem reflect {a p q : ℝ} (h : collisionAt a p q) :
    collisionAt a (-p) (-q) := by
  have odd (s r : ℝ) : Ω a s (-r) = -Ω a s r := by
    rw [Ω,Ω,odd_omega]; ring
  unfold collisionAt
  rw [show -q + -p = -(q+p) by ring,odd,odd]
  exact ⟨congrArg Neg.neg h.1,neg_ne_zero.mpr h.2⟩

theorem satisfies {a p : ℝ} (ha : 0 < a) (hp : 1 < |p|) :
    collisionAt a p (k a p) := by
  unfold k
  split
  · next h =>
      rw [abs_of_neg h] at hp
      simpa only [neg_neg] using reflect (positive_collision ha hp)
  · next h =>
      rw [abs_of_nonneg (le_of_not_gt h)] at hp
      exact positive_collision ha hp

/-- No other real q solves the original collision equation. -/
theorem collision_iff {a p : ℝ} (ha : 0 < a) (hp : 1 < |p|) (q : ℝ) :
    collisionAt a p q ↔ q = k a p := by
  have hs := satisfies ha hp
  refine ⟨fun h => ?_,fun h => h.symm ▸ hs⟩
  have hm : StrictMono (fun x => ω a x + ω a (x+p)) := by
    intro x y hxy
    exact add_lt_add (strict_omega ha hxy) (strict_omega ha (add_lt_add_left hxy p))
  apply hm.injective
  have hq := h.1
  have hk := hs.1
  unfold Ω at hq hk
  dsimp
  linarith

theorem abs_k {a p : ℝ} (ha : 0 < a) (hp : 1 < |p|) :
    |k a p| = loc |p| a + |p| := by
  have ht := add_pos (loc_spec hp ha).1 (zero_lt_one.trans hp)
  unfold k
  split
  · next h =>
      rw [abs_of_neg h] at ht ⊢
      exact abs_of_pos ht
  · next h =>
      rw [abs_of_nonneg (le_of_not_gt h)] at ht ⊢
      exact (abs_neg _).trans (abs_of_pos ht)
end HPTBW.P5
