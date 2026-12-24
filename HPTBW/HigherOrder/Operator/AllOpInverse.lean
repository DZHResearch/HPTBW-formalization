import HPTBW.HigherOrder.Operator.AllOpGap
import HPTBW.Reduction.FullPencil

/-! Bordered inverse on the weighted Wiener space. Keep the surface
coordinates 0 and −p, with no division by q on any other index. -/
noncomputable section
namespace HPTBW.AllOp
open Paper FullPencil

def picks (p : ℕ) : WOp := multiplier (fun j => if j = 0 ∨ j = -(p:ℤ) then 1 else 0)
  (C := 1) (by intro j; split <;> simp)

theorem picks_apply (p : ℕ) (u : W) (j : ℤ) :
    picks p u j = if j = 0 ∨ j = -(p:ℤ) then u j else 0 := by
  simp [picks,ite_mul]

def tile (A B K : WOp) : WOp2 :=
  let l := ContinuousLinearMap.fst ℂ W W
  let r := ContinuousLinearMap.snd ℂ W W
  (ContinuousLinearMap.inl ℂ W W).comp (A.comp l + B.comp r) +
    (ContinuousLinearMap.inr ℂ W W).comp (K.comp l + A.comp r)

theorem tile_apply (A B K : WOp) (u : W × W) :
    tile A B K u = (A u.1 + B u.2,K u.1 + A u.2) := by
  change (A u.1 + B u.2,(0:W)) + (0,K u.1 + A u.2) = _
  simp

def border (p : ℕ) (T : WOp2) : WOp2 :=
  let l := ContinuousLinearMap.fst ℂ W W
  let r := ContinuousLinearMap.snd ℂ W W
  T + (ContinuousLinearMap.inr ℂ W W).comp ((picks p).comp (l - r.comp T))

theorem border_at (p : ℕ) (T : WOp2) (u : W × W) (j : ℤ) :
    pairAt (border p T u) j =
      ((T u).1 j, if j = 0 ∨ j = -(p:ℤ) then u.1 j else (T u).2 j) := by
  change ((T u).1 j + 0,(T u).2 j + picks p (u.1-(T u).2) j) = _
  rw [picks_apply,add_zero]
  split
  · change (_, (T u).2 j + (u.1 j - (T u).2 j)) = _
    rw [add_sub_cancel]
  · rw [add_zero]

def diag (a x : ℝ) (j : ℤ) := ((x + wave a x - (x-j)) / weight j : ℝ)
def upper (x : ℝ) (j : ℤ) := (x-j) / weight j
def lower (a x : ℝ) (j : ℤ) := Real.tanh (a*(x-j)) / Real.tanh a / weight j
def det (a x : ℝ) (p : ℕ) (j : ℤ) :=
  if j = 0 ∨ j = -(p:ℤ) then -upper x j else diag a x j ^ 2 - upper x j * lower a x j

theorem det_bound {a x : ℝ} {p : ℕ} (ha : 0 < a) (hx : 0 < x) (hp : 1 < (p:ℝ))
    (hr : wave a x + wave a (x+p) = p) :
    ∃ c : ℝ, 0 < c ∧ ∀ j, c ≤ |det a x p j| := by
  obtain ⟨c,hc,h⟩ := weighted_gap ha hx hp hr
  have h₁ : 0 < upper x 0 := div_pos (by simpa) (weight_pos _)
  have h₂ : 0 < upper x (-(p:ℤ)) := div_pos (by push_cast; linarith) (weight_pos _)
  refine ⟨min (min (upper x 0) (upper x (-(p:ℤ)))) c,
    lt_min (lt_min h₁ h₂) hc,fun j => ?_⟩
  unfold det
  split
  · next hj =>
    rcases hj with rfl|rfl
    · rw [abs_neg,abs_of_pos h₁]
      exact (min_le_left _ _).trans (min_le_left _ _)
    · rw [abs_neg,abs_of_pos h₂]
      exact (min_le_left _ _).trans (min_le_right _ _)
  · next hj =>
    refine (min_le_right _ _).trans ?_
    convert h j (not_or.mp hj).1 (not_or.mp hj).2 using 2
    unfold diag upper lower modeGap
    simp only [div_eq_mul_inv]
    ring

set_option maxHeartbeats 1500000 in
private theorem diag_unit {A B K : WOp} {b d k : ℤ → ℝ} {p : ℕ}
    (hA : ∀ (u : W) j, A u j = (d j:ℂ)*u j)
    (hB : ∀ (u : W) j, B u j = (b j:ℂ)*u j)
    (hK : ∀ (u : W) j, K u j = (k j:ℂ)*u j)
    {D : ℤ → ℝ} (hD : ∀ j, D j = if j = 0 ∨ j = -(p:ℤ) then -b j else d j ^ 2 - b j * k j)
    {c : ℝ} (hc : 0 < c) (hh : ∀ j, c ≤ |D j|) :
    IsUnit (border p (tile A B K)) := by
  have hne (j : ℤ) : (D j : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abs_pos.mp (hc.trans_le (hh j)))
  let I := multiplier (fun j => (D j:ℂ)⁻¹) (C := c⁻¹) (by
    intro j
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs]
    simpa only [one_div] using one_div_le_one_div_of_le hc (hh j))
  let M := border p (tile A B K)
  let J (f : W × W) : W × W :=
    (I (A f.1 - picks p (A f.1) - B f.2),
      I (A f.2 - K f.1 + picks p (K f.1 - f.1)))
  have H (u : W × W) (j : ℤ) : pairAt (M u) j =
      ((d j:ℂ)*u.1 j + (b j:ℂ)*u.2 j,
       if j = 0 ∨ j = -(p:ℤ) then u.1 j else (k j:ℂ)*u.1 j + (d j:ℂ)*u.2 j) := by
    rw [show M = _ from rfl,border_at,tile_apply]
    change (A u.1 j+B u.2 j, if j = 0 ∨ j = -(p:ℤ) then _ else K u.1 j + A u.2 j) = _
    rw [hA,hB,hK,hA]
  have G (f : W × W) (j : ℤ) : pairAt (J f) j =
      ((D j:ℂ)⁻¹*((if j = 0 ∨ j = -(p:ℤ) then 0 else (d j:ℂ)*f.1 j) - (b j:ℂ)*f.2 j),
       (D j:ℂ)⁻¹*((d j:ℂ)*f.2 j - (if j = 0 ∨ j = -(p:ℤ) then f.1 j else (k j:ℂ)*f.1 j))) := by
    change ((D j:ℂ)⁻¹*(A f.1 j - picks p (A f.1) j - B f.2 j),
      (D j:ℂ)⁻¹*(A f.2 j - K f.1 j + picks p (K f.1 - f.1) j)) = _
    rw [picks_apply,picks_apply]
    change ((D j:ℂ)⁻¹*(A f.1 j - (if j = 0 ∨ j = -(p:ℤ) then A f.1 j else 0) - B f.2 j),
      (D j:ℂ)⁻¹*(A f.2 j - K f.1 j + if j = 0 ∨ j = -(p:ℤ) then K f.1 j - f.1 j else 0)) = _
    rw [hA,hB,hK,hA]
    split <;> apply Prod.ext <;> dsimp only <;> ring
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  have h : Function.LeftInverse J M ∧ Function.RightInverse J M := by
    constructor <;> intro f <;> apply pairAt_ext <;> intro j
    · rw [G, (Prod.mk.inj (show ((M f).1 j, (M f).2 j) = _ from H f j)).1,
        (Prod.mk.inj (show ((M f).1 j, (M f).2 j) = _ from H f j)).2]
      have hn := hne j
      rw [hD] at hn ⊢
      by_cases hj : j = 0 ∨ j = -(p:ℤ) <;> simp only [hj,ite_true,ite_false] at hn ⊢ <;> push_cast at hn ⊢ <;>
        apply Prod.ext <;> dsimp only [pairAt]
      all_goals first
        | linear_combination f.1 j * mul_inv_cancel₀ hn
        | linear_combination f.2 j * mul_inv_cancel₀ hn
    · rw [H, (Prod.mk.inj (show ((J f).1 j, (J f).2 j) = _ from G f j)).1,
        (Prod.mk.inj (show ((J f).1 j, (J f).2 j) = _ from G f j)).2]
      have hn := hne j
      rw [hD] at hn ⊢
      by_cases hj : j = 0 ∨ j = -(p:ℤ) <;> simp only [hj,ite_true,ite_false] at hn ⊢ <;> push_cast at hn ⊢ <;>
        apply Prod.ext <;> dsimp only [pairAt]
      all_goals first
        | linear_combination f.1 j * mul_inv_cancel₀ hn
        | linear_combination f.2 j * mul_inv_cancel₀ hn
  exact ⟨h.1.injective,h.2.surjective⟩

theorem base_unit {a x : ℝ} {p : ℕ} (ha : 0 < a) (hx : 0 < x) (hp : 1 < (p:ℝ))
    (hr : wave a x + wave a (x+p) = p) {A B K : WOp}
    (hA : ∀ (u : W) j, A u j = (diag a x j:ℂ)*u j)
    (hB : ∀ (u : W) j, B u j = (upper x j:ℂ)*u j)
    (hK : ∀ (u : W) j, K u j = (lower a x j:ℂ)*u j) :
    IsUnit (border p (tile A B K)) := by
  obtain ⟨c,hc,h⟩ := det_bound ha hx hp hr
  exact diag_unit hA hB hK (D := det a x p) (fun _ => rfl) hc h

end HPTBW.AllOp
