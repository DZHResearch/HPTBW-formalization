import HPTBW.Instability.SixthOrder.SixOpGap
import HPTBW.Reduction.BaseInverse

/-!
# Inversion of the bordered operator (p = 4)

See `delta` and `bordered_unit`.
-/

noncomputable section
namespace HPTBW.Six
open Paper

/-- Keep exactly the two surface coordinates that replace dynamical equations. -/
def picks : WOp := multiplier (fun j => if j = -1 ∨ j = -5 then 1 else 0)
  (C := 1) (by intro j; split <;> simp)

theorem picks_apply (u : W) (j : ℤ) :
    picks u j = if j = -1 ∨ j = -5 then u j else 0 := by
  simp [picks, ite_mul]

def coeff (a : ℝ) (j : ℤ) : ℂ := 1 - (s0 a:ℂ)/(q0 a j:ℂ)
def delta (a : ℝ) (j : ℤ) : ℂ := (scaledK a (q0 a j):ℂ) - coeff a j ^ 2

private theorem division {a : ℝ} (ha : 0 < a) (hx : P4.loc a ∈ Set.Ioo (1:ℝ) (3/2)) :
    ∃ L : WOp, ∀ u : W, ∀ j : ℤ,
      if j = -1 ∨ j = -5 then L u j = u j else delta a j * L u j = u j := by
  obtain ⟨c,hc,hb⟩ := off_gap ha hx.1 hx.2 (sub_eq_zero.mp (P4.loc_spec ha).2)
  let d (j : ℤ) := if j = -1 ∨ j = -5 then 1 else (delta a j)⁻¹
  have hbound (j : ℤ) (hj : ¬ (j = -1 ∨ j = -5)) : c ≤ ‖delta a j‖ := by
    have hh := hb j (not_or.mp hj).1 (not_or.mp hj).2
    have hδ : delta a j = (diagGap a (P4.loc a) j : ℂ) := by
      unfold delta coeff q0 s0 diagGap
      dsimp only
      push_cast
      ring
    rw [hδ,Complex.norm_real,Real.norm_eq_abs]
    exact hh
  have hd (j : ℤ) : ‖d j‖ ≤ max 1 c⁻¹ := by
    unfold d
    split
    · rw [norm_one]; exact le_max_left _ _
    · next hj =>
      rw [norm_inv]
      apply le_trans _ (le_max_right 1 _)
      simpa only [one_div] using one_div_le_one_div_of_le hc (hbound j hj)
  refine ⟨multiplier d hd,fun u j => ?_⟩
  rw [multiplier_apply]
  unfold d
  split
  · exact one_mul _
  · next hj =>
    exact mul_inv_cancel_left₀ (norm_pos_iff.mp (hc.trans_le (hbound j hj))) _

/-- B is the equal coefficient of both diagonal terms before row replacement.
The inverse uses one bounded scalar division, not a truncation. -/
theorem bordered_unit {a : ℝ} (ha : 0 < a) (hx : P4.loc a ∈ Set.Ioo (1:ℝ) (3/2))
    {B : WOp} (hb : ∀ u : W, ∀ j : ℤ, B u j = coeff a j * u j)
    {M : WOp2} (hm : ∀ (u : W × W) (j : ℤ), pairAt (M u) j =
        (u.2 j - coeff a j * u.1 j,
         if j = -1 ∨ j = -5 then u.1 j else
           (scaledK a (q0 a j):ℂ)*u.1 j - coeff a j*u.2 j)) : IsUnit M := by
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  constructor
  · intro u v h
    apply pairAt_ext
    intro j
    have e := congrArg (fun f => pairAt f j) h
    rw [hm, hm] at e
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    have h₁ : u.1 j = v.1 j := by
      split at e₂
      · exact e₂
      · next hj =>
        have hn : (scaledK a (q0 a j):ℂ) - coeff a j ^ 2 ≠ 0 := by
          unfold coeff
          exact_mod_cast denom ha hx j hj
        apply mul_left_cancel₀ hn
        linear_combination e₂ + coeff a j * e₁
    rw [h₁] at e₁
    exact Prod.ext h₁ (sub_left_inj.mp e₁)
  · intro f
    obtain ⟨L,hl⟩ := division ha hx
    let h := L (f.2 + B f.1 - picks (B f.1))
    let v := f.1 + B h
    refine ⟨(h,v),pairAt_ext ?_⟩
    intro j
    rw [hm]
    have ev : v j = f.1 j + coeff a j * h j := by
      change f.1 j + B h j = _
      rw [hb]
    have eh := hl (f.2 + B f.1 - picks (B f.1)) j
    change (if j = -1 ∨ j = -5 then h j = f.2 j + B f.1 j - picks (B f.1) j else
        delta a j * h j = f.2 j + B f.1 j - picks (B f.1) j) at eh
    rw [picks_apply, hb] at eh
    dsimp only [pairAt]
    rw [ev]
    refine Prod.ext (add_sub_cancel_right _ _) ?_
    dsimp only
    split
    · next hj => simpa only [ite_eq_left hj,add_sub_cancel_right] using eh
    · next hj =>
      rw [ite_eq_right hj,ite_eq_right hj,sub_zero] at eh
      unfold delta at eh
      linear_combination eh

end HPTBW.Six
