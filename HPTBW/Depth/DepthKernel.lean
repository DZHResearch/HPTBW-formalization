import HPTBW.HigherOrder.Operator.AllOpUnique

/-! An exact two-dimensional kernel of a bordered operator, expressed
by two independent kernel vectors spanning all solutions. -/
noncomputable section
namespace HPTBW.Depth
open Paper AllOp
set_option maxHeartbeats 1200000

def DoubleKernel (T : WOp2) : Prop :=
  ∃ l r : W × W, T l = 0 ∧ T r = 0 ∧
    (∀ s t : ℂ, s • l + t • r = 0 → s = 0 ∧ t = 0) ∧
    ∀ u, T u = 0 → ∃ s t : ℂ, u = s • l + t • r

private theorem vanish {T : WOp2} {k : ℤ} {v : W × W} (h : Basis 3 k T v)
    (h0 : unpack (T v).2 0 = 0) (h3 : unpack (T v).2 (-3) = 0) : T v = 0 := by
  refine Prod.ext h.1 (unpack_injective ?_)
  funext j
  have hz : unpack ((0 : W × W).2) j = 0 := by simp [unpack]
  rw [hz]
  by_cases hj : j = 0 ∨ j = -3
  · rcases hj with rfl|rfl <;> assumption
  have he := h.2 j
  rw [ite_eq_right (show ¬ (j = 0 ∨ j = -((3:ℕ):ℤ)) from hj)] at he
  exact he

theorem double_of_basis {T : WOp2} {l r : W × W}
    (hi : IsUnit (border 3 T)) (hl : Basis 3 0 T l) (hr : Basis 3 (-3) T r)
    (h00 : unpack (T l).2 0 = 0) (h03 : unpack (T l).2 (-3) = 0)
    (h30 : unpack (T r).2 0 = 0) (h33 : unpack (T r).2 (-3) = 0) :
    DoubleKernel T := by
  have hL := vanish hl h00 h03
  have hR := vanish hr h30 h33
  have c0 (s t : ℂ) : unpack (s • l + t • r).1 0 = s := by
    have left := hl.2 0
    have right := hr.2 0
    norm_num at left right
    simp [un_add,un_sm,left,right]
  have c3 (s t : ℂ) : unpack (s • l + t • r).1 (-3) = t := by
    have left := hl.2 (-3)
    have right := hr.2 (-3)
    norm_num at left right
    simp [un_add,un_sm,left,right]
  refine ⟨l,r,hL,hR,?_,?_⟩
  · intro s t he
    have x := c0 s t
    have y := c3 s t
    rw [he] at x y
    exact ⟨x.symm.trans (by simp [unpack]),y.symm.trans (by simp [unpack])⟩
  intro u hu
  let s := unpack u.1 0
  let t := unpack u.1 (-3)
  let v : W × W := s • l + t • r
  have hv : T v = 0 := by simp [v,hL,hR]
  refine ⟨s,t,?_⟩
  apply (ContinuousLinearMap.isUnit_iff_bijective.mp hi).1
  have hb (j : ℤ) : pairAt (border 3 T u) j = pairAt (border 3 T v) j := by
    rw [border_at,border_at,hu,hv]
    split
    next hj =>
      have h : unpack u.1 j = unpack v.1 j := by
        rcases hj with rfl|rfl
        · exact (c0 s t).symm
        · exact (c3 s t).symm
      exact Prod.ext rfl ((div_left_inj₀ (Complex.ofReal_ne_zero.mpr (wt_pos j).ne')).mp h)
    next => rfl
  refine Prod.ext (lp.ext ?_) (lp.ext ?_)
  · funext j
    exact congrArg Prod.fst (hb j)
  · funext j
    exact congrArg Prod.snd (hb j)

end HPTBW.Depth
