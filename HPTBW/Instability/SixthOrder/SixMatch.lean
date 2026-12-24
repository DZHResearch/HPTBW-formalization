import HPTBW.Instability.SixthOrder.SixColumn0
import HPTBW.Instability.SixthOrder.SixColumn4
import HPTBW.Instability.SixthOrder.SixAlgebra
import HPTBW.Instability.SixthOrder.SixOpSym
import HPTBW.Instability.SixthOrder.SixExtract
import HPTBW.Instability.SixthOrder.SixGoal

/-! The three successive real center corrections use the same Jacobian.
Only the quadratic correction contributes to the sextic off-diagonal. -/
noncomputable section
namespace HPTBW.Six
open Five (YType jet)
open P4
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def curvature (a : ℝ) (j : ℤ) := kk a (q0 a j)
def left4 (a : ℝ) := c0L4i0 a 0 0 (curvature a)
def right4 (a : ℝ) := c4L4i4 a 0 0 (curvature a)
def x4 (a : ℝ) := solveX a (left4 a) (right4 a)
def w4 (a : ℝ) := solveW a (left4 a) (right4 a)
def left6 (a : ℝ) := c0L6i0 a (x4 a) (w4 a) (curvature a)
def right6 (a : ℝ) := c4L6i4 a (x4 a) (w4 a) (curvature a)
def x6 (a : ℝ) := solveX a (left6 a) (right6 a)
def w6 (a : ℝ) := solveW a (left6 a) (right6 a)
def tuned (a : ℝ) := center a (x4 a) (w4 a) (x6 a) (w6 a)

theorem second {a : ℝ} (ha : 0 < a) :
    c0L2i0 a = 0 ∧ c4L2i4 a = 0 := by
  have h := solve (jac_ne ha) (node420 a) (node484 a)
  rw [rawW,rawX] at h
  rw [idc0L2i0 a ha,idc4L2i4 a ha]
  exact h

theorem fourth {a : ℝ} (ha : 0 < a) :
    c0L4i0 a (x4 a) (w4 a) (curvature a) + driftA a (-1) * w4 a + driftB a (-1) * x4 a = 0 ∧
    c4L4i4 a (x4 a) (w4 a) (curvature a) + driftA a (-5) * w4 a + driftB a (-5) * x4 a = 0 :=
  solve (jac_ne ha) (left4 a) (right4 a)

theorem sixth {a : ℝ} (ha : 0 < a) :
    c0L6i0 a (x4 a) (w4 a) (curvature a) + driftA a (-1) * w6 a + driftB a (-1) * x6 a = 0 ∧
    c4L6i4 a (x4 a) (w4 a) (curvature a) + driftA a (-5) * w6 a + driftB a (-5) * x6 a = 0 :=
  solve (jac_ne ha) (left6 a) (right6 a)

variable {a : ℝ} {Y : YType} (ha : 0 < a) (hx : P4.loc a ∈ Set.Ioo (1:ℝ) (3/2)) (hy : Paper.Germ a Y)
include ha hx hy

theorem offdiag (l : Col a Y (tuned a) (-1)) (z : ℂ) :
    jet 4 (entry l (-5)) z = (P4.b4 a:ℂ) ∧
    jet 6 (entry l (-5)) z = (P4.b6 a:ℂ) := by
  obtain ⟨w,hw⟩ := rows_of ha hx hy l z
  change Rows a (tuned a) (curvature a) _ _ at w
  unfold tuned at w
  rw [← hw,← hw,eqc0L4i4 ha hx w,eqc0L6i4 ha hx w,idc0L4i4 a ha,idc0L6i4 a ha]
  exact ⟨rfl,rfl⟩

private theorem matchedLeft (hb : P4.b4 a = 0) (l : Col a Y (tuned a) (-1)) :
    Match6 l := by
  intro z j hj n hn
  obtain ⟨w,hw⟩ := rows_of ha hx hy l z
  have ho := offdiag ha hx hy l z
  rw [hb,Complex.ofReal_zero] at ho
  change Rows a (tuned a) (curvature a) _ _ at w
  unfold tuned at w
  have vanish (m : ℕ) (hm : m ≤ 6) (i : ℤ) (hi : Rows.away (-1) m i) (hm' : m ≠ 6) :
      jet m (entry l i) z = 0 :=
    (hw m i).symm.trans (w.vanish ha hx m hm i hi (fun e => (hm' e).elim)).2.2
  rcases hj with rfl|rfl <;> interval_cases n
  · exact (hw _ _).symm.trans (eqc0L0i0 ha hx w)
  · exact vanish 1 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  · rw [← hw,eqc0L2i0 ha hx w,(second ha).1,Complex.ofReal_zero]; rfl
  · exact vanish 3 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  · have hh := congrArg Complex.ofReal (fourth ha).1
    push_cast at hh
    rw [← hw,eqc0L4i0 ha hx w,hh]; rfl
  · exact vanish 5 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  · have hh := congrArg Complex.ofReal (sixth ha).1
    push_cast at hh
    rw [← hw,eqc0L6i0 ha hx w,hh,zero_add]; rfl
  · exact vanish 0 (by decide) (-5) (by unfold Rows.away; decide) (by decide)
  · exact vanish 1 (by decide) (-5) (by unfold Rows.away; decide) (by decide)
  · exact vanish 2 (by decide) (-5) (by unfold Rows.away; decide) (by decide)
  · exact vanish 3 (by decide) (-5) (by unfold Rows.away; decide) (by decide)
  · exact ho.1
  · exact vanish 5 (by decide) (-5) (by unfold Rows.away; decide) (by decide)
  · exact ho.2

omit hy in
theorem matched (hb : P4.b4 a = 0) : Both a (tuned a) := by
  intro Y hY l r
  have hl := matchedLeft ha hx hY hb l
  refine ⟨hl,?_⟩
  intro z j hj n hn
  rcases hj with rfl|rfl
  · rw [← transpose ha hY l r n z,hl z (-5) (Or.inr rfl) n hn]
    simp only [show (-5:ℤ) ≠ -1 by decide, show (-1:ℤ) ≠ -5 by decide, ite_false]
  obtain ⟨w,hw⟩ := rows_of ha hx hY r z
  change Rows a (tuned a) (curvature a) _ _ at w
  unfold tuned at w
  rw [← hw]
  interval_cases n
  · exact eqc4L0i4 ha hx w
  · exact (w.vanish ha hx 1 (by decide) (-5) (by unfold Rows.away; decide) (by decide)).2.2
  · rw [eqc4L2i4 ha hx w,(second ha).2,Complex.ofReal_zero]; rfl
  · exact (w.vanish ha hx 3 (by decide) (-5) (by unfold Rows.away; decide) (by decide)).2.2
  · have hh := congrArg Complex.ofReal (fourth ha).2
    push_cast at hh
    rw [eqc4L4i4 ha hx w,hh]; rfl
  · exact (w.vanish ha hx 5 (by decide) (-5) (by unfold Rows.away; decide) (by decide)).2.2
  · have hh := congrArg Complex.ofReal (sixth ha).2
    push_cast at hh
    rw [eqc4L6i4 ha hx w,hh,zero_add]; rfl

omit ha hx hy in
theorem centered : Both starA (tuned starA) := matched star_pos star_half star_zero

end HPTBW.Six
