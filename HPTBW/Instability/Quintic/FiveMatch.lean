import HPTBW.Instability.Quintic.FiveColumn0
import HPTBW.Instability.Quintic.FiveColumn3
import HPTBW.Instability.Quintic.FiveQuintic
import HPTBW.Instability.Quintic.FiveOpSym
import HPTBW.Instability.Quintic.FiveExtract
import HPTBW.Instability.Quintic.FiveGoal

/-! The Taylor coefficients here belong to the two columns of the original
bordered system. Both corrections solve the same real two-by-two system. -/
noncomputable section
namespace HPTBW.Five
open Raw
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def curvature (a : ℝ) (j : ℤ) := kk a (q0 a j)
def left4 (a : ℝ) := c0L4i0 a (curvature a)
def right4 (a : ℝ) := c3L4i3 a (curvature a)
def tuned (a : ℝ) :=
  center a (solveX a (left4 a) (right4 a)) (solveW a (left4 a) (right4 a))

theorem second {a : ℝ} (ha : 0 < a) :
    c0L2i0 a = 0 ∧ c3L2i3 a = 0 := by
  have h := solve (jac_ne ha) (v322 a) (v410 a)
  rw [rawW,rawX] at h
  rw [idc0L2i0 a ha,idc3L2i3 a ha]
  exact h

theorem fourth {a : ℝ} (ha : 0 < a) :
    left4 a + driftA a (-1) * (tuned a).F + driftB a (-1) * (tuned a).D = 0 ∧
    right4 a + driftA a (-4) * (tuned a).F + driftB a (-4) * (tuned a).D = 0 :=
  solve (jac_ne ha) (left4 a) (right4 a)

variable {a : ℝ} {Y : YType} (ha : 0 < a) (hx : 1/2 < P3.loc a) (hy : Paper.Germ a Y)
include ha hx hy

/-- Signed off-diagonal coefficients, without assuming the cubic vanishes. -/
theorem offdiag (l : Col a Y (tuned a) (-1)) (z : ℂ) :
    jet 3 (entry l (-4)) z = (P3.b3 a:ℂ) ∧
    jet 5 (entry l (-4)) z = (P3.b5 a:ℂ) := by
  obtain ⟨w,hw⟩ := rows_of ha hx hy l z
  unfold tuned at w
  rw [← hw,← hw,eqc0L3i3 ha hx w,eqc0L5i3 ha hx w,idc0L3i3 a ha,idc0L5i3 a ha,cubic,quintic]
  exact ⟨rfl,rfl⟩

private theorem matchedLeft (hb : P3.b3 a = 0) (l : Col a Y (tuned a) (-1)) :
    Match5 l := by
  intro z j hj n hn
  obtain ⟨w,hw⟩ := rows_of ha hx hy l z
  have ho := offdiag ha hx hy l z
  rw [hb,Complex.ofReal_zero] at ho
  unfold tuned at w
  have vanish (m : ℕ) (hm : m ≤ 5) (i : ℤ) (hi : Rows.away (-1) m i) (hm' : m ≠ 5) :
      jet m (entry l i) z = 0 :=
    (hw m i).symm.trans (w.vanish ha hx m hm i hi (fun e => (hm' e).elim)).2.2
  rcases hj with rfl|rfl <;> interval_cases n
  · exact (hw _ _).symm.trans (eqc0L0i0 ha hx w)
  · exact vanish 1 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  · rw [← hw,eqc0L2i0 ha hx w,(second ha).1,Complex.ofReal_zero]; rfl
  · exact vanish 3 (by decide) (-1) (by unfold Rows.away; decide) (by decide)
  · rw [← hw,eqc0L4i0 ha hx w]
    have hh := congrArg Complex.ofReal (fourth ha).1
    push_cast at hh
    exact hh
  · exact (hw _ _).symm.trans (eqc0L5i0 ha hx w)
  · exact vanish 0 (by decide) (-4) (by unfold Rows.away; decide) (by decide)
  · exact vanish 1 (by decide) (-4) (by unfold Rows.away; decide) (by decide)
  · exact vanish 2 (by decide) (-4) (by unfold Rows.away; decide) (by decide)
  · exact ho.1
  · exact vanish 4 (by decide) (-4) (by unfold Rows.away; decide) (by decide)
  · exact ho.2

omit hy in
theorem matched (hb : P3.b3 a = 0) : Both a (tuned a) := by
  intro Y hY l r
  have hl := matchedLeft ha hx hY hb l
  refine ⟨hl,?_⟩
  intro z j hj n hn
  rcases hj with rfl|rfl
  · rw [← transpose ha hY l r n z,hl z (-4) (Or.inr rfl) n hn]
    simp only [show (-4:ℤ) ≠ -1 by decide, show (-1:ℤ) ≠ -4 by decide, ite_false]
  obtain ⟨w,hw⟩ := rows_of ha hx hY r z
  unfold tuned at w
  rw [← hw]
  interval_cases n
  · exact eqc3L0i3 ha hx w
  · exact (w.vanish ha hx 1 (by decide) (-4) (by unfold Rows.away; decide) (by decide)).2.2
  · rw [eqc3L2i3 ha hx w,(second ha).2,Complex.ofReal_zero]; rfl
  · exact (w.vanish ha hx 3 (by decide) (-4) (by unfold Rows.away; decide) (by decide)).2.2
  · rw [eqc3L4i3 ha hx w]
    have hh := congrArg Complex.ofReal (fourth ha).2
    push_cast at hh
    exact hh
  · exact eqc3L5i3 ha hx w

omit ha hx hy in
theorem centered : Both starA (tuned starA) := matched star_pos star_half star_zero

end HPTBW.Five
