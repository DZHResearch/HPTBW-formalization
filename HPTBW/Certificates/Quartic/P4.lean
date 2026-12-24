import HPTBW.Certificates.Quartic.P4Comparison
import HPTBW.Certificates.Quartic.P4Low
import HPTBW.Certificates.Quartic.P4High
import HPTBW.Certificates.Quartic.P4Certificate

/-! Certified zero of the quartic formula and strict bounds on the sextic formula.
These are claims about explicit real expressions. The derivation from the full
operator, including the identification with its Taylor coefficients, is in docs/P4.md. -/
noncomputable section
open Set Filter Topology
namespace HPTBW.P4
open HPTBW.P3
attribute [local irreducible] b4 b6
set_option maxHeartbeats 1000000

def left : ℝ := 0.77617355837558051
def right : ℝ := 0.77617355837558052

private theorem box : Bound (Icc left right) id
    7761735583755805100000000000000000000000000000000000000000000000000000
    7761735583755805200000000000000000000000000000000000000000000000000000 := by
  refine ⟨continuousOn_id, fun z hz => ?_⟩
  change left ≤ z ∧ z ≤ right at hz
  norm_num [left,right,D] at hz ⊢
  constructor <;> linarith

theorem quartic_crossing : b4 left < 0 ∧ 0 < b4 right := by
  have lo : left = scaled 7761735583755805100000000000000000000000000000000000000000000000000000 := by
    norm_num [left,scaled,D]
  have hi : right = scaled 7761735583755805200000000000000000000000000000000000000000000000000000 := by
    norm_num [right,scaled,D]
  rw [lo,hi]
  exact ⟨negative (lowCert (fixed univ _)) (by decide +kernel) 0 (mem_univ _),
    pos (highCert (fixed univ _)) (by decide +kernel) 0 (mem_univ _)⟩

theorem sextic_bound {a : ℝ} (ha : a ∈ Icc left right) :
    0.48620062 < b6 a ∧ b6 a < 0.48620067 := by
  have h := (midCert box).2.spec a ha
  change _ ≤ (D:ℝ)*b6 a ∧ (D:ℝ)*b6 a ≤ _ at h
  generalize b6 a = y at h ⊢
  norm_num [D] at h
  constructor <;> linarith only [h]

theorem location {a : ℝ} (ha : a ∈ Icc left right) :
    loc a ∈ Ioo (1:ℝ) (3/2) := by
  have h := (midLoc box).spec a ha
  change _ ≤ (D:ℝ)*loc a ∧ (D:ℝ)*loc a ≤ _ at h
  generalize loc a = y at h ⊢
  norm_num [D] at h
  constructor <;> linarith only [h]

/-- Existence is local. This theorem concerns the two explicit real expressions. -/
theorem critical_sixth :
    ∃ a ∈ Ioo left right, 0 < a ∧ loc a ∈ Ioo (1:ℝ) (3/2) ∧
      wave a (loc a) + wave a (loc a + 4) = 4 ∧ b4 a = 0 ∧
      0.48620062 < b6 a ∧ b6 a < 0.48620067 := by
  have hc : ContinuousOn b4 (Icc left right) := (midCert box).1.cont
  obtain ⟨a,ha,h⟩ := intermediate_value_Ioo (by norm_num [left,right] : left ≤ right) hc
    (show (0:ℝ) ∈ Ioo _ _ from quartic_crossing)
  have hp := lt_trans (show 0 < left by norm_num [left]) ha.1
  have hs := loc_spec hp
  exact ⟨a,ha,hp,location (Ioo_subset_Icc_self ha),sub_eq_zero.mp hs.2,h,sextic_bound (Ioo_subset_Icc_self ha)⟩

end HPTBW.P4
