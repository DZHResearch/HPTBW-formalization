import HPTBW.Certificates.Cubic.P3Low
import HPTBW.Certificates.Cubic.P3High
import HPTBW.Certificates.Cubic.P3Certificate
import HPTBW.Certificates.Cubic.P3Split
import HPTBW.Certificates.Cubic.P3Scale

/-! Certified zero of the cubic formula and strict bounds on the quintic formula.
These are claims about explicit real expressions. The derivation from the full
operator, including the identification with its Taylor coefficients, is in docs/P3.md. -/
noncomputable section
open Set Filter Topology
namespace HPTBW.P3
attribute [local irreducible] b3Core b5Core
set_option maxHeartbeats 1000000

def left : ℝ := 1.1862011336998
def right : ℝ := 1.1862011337000

private theorem box : Bound (Icc left right) id
    11862011336998000000000000000000000000000000000000000000000000000000000
    11862011337000000000000000000000000000000000000000000000000000000000000 := by
  refine ⟨continuousOn_id, fun z hz => ?_⟩
  change left ≤ z ∧ z ≤ right at hz
  norm_num [left,right,D] at hz ⊢
  constructor <;> linarith

theorem cubic_crossing : b3 left < 0 ∧ 0 < b3 right := by
  have lo : left = scaled 11862011336998000000000000000000000000000000000000000000000000000000000 := by
    norm_num [left,scaled,D]
  have hi : right = scaled 11862011337000000000000000000000000000000000000000000000000000000000000 := by
    norm_num [right,scaled,D]
  rw [lo,hi]
  exact ⟨negative (lowCert (fixed univ _)) (by decide +kernel) 0 (mem_univ _),
    pos (highCert (fixed univ _)) (by decide +kernel) 0 (mem_univ _)⟩

theorem quintic_bound {a : ℝ} (ha : a ∈ Icc left right) :
    0.0534433 < b5 a ∧ b5 a < 0.0534442 := by
  have h := (midCert box).2.spec a ha
  change _ ≤ (D:ℝ)*b5 a ∧ (D:ℝ)*b5 a ≤ _ at h
  generalize b5 a = y at h ⊢
  norm_num [D] at h
  constructor <;> linarith only [h]

/-- Existence is local. Neither global uniqueness nor spectral realization is assumed. -/
theorem critical_fifth :
    ∃ a ∈ Ioo left right, 0 < a ∧ loc a ∈ Ioo (0:ℝ) 1 ∧
      wave a (loc a) + wave a (loc a + 3) = 3 ∧ b3 a = 0 ∧
      0.0534433 < b5 a ∧ b5 a < 0.0534442 := by
  have hc : ContinuousOn b3 (Icc left right) := (midCert box).1.cont
  obtain ⟨a,ha,h⟩ := intermediate_value_Ioo (by norm_num [left,right] : left ≤ right) hc
    (show (0:ℝ) ∈ Ioo _ _ from cubic_crossing)
  have hp := lt_trans (show 0 < left by norm_num [left]) ha.1
  have hs := loc_spec hp
  exact ⟨a,ha,hp,hs.1,sub_eq_zero.mp hs.2,h,quintic_bound (Ioo_subset_Icc_self ha)⟩

theorem third_in_box {a : ℝ} (ha : a ∈ Icc left right) : Third a (loc a) := by
  apply third (lt_of_lt_of_le (by norm_num [left] : 0 < left) ha.1)
  have h := ((midLoc box).spec a ha).1
  change _ ≤ (D:ℝ)*loc a at h
  generalize loc a = x at h ⊢
  norm_num [D] at h
  linarith

theorem critical_collision :
    ∃ a ∈ Ioo left right, Third a (loc a) ∧ b3 a = 0 ∧ b5 a ≠ 0 := by
  obtain ⟨a,ha,_,_,_,h3,h5,_⟩ := critical_fifth
  exact ⟨a,ha,third_in_box (Ioo_subset_Icc_self ha),h3,
    (lt_trans (by norm_num : (0:ℝ) < 0.0534433) h5).ne'⟩

/-- Conditional analytic persistence, specialized to the certified coefficients. -/
theorem critical_split :
    ∃ a ∈ Ioo left right, b3 a = 0 ∧ 0 < amplitude a (b5 a) ∧
      ∀ f : ℂ × ℂ → ℂ, AnalyticAt ℂ f (0, Complex.I * (amplitude a (b5 a) : ℂ)) →
        (∀ z : ℂ, f (0,z) = (product a:ℂ)*z^2-(b5 a:ℂ)^2) →
        ∃ r : ℂ → ℂ, ContinuousAt r 0 ∧ r 0 = Complex.I * (amplitude a (b5 a) : ℂ) ∧
          ∀ᶠ e in 𝓝 (0:ℂ), f (e,r e) = 0 ∧ 0 < (r e).im := by
  obtain ⟨a,ha,hp,_,_,h3,h5,_⟩ := critical_fifth
  have hb : 0 < b5 a := lt_trans (by norm_num : (0:ℝ) < 0.0534433) h5
  exact ⟨a,ha,h3,split hp hb⟩

end HPTBW.P3
