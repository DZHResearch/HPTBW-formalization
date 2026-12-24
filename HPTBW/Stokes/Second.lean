import HPTBW.Reduction.Projections
import HPTBW.Stokes.Steady

/-! Exact compression of the order-two profile at the two resonant modes. -/
noncomputable section
open scoped ComplexConjugate
namespace HPTBW

def secondSpeed (α : ℝ) : ℝ := ((profileData α).G 0).1.re
def secondEta (α : ℝ) : ℝ := (unpack ((profileData α).G 0).2.1 0).re
def secondFlow (α : ℝ) : ℝ := (unpack ((profileData α).G 0).2.2 0).re

variable {α : ℝ}

private theorem second_real (ha : 0 < α) :
    let g := (profileData α).G 0
    conj g.1 = g.1 ∧ conjW g.2.1 = g.2.1 ∧ conjW g.2.2 = g.2.2 := by
  simp only [Data.G, Data.speed, Data.g, Data.f, Data.lhs, Data.rhs, profileData,
    Prod.fst_zero, Prod.snd_zero, add_zero, zero_smul, sub_zero]
  rw [← avg1_conjW]
  simp only [map_add conjW, map_sub conjW, conjW_smul, conjW_wc, conjW_Rop ha, conjW_phi,
    map_div₀, map_one, map_ofNat, and_self]

theorem second_speed (ha : 0 < α) :
    ((profileData α).G 0).1 = (secondSpeed α : ℂ) :=
  (Complex.conj_eq_iff_re.mp (second_real ha).1).symm

private theorem second_profile (α : ℝ) :
    let g := (profileData α).G 0
    g.2.1 = Rop α ((3/2:ℂ) • wc phi phi) ∧
    g.2.2 = Rop α ((3/2:ℂ) • wc phi phi) - wc phi phi := by
  have h (u : W) : u + (1/2:ℂ) • u = (3/2:ℂ) • u := by
    rw [show (3/2:ℂ) = 1 + 1/2 by norm_num, add_smul, one_smul]
  simp only [Data.G, Data.g, Data.f, Data.lhs, Data.rhs, profileData,
    Prod.fst_zero, Prod.snd_zero, add_zero, zero_smul, sub_zero, h, and_self]

private theorem second_values (ha : 0 < α) :
    let g := (profileData α).G 0
    unpack g.2.1 0 = (secondEta α : ℂ) ∧
    unpack g.2.2 0 = (secondFlow α : ℂ) ∧
    unpack g.2.1 (-2) = (harmonicE α : ℂ) ∧
    unpack g.2.1 2 = (harmonicE α : ℂ) ∧
    unpack g.2.2 (-2) = ((harmonicE α - 1/4 : ℝ) : ℂ) ∧
    unpack g.2.2 2 = ((harmonicE α - 1/4 : ℝ) : ℂ) := by
  refine ⟨(unpack_real (second_real ha).2.1 0).symm,
    (unpack_real (second_real ha).2.2 0).symm, ?_⟩
  rw [(second_profile α).1, (second_profile α).2, Paper.un_sub, Paper.un_sub,
    unpack_R_square_neg_two ha, unpack_R_square_two ha]
  norm_num [unpack_square]

/-- No cutoff on the background is needed, since the input lies in the
resonant two-dimensional subspace. -/
theorem unpack_wc_V (α x : ℝ) (v : Two) (f : W) (j : ℤ) :
    unpack (wc f (V α x v).1) j = unpack f (j+2)*v.1 + unpack f j*v.2 ∧
    unpack (wc f (V α x v).2) j =
      unpack f (j+2)*((slopeA x (wave α x):ℂ)*v.1) +
      unpack f j*((slopeB x (wave α x):ℂ)*v.2) := by
  have hn := unpack_V α x v (-2)
  have hm := unpack_V α x v 0
  norm_num at hn hm
  have hs (k : ℤ) (hk : k ∉ ({-2,0} : Finset ℤ)) :
      unpack (V α x v).1 k = 0 ∧ unpack (V α x v).2 k = 0 := by
    have hv := unpack_V α x v k
    rw [ite_eq_right (by simp at hk; exact hk.1), ite_eq_right (by simp at hk; exact hk.2)] at hv
    exact ⟨congrArg Prod.fst hv, congrArg Prod.snd hv⟩
  constructor
  · rw [unpack_wc, tsum_eq_sum (s := ({-2,0} : Finset ℤ))]
    · norm_num [Finset.sum_insert, hn.1, hm.1, sub_neg_eq_add]
    · intro k hk
      rw [(hs k hk).1, mul_zero]
  · rw [unpack_wc, tsum_eq_sum (s := ({-2,0} : Finset ℤ))]
    · norm_num [Finset.sum_insert, hn.2, hm.2, sub_neg_eq_add]
    · intro k hk
      rw [(hs k hk).2, mul_zero]

theorem second_n (ha : 0 < α) (x : ℝ) (v : Two) :
    unpack (wc ((profileData α).G 0).2.1 (V α x v).1) (-2) =
      (secondEta α:ℂ)*v.1 + (harmonicE α:ℂ)*v.2 ∧
    unpack (wc ((profileData α).G 0).2.1 (V α x v).2) (-2) =
      (secondEta α:ℂ)*((slopeA x (wave α x):ℂ)*v.1) + (harmonicE α:ℂ)*((slopeB x (wave α x):ℂ)*v.2) ∧
    unpack (wc ((profileData α).G 0).2.2 (V α x v).1) (-2) =
      (secondFlow α:ℂ)*v.1 + ((harmonicE α - 1/4:ℝ):ℂ)*v.2 ∧
    unpack (wc ((profileData α).G 0).2.2 (V α x v).2) (-2) =
      (secondFlow α:ℂ)*((slopeA x (wave α x):ℂ)*v.1) + ((harmonicE α - 1/4:ℝ):ℂ)*((slopeB x (wave α x):ℂ)*v.2) := by
  obtain ⟨e,u,en,ep,un,up⟩ := second_values ha
  have h₁ := unpack_wc_V α x v ((profileData α).G 0).2.1 (-2)
  have h₂ := unpack_wc_V α x v ((profileData α).G 0).2.2 (-2)
  norm_num [e,u,en,ep,un,up] at h₁ h₂ ⊢
  exact ⟨h₁.1,h₁.2,h₂⟩

theorem second_m (ha : 0 < α) (x : ℝ) (v : Two) :
    unpack (wc ((profileData α).G 0).2.1 (V α x v).1) 0 =
      (harmonicE α:ℂ)*v.1 + (secondEta α:ℂ)*v.2 ∧
    unpack (wc ((profileData α).G 0).2.1 (V α x v).2) 0 =
      (harmonicE α:ℂ)*((slopeA x (wave α x):ℂ)*v.1) + (secondEta α:ℂ)*((slopeB x (wave α x):ℂ)*v.2) ∧
    unpack (wc ((profileData α).G 0).2.2 (V α x v).1) 0 =
      ((harmonicE α - 1/4:ℝ):ℂ)*v.1 + (secondFlow α:ℂ)*v.2 ∧
    unpack (wc ((profileData α).G 0).2.2 (V α x v).2) 0 =
      ((harmonicE α - 1/4:ℝ):ℂ)*((slopeA x (wave α x):ℂ)*v.1) + (secondFlow α:ℂ)*((slopeB x (wave α x):ℂ)*v.2) := by
  obtain ⟨e,u,en,ep,un,up⟩ := second_values ha
  have h₁ := unpack_wc_V α x v ((profileData α).G 0).2.1 0
  have h₂ := unpack_wc_V α x v ((profileData α).G 0).2.2 0
  norm_num [e,u,en,ep,un,up] at h₁ h₂ ⊢
  exact ⟨h₁.1,h₁.2,h₂⟩

end HPTBW
