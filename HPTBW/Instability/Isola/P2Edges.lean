import HPTBW.Instability.Isola.P2Geometry

/-!
# Endpoints of the unstable interval

See `Edges` and `edges`.
-/
noncomputable section
open Filter Topology Set
namespace HPTBW.Island
def Edges (ν L : ℝ) (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ν-2*L < a ∧ a < ν ∧ ν < b ∧ b < ν+2*L ∧
    ∀ t ∈ Icc (ν-2*L) (ν+2*L),
      (0 < f t ↔ t ∈ Ioo a b) ∧ (f t = 0 ↔ t = a ∨ t = b)

private theorem edges_of_order {ν L : ℝ} (hl : 0 < L) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc (ν-2*L) (ν+2*L)))
    (hm : StrictMonoOn f (Icc (ν-2*L) (ν-L/2)))
    (ha : StrictAntiOn f (Icc (ν+L/2) (ν+2*L)))
    (hp : ∀ t ∈ Icc (ν-L/2) (ν+L/2), 0 < f t)
    (hn : f (ν-2*L) < 0) (hn' : f (ν+2*L) < 0) :
    ∃ a b, Edges ν L f a b := by
  have h1 := hp _ (left_mem_Icc.mpr (by linarith))
  have h2 := hp _ (right_mem_Icc.mpr (by linarith))
  obtain ⟨a,hA,he⟩ := intermediate_value_Icc (a := ν-2*L) (b := ν-L/2) (by linarith)
    (hc.mono (Icc_subset_Icc le_rfl (by linarith))) (show (0:ℝ) ∈ Icc _ _ from ⟨hn.le,h1.le⟩)
  obtain ⟨b,hB,hf⟩ := intermediate_value_Icc' (a := ν+L/2) (b := ν+2*L) (by linarith)
    (hc.mono (Icc_subset_Icc (by linarith) le_rfl)) (show (0:ℝ) ∈ Icc _ _ from ⟨hn'.le,h2.le⟩)
  have h3 := (hm.lt_iff_lt hA (right_mem_Icc.mpr (by linarith))).mp (he.symm ▸ h1)
  have h4 := (ha.lt_iff_gt hB (left_mem_Icc.mpr (by linarith))).mp (hf.symm ▸ h2)
  refine ⟨a,b,(hm.lt_iff_lt (left_mem_Icc.mpr (by linarith)) hA).mp (by linarith),
    by linarith,by linarith,(ha.lt_iff_gt (right_mem_Icc.mpr (by linarith)) hB).mp
    (by linarith),?_⟩
  intro t ht
  by_cases h : t ≤ ν-L/2
  · have ht' : t ∈ Icc (ν-2*L) (ν-L/2) := ⟨ht.1,h⟩
    rw [mem_Ioo, and_iff_left (show t < b by linarith), or_iff_left (show t ≠ b by linarith),
        ← he]
    exact ⟨hm.lt_iff_lt hA ht',hm.eq_iff_eq ht' hA⟩
  by_cases k : ν+L/2 ≤ t
  · have ht' : t ∈ Icc (ν+L/2) (ν+2*L) := ⟨k,ht.2⟩
    rw [mem_Ioo, and_iff_right (show a < t by linarith), or_iff_right (show t ≠ a by linarith),
        ← hf]
    exact ⟨ha.lt_iff_gt hB ht',(ha.eq_iff_eq ht' hB).trans eq_comm⟩
  have ht' := hp t ⟨by linarith,by linarith⟩
  simp [mem_Ioo,ht',ht'.ne',show a < t by linarith,show t < b by linarith,
    show t ≠ a by linarith, show t ≠ b by linarith]

namespace Shape
variable {ν L D B C : ℝ} {h d : Field2} (s : Shape ν L D B C h d)
include s

theorem edges : ∃ a b : ℝ → ℝ, ∀ᶠ e in 𝓝 (0:ℝ), Edges ν L (sectionAt d e) (a e) (b e) := by
  have hl := s.len
  have hw := s.width
  have hm := mono (a := ν-2*L) (b := ν-L/2) s.ad (by
    intro t ht
    rw [s.slope]
    have hd : (t-ν)/L < 0 := div_neg_of_neg_of_pos (by linarith [ht.2]) hl
    exact mul_pos (by positivity) (neg_pos.mpr (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by norm_num) hd) (by positivity))))
  have ha := anti (a := ν+L/2) (b := ν+2*L) s.ad (by
    intro t ht
    rw [s.slope]
    have hd : 0 < t-ν := by linarith [ht.1]
    exact mul_neg_of_pos_of_neg (by positivity) (neg_neg_of_pos (by positivity)))
  have hp := tube (a := ν-L/2) (b := ν+L/2) (P := fun p => 0 < d p) (by
    intro t ht
    apply (s.ad t).continuousAt.eventually
    apply lt_mem_nhds
    rw [s.d0]
    apply mul_pos (by positivity)
    rw [sub_pos,sq_lt_one_iff_abs_lt_one,abs_lt]
    exact ⟨(lt_div_iff₀ hl).mpr (by linarith [ht.1]),(div_lt_iff₀ hl).mpr (by linarith [ht.2])⟩)
  have hn (t : ℝ) (ht : t = ν-2*L ∨ t = ν+2*L) :
      ∀ᶠ e in 𝓝 (0:ℝ), d (e,t) < 0 := by
    have hh : d (0,t) < 0 := by
      rw [s.d0]
      apply mul_neg_of_pos_of_neg (by positivity)
      rcases ht with rfl|rfl
      · rw [show (ν-2*L-ν)/L = -2 by field_simp; ring]; norm_num
      · rw [show (ν+2*L-ν)/L = 2 by field_simp; ring]; norm_num
    exact ((s.ad t).continuousAt.comp (f := fun e : ℝ => (e,t))
      (by fun_prop)).eventually (gt_mem_nhds hh)
  have hall : ∀ᶠ e in 𝓝 (0:ℝ), ∃ a b, Edges ν L (sectionAt d e) a b := by
    filter_upwards [hm,ha,hp,hn _ (.inl rfl),hn _ (.inr rfl),
      slice_cont (a := ν-2*L) (b := ν+2*L) s.ad] with e m a p n n' c
    exact edges_of_order hl c m a p n n'
  have all (e : ℝ) : ∃ a b, (∃ i j, Edges ν L (sectionAt d e) i j) →
      Edges ν L (sectionAt d e) a b := by
    by_cases he : ∃ i j, Edges ν L (sectionAt d e) i j
    · obtain ⟨i,j,hi⟩ := he
      exact ⟨i,j,fun _ => hi⟩
    exact ⟨0,0,fun h => (he h).elim⟩
  choose a b hh using all
  exact ⟨a,b,hall.mono fun e he => hh e he⟩
end Shape
end HPTBW.Island
