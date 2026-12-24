import HPTBW.HigherOrder.Coupling.SliceWave

/-! The first nonzero Laurent term of the finite recurrence on the
auxiliary slice. The hypotheses involve only the input multipliers. -/
noncomputable section
namespace HPTBW.General
open Finset Filter Topology

def convolution (d : ℕ → ℝ) (i : ℕ) := ∑ j ∈ range i, c (i-j)*d j

def dSlice (p : ℕ) : ℕ → ℝ :=
  WellFounded.fix (C := fun _ => ℝ) Nat.lt_wfRel.wf (fun i prior =>
  if i=0 then 1 else
    -(∑ j ∈ range i, c (i-j)*(if _h : j < i then prior j _h else 0)) /
      (2*(i:ℝ)*((p:ℝ)-i)))

theorem dSlice_unfold (p : ℕ) (i : ℕ) : dSlice p i =
  if i=0 then 1 else
    -(∑ j ∈ range i, c (i-j)*(if _h : j < i then dSlice p j else 0)) /
      (2*(i:ℝ)*((p:ℝ)-i)) := by
  unfold dSlice
  rw [WellFounded.fix_eq]


@[simp] theorem d_zero (p : ℕ) : dSlice p 0 = 1 := by rw [dSlice_unfold]; simp

theorem d_step {p i : ℕ} (hi : 0 < i) :
    dSlice p i = -convolution (dSlice p) i / (2*(i:ℝ)*((p:ℝ)-i)) := by
  rw [dSlice_unfold,ite_eq_right hi.ne',convolution]
  congr 2
  apply sum_congr rfl
  intro j hj
  simp [mem_range.mp hj]

variable {p : ℕ} {u : ℝ → Inputs}
  (hK : ∀ n : ℕ, 2 ≤ n → Tendsto (fun t => (1 - (u t).K n)/t^2)
    (𝓝[>] 0) (𝓝 (((n:ℝ)^2-1)/3)))
  (hL : ∀ i : ℕ, i ≤ p → Tendsto (fun t => (u t).L i) (𝓝[>] 0) (𝓝 2))
  (hD : ∀ i : ℕ, 0 < i → i < p → Tendsto (fun t => (u t).D i/t^2)
    (𝓝[>] 0) (𝓝 (16*(i:ℝ)*((p:ℝ)-i))))

def ColLimit (u : ℝ → Inputs) (p i : ℕ) : Prop :=
  Leading i (fun t => (cols (u t) i).1) (dSlice p i) ∧
  Leading i (fun t => (cols (u t) i).2) (2*dSlice p i)

include hK hL in
theorem force_limit_slice {i : ℕ} (hi : 0 < i) (hp : i ≤ p)
    (ih : ∀ j, j < i → ColLimit u p j) :
    Leading (i-1) (fun t => N (u t) (cols (u t)) i) (3*convolution (dSlice p) i) ∧
    Leading (i-1) (fun t => force (u t) i) (8*convolution (dSlice p) i) := by
  have hn : Leading (i-1) (fun t => N (u t) (cols (u t)) i) (3*convolution (dSlice p) i) := by
    rw [convolution,mul_sum]
    unfold N
    refine Leading.sum _ (fun j hj => ?_)
    have hji := mem_range.mp hj
    obtain ⟨h1,h2⟩ := wave_limit_slice hK (i-j) (by omega)
    obtain ⟨hx,hy⟩ := ih j hji
    have he : i-1 = i-j-1+j := by omega
    rw [show (3:ℝ)*(c (i-j)*dSlice p j) =
       c (i-j)*dSlice p j+c (i-j)*(2*dSlice p j) by ring]
    exact (h2.mul hx he).add (h1.mul hy he)
  refine ⟨hn,?_⟩
  have hv : Leading (i-1)
      (fun t => ∑ j ∈ range i, (waves (u t) (i-j)).2 * (cols (u t) j).2)
      (2*convolution (dSlice p) i) := by
    rw [convolution,mul_sum]
    refine Leading.sum _ (fun j hj => ?_)
    have hji := mem_range.mp hj
    rw [show (2:ℝ)*(c (i-j)*dSlice p j) = c (i-j)*(2*dSlice p j) by ring]
    exact (wave_limit_slice hK (i-j) (by omega)).2.mul (ih j hji).2 (by omega)
  rw [show 8*convolution (dSlice p) i =
    2*(3*convolution (dSlice p) i)+2*convolution (dSlice p) i by ring]
  exact ((Leading.zero (hL i hp)).mul hn (by omega : i-1=0+(i-1))).add hv

include hK hL hD in
theorem column_limit_slice (i : ℕ) (hi : i < p) : ColLimit u p i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hz : i = 0
    · subst i
      simp [ColLimit,Leading,hL 0 hi.le]
    have hp : 0 < i := by omega
    obtain ⟨hn,hf⟩ := force_limit_slice hK hL hp hi.le (fun j hj => ih j hj (by omega))
    have h1 : 0 < (i:ℝ) := by exact_mod_cast hp
    have h2 : 0 < (p:ℝ)-i := sub_pos.mpr (by exact_mod_cast hi)
    have hh := hf.neg.raise (g := fun t => (u t).D i)
      (hD i hp hi) (by positivity) (by omega : i=i-1+1)
    rw [show -(8*convolution (dSlice p) i)/(16*(i:ℝ)*((p:ℝ)-i)) =
      dSlice p i by rw [d_step hp]; field_simp; ring] at hh
    have hv := ((Leading.zero (hL i hi.le)).mul hh (by omega : i=0+i)).add
      (hn.promote (by omega : i=i-1+1)).neg
    rw [neg_zero,add_zero] at hv
    simp only [ColLimit, cols_step _ hp, colStep, sub_eq_add_neg]
    exact ⟨hh,hv⟩

theorem slice_limit {p : ℕ} (hp : 4 ≤ p) (u : ℝ → Inputs)
    (hK : ∀ n : ℕ, 2 ≤ n → Tendsto (fun t => (1 - (u t).K n)/t^2)
      (𝓝[>] 0) (𝓝 (((n:ℝ)^2-1)/3)))
    (hL : ∀ i : ℕ, i ≤ p → Tendsto (fun t => (u t).L i) (𝓝[>] 0) (𝓝 2))
    (hD : ∀ i : ℕ, 0 < i → i < p → Tendsto (fun t => (u t).D i/t^2)
      (𝓝[>] 0) (𝓝 (16*(i:ℝ)*((p:ℝ)-i)))) :
    Leading (p-1) (fun t => force (u t) p) (8*convolution (dSlice p) p) ∧
    0 < 8*convolution (dSlice p) p :=
  ⟨(force_limit_slice hK hL (by omega : 0 < p) le_rfl (column_limit_slice hK hL hD)).2,
   leading_positive hp _ (d_zero p) (fun _ hi _ => d_step hi)⟩

theorem slice_nonzero {p : ℕ} (hp : 4 ≤ p) (u : ℝ → Inputs)
    (hK : ∀ n : ℕ, 2 ≤ n → Tendsto (fun t => (1 - (u t).K n)/t^2)
      (𝓝[>] 0) (𝓝 (((n:ℝ)^2-1)/3)))
    (hL : ∀ i : ℕ, i ≤ p → Tendsto (fun t => (u t).L i) (𝓝[>] 0) (𝓝 2))
    (hD : ∀ i : ℕ, 0 < i → i < p → Tendsto (fun t => (u t).D i/t^2)
      (𝓝[>] 0) (𝓝 (16*(i:ℝ)*((p:ℝ)-i)))) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), force (u t) p ≠ 0 := by
  obtain ⟨h,hp'⟩ := slice_limit hp u hK hL hD
  unfold Leading at h
  filter_upwards [h.eventually (lt_mem_nhds hp')] with t ht
  exact right_ne_zero_of_mul ht.ne'

end HPTBW.General
