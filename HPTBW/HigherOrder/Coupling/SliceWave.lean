import HPTBW.HigherOrder.Coupling.SlicePositive
import HPTBW.HigherOrder.Coupling.GeneralRecurrence

/-! Limits of the highest wave harmonics on the rational slice. -/
noncomputable section
namespace HPTBW.General
open Finset Filter Topology

def Leading (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  Tendsto (fun t => t^(2*n)*f t) (𝓝[>] 0) (𝓝 x)

namespace Leading
variable {f g : ℝ → ℝ} {n m k : ℕ} {x y : ℝ}

theorem zero (h : Tendsto f (𝓝[>] 0) (𝓝 x)) : Leading 0 f x := by
  simpa [Leading] using h

theorem add (h : Leading n f x) (h' : Leading n g y) :
    Leading n (fun t => f t + g t) (x+y) := by
  unfold Leading at *
  simpa only [mul_add] using h.add h'

theorem neg (h : Leading n f x) : Leading n (fun t => -f t) (-x) := by
  unfold Leading at *
  simpa only [mul_neg] using h.neg

theorem div_two (h : Leading n f x) : Leading n (fun t => f t / 2) (x/2) := by
  unfold Leading at *
  simpa only [mul_div_assoc] using h.div_const 2

theorem mul (h : Leading n f x) (h' : Leading m g y) (he : k = n+m) :
    Leading k (fun t => f t * g t) (x*y) := by
  unfold Leading at *
  apply (h.mul h').congr'
  filter_upwards with t
  rw [he,mul_add,pow_add]; ring

theorem sum {F : ℕ → ℝ → ℝ} {a : ℕ → ℝ} (s : Finset ℕ)
    (h : ∀ j ∈ s, Leading n (F j) (a j)) :
    Leading n (fun t => ∑ j ∈ s, F j t) (∑ j ∈ s, a j) := by
  unfold Leading at *
  simp_rw [mul_sum]
  exact tendsto_finsetSum s h

theorem promote (h : Leading n f x) (he : k = n+1) : Leading k f 0 := by
  have ht : Tendsto (fun t : ℝ => t^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi (0:ℝ)) (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0))).pow 2
  unfold Leading at *
  have h' := h.mul ht
  rw [mul_zero] at h'
  apply h'.congr'
  filter_upwards with t
  rw [he,mul_add,pow_add]; ring

theorem raise (h : Leading n f x) (hg : Tendsto (fun t => g t / t^2) (𝓝[>] 0) (𝓝 y))
    (hy : y ≠ 0) (he : k = n+1) : Leading k (fun t => f t / g t) (x/y) := by
  unfold Leading at *
  apply (h.div hg hy).congr'
  filter_upwards with t
  rw [Pi.div_apply,he,mul_add,pow_add,div_div_eq_mul_div,mul_one]
  ring

end Leading

variable {u : ℝ → Inputs}

private theorem wave_conv {n : ℕ} (hn : 2 ≤ n) (k : Pair → ℝ)
    (hu : ∀ i : ℕ, 0 < i → i < n → Leading (i-1) (fun t => k (waves (u t) i)) (c i))
    (hv : ∀ i : ℕ, 0 < i → i < n → Leading (i-1) (fun t => (waves (u t) i).2) (c i)) :
    Leading (n-2) (fun t => ∑ j ∈ range n, k (waves (u t) (n-j)) * (waves (u t) j).2)
      (2*((n:ℝ)^2-1)/9*c n) := by
  rw [← c_conv hn]
  have hz (t : ℝ) : (∑ j ∈ range n, k (waves (u t) (n-j)) * (waves (u t) j).2) =
      ∑ j ∈ range (n-1), k (waves (u t) (n-(j+1))) * (waves (u t) (j+1)).2 := by
    conv_lhs => arg 1; rw [← Nat.sub_add_cancel (show 1 ≤ n by omega)]
    rw [sum_range_succ']
    simp
  simp_rw [hz]
  refine Leading.sum _ (fun j hj => ?_)
  have h := mem_range.mp hj
  exact (hu (n-(j+1)) (by omega) (by omega)).mul
    (hv (j+1) (by omega) (by omega)) (by omega)

theorem wave_limit_slice
    (hK : ∀ n : ℕ, 2 ≤ n → Tendsto (fun t => (1 - (u t).K n)/t^2)
      (𝓝[>] 0) (𝓝 (((n:ℝ)^2-1)/3))) (n : ℕ) (hn : 0 < n) :
    Leading (n-1) (fun t => (waves (u t) n).1) (c n) ∧
    Leading (n-1) (fun t => (waves (u t) n).2) (c n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 1
    · subst n
      simp [Leading,c]
    have h2 : 2 ≤ n := by omega
    have hJ : Leading (n-2) (fun t => J (waves (u t)) n) (2*((n:ℝ)^2-1)/9*c n) :=
      wave_conv h2 Prod.fst (fun i hi h => (ih i h hi).1) (fun i hi h => (ih i h hi).2)
    have hV : Leading (n-2) (fun t => V2 (waves (u t)) n) (2*((n:ℝ)^2-1)/9*c n) :=
      wave_conv h2 Prod.snd (fun i hi h => (ih i h hi).2) (fun i hi h => (ih i h hi).2)
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast h2
    have hne : (n:ℝ)^2-1 ≠ 0 := by nlinarith
    have hH := (hJ.add hV.div_two).raise (g := fun t => 1-(u t).K n)
      (hK n h2) (div_ne_zero hne (by norm_num)) (by omega : n-1 = n-2+1)
    rw [show (2*((n:ℝ)^2-1)/9*c n + 2*((n:ℝ)^2-1)/9*c n/2) / (((n:ℝ)^2-1)/3) =
      c n by field_simp; ring] at hH
    have hv := hH.add (hJ.promote (by omega : n-1=n-2+1)).neg
    rw [neg_zero,add_zero] at hv
    simp only [waves_step _ h2,waveStep,sub_eq_add_neg]
    exact ⟨hH,hv⟩

end HPTBW.General
