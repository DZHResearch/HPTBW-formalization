import HPTBW.Certificates.Quartic.P4Comparison
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The first nonvanishing term of the rational slice. -/
noncomputable section
namespace HPTBW.General
open Finset

def ρ : ℝ := 3/8
def c (n : ℕ) : ℝ := n/2 * ρ^(n-1)

theorem rho_pos : 0 < ρ := by norm_num [ρ]

private theorem sum_index (n : ℕ) :
    ∑ j ∈ range n, (j:ℝ) = n*(n-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; push_cast; ring

private theorem index_conv (n : ℕ) :
    ∑ j ∈ range n, ((n:ℝ)-j)*j = n*((n:ℝ)^2-1)/6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    simp_rw [show ∀ j : ℕ, ((n:ℝ)+1-j)*j = ((n:ℝ)-j)*j + j by intro j; ring]
    rw [sum_add_distrib,ih,sum_index]
    ring

theorem c_conv {n : ℕ} (hn : 2 ≤ n) :
    ∑ j ∈ range (n-1), c (n-(j+1))*c (j+1) =
      2*((n:ℝ)^2-1)/9*c n := by
  have hz : ∑ j ∈ range (n-1), ((n:ℝ)-↑(j+1:ℕ))*↑(j+1:ℕ) =
      n*((n:ℝ)^2-1)/6 := by
    have h := index_conv n
    conv_lhs at h => arg 1; rw [← Nat.sub_add_cancel (show 1 ≤ n by omega)]
    rw [sum_range_succ'] at h
    simpa only [Nat.cast_zero,mul_zero,add_zero] using h
  calc
    _ = ∑ j ∈ range (n-1), (((n:ℝ)-↑(j+1:ℕ))*↑(j+1:ℕ)) * (ρ^(n-2)/4) := by
      apply sum_congr rfl
      intro j hj
      obtain hj := mem_range.mp hj
      have hpow : ρ^(n-2) = ρ^(n-(j+1)-1)*ρ^(j+1-1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [c,c,hpow,Nat.cast_sub (by omega : j+1 ≤ n)]
      ring
    _ = _ := by
      rw [← sum_mul,hz,c,show n-1 = n-2+1 by omega,pow_succ]
      unfold ρ
      ring

private def T (u : ℕ → ℝ) (i : ℕ) := ∑ j ∈ range i, ((i:ℝ)-j)*u j

private theorem diff (u : ℕ → ℝ) (i : ℕ) :
    T u (i+1) = T u i + ∑ j ∈ range i, u j + u i := by
  unfold T
  rw [sum_range_succ,← sum_add_distrib]
  push_cast
  congr 1
  · exact sum_congr rfl (by intros; ring)
  · ring

private theorem diff2 (u : ℕ → ℝ) (i : ℕ) :
    T u (i+2) - 2*T u (i+1) + T u i = u (i+1) := by
  rw [diff u (i+1),diff u i,sum_range_succ]
  ring

private theorem scale_conv (d : ℕ → ℝ) (i : ℕ) (hi : 0 < i) :
    ∑ j ∈ range i, c (i-j)*d j =
      ρ^(i-1)/2*T (fun j => d j / ρ^j) i := by
  unfold T
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  obtain hj := mem_range.mp hj
  have hρ := rho_pos
  rw [c,Nat.cast_sub hj.le,show i-1 = i-j-1+j by omega,pow_add]
  field_simp

theorem leading_positive {p : ℕ} (hp : 4 ≤ p) (d : ℕ → ℝ) (h0 : d 0 = 1)
    (hr : ∀ i : ℕ, 0 < i → i < p → d i =
      -(∑ j ∈ range i, c (i-j)*d j)/(2*(i:ℝ)*((p:ℝ)-i))) :
    0 < 8 * ∑ j ∈ range p, c (p-j)*d j := by
  let u := fun j => d j / ρ^j
  have hρ := rho_pos
  have h : 0 < T u p := by
    apply P4.last_positive (by omega)
    · simp [T]
    · simp [T,u,h0]
    intro i hi
    rw [diff2]
    have h1 : 0 < ((i+1:ℕ):ℝ) := by positivity
    have h2 : 0 < (p:ℝ)-↑(i+1:ℕ) := sub_pos.mpr (by exact_mod_cast hi)
    unfold P4.weight
    change _ * (d (i+1) / ρ^(i+1)) = _
    rw [hr _ (by omega) hi,scale_conv _ _ (by omega)]
    change _ * (-(ρ^(i+1-1)/2*T u (i+1))/(2*↑(i+1:ℕ)*((p:ℝ)-↑(i+1:ℕ)))/ρ^(i+1)) = _
    rw [Nat.add_sub_cancel,pow_succ]
    field_simp
    unfold ρ
    ring
  rw [scale_conv _ _ (by omega)]
  exact mul_pos (by norm_num) (mul_pos (by positivity) h)

end HPTBW.General
