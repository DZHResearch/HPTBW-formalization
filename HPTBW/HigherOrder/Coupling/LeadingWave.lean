import HPTBW.HigherOrder.Coupling.GeneralRecurrence
import HPTBW.Instability.Quintic.FiveWave

/-!
# Highest harmonics of the wave jet

See `highest` and `highest_jet`.
-/
noncomputable section
namespace HPTBW.General
open Five Finset Paper

private theorem top_product (n : ℕ) (hn : 2 ≤ n)
    (A B : ℕ → ℤ → ℝ) (f g : ℕ → ℝ) (h0 : g 0 = 0)
    (hA : ∀ k < n, A k k = f k) (hB : ∀ k < n, B k k = g k)
    (h : ∀ {k : ℕ} {j : ℤ}, (k:ℤ) < |j| → B k j = 0) :
    waveMul A B n n = ∑ j ∈ range n, f (n-j) * g j := by
  have hr : ∑ j ∈ range n, f (n-j) * g j =
      ∑ k ∈ range (n-1), f (k+1) * g (n-(k+1)) := by
    conv_lhs => arg 1; rw [show n = n-1+1 by omega]
    rw [sum_range_succ']
    simp only [h0,mul_zero,add_zero]
    rw [← sum_range_reflect (fun j => f (n-(j+1))*g (j+1)) (n-1)]
    apply sum_congr rfl
    intro k hk
    have := mem_range.mp hk
    rw [show n-1-1-k+1 = n-(k+1) by omega,show n-(n-(k+1)) = k+1 by omega]
  rw [hr,waveMul]
  apply sum_congr rfl
  intro k hk
  have := mem_range.mp hk
  rw [sum_eq_single ((k:ℤ)+1)]
  · rw [show (n:ℤ)-(k+1) = ((n-(k+1):ℕ):ℤ) by omega,hB _ (by omega)]
    congr 1
    exact hA (k+1) (by omega)
  · intro i hi hi'
    have := (mem_Icc.mp hi).2
    rw [h (k:=n-(k+1)) (j:=(n:ℤ)-i) (by simp only [lt_abs]; omega),mul_zero]
  · simp; omega

/-- Along the outer edge of the Fourier support no speed corrections
survive. This identifies the recurrence with the Stokes coefficients. -/
theorem highest {a : ℝ} {u : Inputs} (hk : ∀ n : ℕ, 2 ≤ n → u.K n = stat a n)
    (n : ℕ) : etaC a n n = (waves u n).1 ∧ velC a n n = (waves u n).2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : 2 ≤ n
    · have e := top_product n h (etaC a) (velC a) (fun j => (waves u j).1)
        (fun j => (waves u j).2) (by simp) (fun k hh => (ih k hh).1)
          (fun k hh => (ih k hh).2) (velC_out a)
      have v := top_product n h (velC a) (velC a) (fun j => (waves u j).2)
        (fun j => (waves u j).2) (by simp) (fun k hh => (ih k hh).2)
          (fun k hh => (ih k hh).2) (velC_out a)
      change evaC a n n = J (waves u) n at e
      change vvaC a n n = V2 (waves u) n at v
      have z : (∑ k ∈ range (n-2), tauC a (k+1) * etaC a (n-(k+1)) n) = 0 := by
        apply sum_eq_zero
        intro k _
        rw [etaC_out a (by simp only [lt_abs]; omega),mul_zero]
      rw [velC_eq,etaC_off a n (by omega),z,mul_zero,add_zero,e,v]
      have hw := waves_step u h
      unfold waveStep at hw
      rw [hk n h] at hw
      exact ⟨(congrArg Prod.fst hw).symm,(congrArg Prod.snd hw).symm⟩
    · have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl|rfl <;> simp [etaC_one,velC_one]

theorem highest_jet {a : ℝ} {u : Inputs} (ha : 0 < a)
    (hk : ∀ n : ℕ, 2 ≤ n → u.K n = stat a n) {Y : YType} (hY : Paper.Germ a Y)
    (n : ℕ) (z : ℂ) :
    unpack (jet n (eta Y) z) n = ((waves u n).1:ℂ) ∧
    unpack (jet n (velN Y) z) n = ((waves u n).2:ℂ) := by
  rw [jet_eta ha hY,jet_vel ha hY,(highest hk n).1,(highest hk n).2]
  exact ⟨rfl,rfl⟩

end HPTBW.General
