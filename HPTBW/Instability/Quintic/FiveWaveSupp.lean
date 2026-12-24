import HPTBW.Instability.Quintic.FiveWaveRec
/-! The exact support and reflection rules for all orders of the wave. -/
noncomputable section
open Finset
namespace HPTBW.Five

private def Outside (n : ℕ) (j : ℤ) : Prop := (n:ℤ) < |j| ∨ (n:ℤ)%2 ≠ j%2
private structure Shape (n : ℕ) (f : ℤ → ℝ) : Prop where
  refl : ∀ j, f (-j) = f j
  supp : ∀ j, Outside n j → f j = 0

private theorem prod_shape (n : ℕ) {A B : ℕ → ℤ → ℝ}
    (hf : ∀ k < n, Shape k (A k)) (hg : ∀ k < n, Shape k (B k)) :
    Shape n (waveMul A B n) := by
  constructor
  · intro j
    apply sum_congr rfl
    intro k hk
    have := mem_range.mp hk
    apply sum_bij (fun i _ => -i)
    · intro i hi
      simp only [mem_Icc] at hi ⊢
      omega
    · intro i _ m _ h
      exact neg_injective h
    · intro i hi
      refine ⟨-i,?_,neg_neg i⟩
      simp only [mem_Icc] at hi ⊢
      omega
    · intro i hi
      rw [(hf (k+1) (by omega)).refl, show -j-i = -(j - -i) by omega,
        (hg (n-(k+1)) (by omega)).refl]
  · intro j hj
    apply sum_eq_zero
    intro k hk
    have := mem_range.mp hk
    apply sum_eq_zero
    intro i _
    by_cases h : Outside (k+1) i
    · rw [(hf (k+1) (by omega)).supp i h,zero_mul]
    · have h' : Outside (n-(k+1)) (j-i) := by
        unfold Outside at *
        simp only [lt_abs] at h hj ⊢
        omega
      rw [(hg (n-(k+1)) (by omega)).supp _ h',mul_zero]

private theorem shape (a : ℝ) (n : ℕ) :
    Shape n (etaC a n) ∧ Shape n (velC a n) ∧
    (∀ k, n = k + 1 → k % 2 = 1 → tauC a k = 0) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have he : Shape n (evaC a n) :=
      prod_shape n (A:=etaC a) (B:=velC a) (fun k hk => (ih k hk).1) (fun k hk => (ih k hk).2.1)
    have hv : Shape n (vvaC a n) :=
      prod_shape n (A:=velC a) (B:=velC a) (fun k hk => (ih k hk).2.1) (fun k hk => (ih k hk).2.1)
    have ht : Shape n (etaC a n) := by
      constructor
      · intro j
        by_cases h : j=1 ∨ j= -1
        · rw [etaC_carrier a n h,etaC_carrier a n (show -j=1 ∨ -j= -1 by omega)]
        · have hk : stat a (-j) = stat a j := by simp [stat,symbol_neg]
          have hs : (∑ k ∈ range (n-2), tauC a (k+1)*etaC a (n-(k+1)) (-j)) =
              ∑ k ∈ range (n-2), tauC a (k+1)*etaC a (n-(k+1)) j := by
            apply sum_congr rfl
            intro k hk
            have := mem_range.mp hk
            rw [(ih (n-(k+1)) (by omega)).1.refl]
          rw [etaC_off a n (show ¬(-j=1 ∨ -j= -1) by omega),etaC_off a n h,
            he.refl,hv.refl,hk,hs]
      · intro j hj
        by_cases h : j=1 ∨ j= -1
        · have h1 : n ≠ 1 := by
            unfold Outside at hj
            rcases h with rfl|rfl <;> norm_num at hj <;> omega
          rw [etaC_carrier a n h, ite_eq_right h1]
        · have hs : (∑ k ∈ range (n-2), tauC a (k+1)*etaC a (n-(k+1)) j) = 0 := by
            apply sum_eq_zero
            intro k hk
            have := mem_range.mp hk
            by_cases hodd : (k+1)%2 = 1
            · rw [(ih (k+2) (by omega)).2.2 (k+1) rfl hodd,zero_mul]
            · have ho : Outside (n-(k+1)) j := by
                unfold Outside at *
                omega
              rw [(ih (n-(k+1)) (by omega)).1.supp j ho,mul_zero]
          rw [etaC_off a n h,he.supp j hj,hv.supp j hj,hs]
          simp
    refine ⟨ht,⟨?_,?_⟩,?_⟩
    · intro j
      rw [velC_eq,velC_eq,ht.refl,he.refl]
    · intro j hj
      rw [velC_eq,ht.supp j hj,he.supp j hj,sub_zero]
    · intro k hk ho
      cases k with
      | zero => omega
      | succ k =>
        have hz : Outside n 1 := by unfold Outside; omega
        rw [tauC_succ,← hk,he.supp 1 hz,hv.supp 1 hz]
        simp

theorem etaC_neg (a : ℝ) (n : ℕ) (j : ℤ) : etaC a n (-j) = etaC a n j :=
  (shape a n).1.refl j
theorem velC_neg (a : ℝ) (n : ℕ) (j : ℤ) : velC a n (-j) = velC a n j :=
  (shape a n).2.1.refl j
theorem etaC_out (a : ℝ) {n : ℕ} {j : ℤ} (h : (n:ℤ) < |j|) : etaC a n j = 0 :=
  (shape a n).1.supp j (.inl h)
theorem velC_out (a : ℝ) {n : ℕ} {j : ℤ} (h : (n:ℤ) < |j|) : velC a n j = 0 :=
  (shape a n).2.1.supp j (.inl h)
theorem etaC_parity (a : ℝ) {n : ℕ} {j : ℤ} (h : (n:ℤ)%2 ≠ j%2) : etaC a n j = 0 :=
  (shape a n).1.supp j (.inr h)
theorem velC_parity (a : ℝ) {n : ℕ} {j : ℤ} (h : (n:ℤ)%2 ≠ j%2) : velC a n j = 0 :=
  (shape a n).2.1.supp j (.inr h)
theorem tauC_odd (a : ℝ) {n : ℕ} (h : n%2 = 1) : tauC a n = 0 :=
  (shape a (n+1)).2.2 n rfl h

end HPTBW.Five
