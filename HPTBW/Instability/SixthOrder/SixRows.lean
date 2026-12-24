import HPTBW.Instability.SixthOrder.SixOpGap
import HPTBW.Instability.SixthOrder.SixJac
import HPTBW.Instability.Quintic.FiveWaveSupp

/-!
# Off-resonance row equations (p = 4)

See `away` and `vanish`.
-/
open Finset
noncomputable section
namespace HPTBW.Six
open HPTBW.Five
abbrev Seq := ℕ → ℤ → ℂ
def mass (a : ℝ) (c : Center) (χ : ℤ → ℝ) (j : ℤ) (n : ℕ) :=
  ∑ k ∈ range (n+1), tauC a k * kj a c j (χ j) (n-k)

def cv (w : ℕ → ℤ → ℝ) (h : Seq) (j : ℤ) (n : ℕ) : ℂ :=
  ∑ m ∈ range n, ∑ i ∈ Icc (-((m:ℤ)+1)) ((m:ℤ)+1),
    (w (m+1) i:ℂ) * h (n-(m+1)) (j-i)

def dl (w : ℕ → ℂ) (h : Seq) (j : ℤ) (n : ℕ) : ℂ :=
  ∑ m ∈ range n, w (m+1) * h (n-(m+1)) j

structure Rows (a : ℝ) (c : Center) (χ : ℤ → ℝ) (k : ℤ) (z : ℂ) where
  h : Seq
  r : Seq
  L : Seq
  top : ∀ n ≤ 6, ∀ j, r n j = (1-(u0 a j:ℂ))*h n j -
      dl (uj a c j z) h j n - cv (velC a) h j n - cv (etaC a) r j n
  bot : ∀ n ≤ 6, ∀ j, L n j = (scaledK a (q0 a j):ℂ)*h n j -
      (1-(u0 a j:ℂ))*r n j + dl (fun l => (mass a c χ j l:ℂ)) h j n +
      dl (uj a c j z) r j n + cv (velC a) r j n
  bc : ∀ n ≤ 6, ∀ j, if j = -1 ∨ j = -5 then
      h n j = if n=0 ∧ j=k then 1 else 0 else L n j = 0

namespace Rows
variable {a : ℝ} {c : Center} {χ : ℤ → ℝ} {k : ℤ} {z : ℂ} (v : Rows a c χ k z)

def force (n : ℕ) (j : ℤ) : ℂ :=
  (1-(u0 a j:ℂ))*(dl (uj a c j z) v.h j n + cv (velC a) v.h j n + cv (etaC a) v.r j n) +
  dl (fun l => (mass a c χ j l:ℂ)) v.h j n + dl (uj a c j z) v.r j n + cv (velC a) v.r j n

theorem row (n : ℕ) (hn : n ≤ 6) (j : ℤ) :
    v.L n j = (gap a j:ℂ)*v.h n j + v.force n j := by
  rw [v.bot n hn j,v.top n hn j,force,gap]
  push_cast
  ring

theorem at_res (ha : 0 < a) (n : ℕ) (hn : n ≤ 6) (j : ℤ) (hj : j = -1 ∨ j = -5) :
    v.L n j = v.force n j := by
  rw [v.row n hn j,res_gap ha hj,Complex.ofReal_zero,zero_mul,zero_add]

theorem off (ha : 0 < a) (hx : P4.loc a ∈ Set.Ioo (1:ℝ) (3/2)) (n : ℕ) (hn : n ≤ 6) (j : ℤ)
    (hj : ¬(j = -1 ∨ j = -5)) : v.h n j = -v.force n j / (gap a j:ℂ) := by
  have hl := v.bc n hn j
  rw [ite_eq_right hj,v.row n hn j] at hl
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (denom ha hx j hj))).mpr
  rw [mul_comm]
  exact eq_neg_of_add_eq_zero_left hl

def away (k : ℤ) (n : ℕ) (j : ℤ) := (n:ℤ) < |j-k| ∨ (n:ℤ)%2 ≠ (j-k)%2

private theorem cv_out {w : ℕ → ℤ → ℝ} (h : Seq) {n : ℕ} {j : ℤ} (hj : away k n j)
    (hp : ∀ (m : ℕ) i, (m:ℤ)%2 ≠ i%2 → w m i = 0)
    (ih : ∀ l < n, ∀ i, away k l i → h l i = 0) : cv w h j n = 0 := by
  apply sum_eq_zero
  intro m hm
  have hl := mem_range.mp hm
  apply sum_eq_zero
  intro i hi
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  by_cases h0 : ((m:ℤ)+1)%2 ≠ i%2
  · rw [hp (m+1) i (by push_cast; exact h0),Complex.ofReal_zero,zero_mul]
  · rw [ih _ (by omega) _ (by unfold away at *; simp only [lt_abs] at *; omega),mul_zero]

private theorem dl_out {w : ℕ → ℂ} (h : Seq) {n : ℕ} {j : ℤ} (hj : away k n j)
    (hn : n ≤ 6) (hp : ∀ m ≤ n, m%2 = 1 → m ≠ 6 → w m = 0)
    (ih : ∀ l < n, ∀ i, away k l i → h l i = 0) (hj5 : n = 6 → j ≠ k) :
    dl w h j n = 0 := by
  apply sum_eq_zero
  intro m hm
  have hl := mem_range.mp hm
  by_cases he : (m+1)%2=1 ∧ m+1≠6
  · rw [hp _ (by omega) he.1 he.2,zero_mul]
  · rw [ih _ (by omega) _ (by unfold away at *; simp only [lt_abs] at *; omega),mul_zero]

theorem vanish (ha : 0 < a) (hx : P4.loc a ∈ Set.Ioo (1:ℝ) (3/2)) (n : ℕ) (hn : n ≤ 6) (j : ℤ)
    (hj : away k n j) (h5 : n=6 → j≠k) :
    v.h n j = 0 ∧ v.r n j = 0 ∧ v.L n j = 0 := by
  induction n using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    have ih1 (l) (hl : l < n) (i) (hi : away k l i) : v.h l i = 0 :=
      (ih l hl (by omega) i hi (by omega)).1
    have ih2 (l) (hl : l < n) (i) (hi : away k l i) : v.r l i = 0 :=
      (ih l hl (by omega) i hi (by omega)).2.1
    have hu (m : ℕ) (hm : m ≤ n) (he : m%2=1) (he' : m≠6) : uj a c j z m = 0 := by
      have : m=1 ∨ m=3 ∨ m=5 := by omega
      rcases this with rfl|rfl|rfl <;> simp [uj]
    have hg (m : ℕ) (hm : m ≤ n) (he : m%2=1) (_ : m≠6) : (mass a c χ j m:ℂ) = 0 := by
      have hq : mass a c χ j m = 0 := by
        apply sum_eq_zero
        intro l hl
        have := mem_range.mp hl
        by_cases e : l%2=1
        · rw [tauC_odd a e,zero_mul]
        · simp [kj,show m-l≠0 by omega,show m-l≠2 by omega,show m-l≠4 by omega,show m-l≠6 by omega]
      rw [hq,Complex.ofReal_zero]
    have a1 := dl_out v.h hj hn hu ih1 h5
    have a2 := cv_out v.h hj (fun _ _ e => velC_parity a e) ih1
    have a3 := cv_out v.r hj (fun _ _ e => etaC_parity a e) ih2
    have f : v.force n j = 0 := by
      rw [force,a1,a2,a3,dl_out v.h hj hn hg ih1 h5,dl_out v.r hj hn hu ih2 h5,
        cv_out v.r hj (fun _ _ e => velC_parity a e) ih2]
      ring
    have h : v.h n j = 0 := by
      by_cases e : j = -1 ∨ j = -5
      · have hh := v.bc n hn j
        rw [ite_eq_left e,ite_eq_right (by rintro ⟨rfl,rfl⟩; simp [away] at hj)] at hh
        exact hh
      · rw [v.off ha hx n hn j e,f,neg_zero,zero_div]
    rw [v.top n hn j,v.row n hn j,h,f,a1,a2,a3]
    simp

end Rows
end HPTBW.Six
