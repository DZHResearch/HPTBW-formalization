import HPTBW.HigherOrder.Coupling.LeadingWave
import HPTBW.HigherOrder.Coupling.GeneralInputs

/-!
# Support and leading terms of the resonant columns

See `columns` and `first`.
-/
noncomputable section
namespace HPTBW.General
open Five Finset Paper

abbrev Modes := ℕ → ℤ → ℂ
/-- j is displacement in the direction of the second resonant mode.
k is the earlier column order, n-k is the wave order. -/
def convol (w : ℕ → ℤ → ℝ) (f : Modes) (n i : ℕ) :=
  ∑ k ∈ range n, ∑ d ∈ Icc (-((n-k:ℕ):ℤ)) ((n-k:ℕ):ℤ),
    (w (n-k) d:ℂ) * f k (i-d)

def diagonal (w : ℕ → ℕ → ℂ) (f : Modes) (n i : ℕ) :=
  ∑ k ∈ range n, w (n-k) i * f k i

/-- First column of the symmetric Schur system, only at the nonnegative
displacements. All diagonal corrections are free. No path support bound is
required on the unknown column. -/
structure Column (u : Inputs) (a : ℝ) (p : ℕ) where
  h : Modes
  r : Modes
  R : ℕ → ℕ → ℂ
  U : ℕ → ℕ → ℂ
  K : ℕ → ℕ → ℂ
  top : ∀ n i : ℕ, r n i = (u.L i:ℂ)*h n i - (diagonal U h n i +
    convol (velC a) h n i + convol (etaC a) r n i)
  bot : ∀ n i : ℕ, R n i = (u.D i:ℂ)*h n i +
    (u.L i:ℂ)*(diagonal U h n i + convol (velC a) h n i + convol (etaC a) r n i) +
    diagonal K h n i + diagonal U r n i + convol (velC a) r n i
  start : h 0 0 = 1
  stop : ∀ n, h n p = 0
  off : ∀ n i : ℕ, 0 < i → i ≠ p → R n i = 0

private theorem diag_zero {n i : ℕ} (w : ℕ → ℕ → ℂ) {f : Modes} (hi : n ≤ i)
    (h : ∀ k < n, ∀ j : ℕ, k < j → f k j = 0) : diagonal w f n i = 0 := by
  apply sum_eq_zero
  intro k hk
  rw [h k (mem_range.mp hk) i ((mem_range.mp hk).trans_le hi),mul_zero]

private theorem con_zero {n i : ℕ} (w : ℕ → ℤ → ℝ) {f : Modes} (hi : n < i)
    (h : ∀ k < n, ∀ j : ℕ, k < j → f k j = 0) : convol w f n i = 0 := by
  apply sum_eq_zero
  intro k hk
  apply sum_eq_zero
  intro d hd
  have := (mem_Icc.mp hd).2
  have h' := mem_range.mp hk
  rw [show (i:ℤ)-d = ((i-d).toNat:ℤ) by omega,h k h' _ (by omega),mul_zero]

private theorem con_top {n : ℕ} (w : ℕ → ℤ → ℝ) {f : Modes}
    (h : ∀ k < n, ∀ j : ℕ, k < j → f k j = 0) :
    convol w f n n = ∑ k ∈ range n, (w (n-k) (n-k:ℕ):ℂ) * f k k := by
  apply sum_congr rfl
  intro k hk
  have h' := mem_range.mp hk
  rw [sum_eq_single ((n-k:ℕ):ℤ)]
  · rw [show (n:ℤ)-((n-k:ℕ):ℤ) = k by omega]
  · intro d hd hn
    have := (mem_Icc.mp hd).2
    rw [show (n:ℤ)-d = ((n-d).toNat:ℤ) by omega,h k h' _ (by omega),mul_zero]
  · simp

namespace Column
variable {a : ℝ} {p : ℕ} {u : Inputs} (v : Column u a p)
  (hg : ∀ i, 0 < i → i ≠ p → u.D i ≠ 0)
include hg

theorem support (n i : ℕ) (hi : n < i) :
    v.h n i = 0 ∧ v.r n i = 0 ∧ v.R n i = 0 := by
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    have h := fun k hk j hj => (ih k hk j hj).1
    have r := fun k hk j hj => (ih k hk j hj).2.1
    have e := v.bot n i
    have t := v.top n i
    simp only [diag_zero _ hi.le h,diag_zero _ hi.le r,con_zero _ hi h,con_zero _ hi r,
      add_zero,mul_zero,sub_zero] at e t
    have hz : v.h n i = 0 := by
      by_cases he : i = p
      · subst i; exact v.stop n
      rw [v.off n i (by omega) he] at e
      exact (mul_eq_zero.mp e.symm).resolve_left (Complex.ofReal_ne_zero.mpr (hg i (by omega) he))
    simp [t,e,hz]

variable (hk : ∀ n : ℕ, 2 ≤ n → u.K n = stat a n)
include hk

private theorem edge (n : ℕ)
    (ih : ∀ k < n, v.h k k = ((cols u k).1:ℂ) ∧ v.r k k = ((cols u k).2:ℂ)) :
    v.r n n = (u.L n:ℂ)*v.h n n - (N u (cols u) n:ℂ) ∧
    v.R n n = (u.D n:ℂ)*v.h n n + (force u n:ℂ) := by
  have h := fun k (_ : k < n) j hj => (v.support hg k j hj).1
  have r := fun k (_ : k < n) j hj => (v.support hg k j hj).2.1
  have ne : convol (velC a) v.h n n + convol (etaC a) v.r n n = (N u (cols u) n:ℂ) := by
    rw [con_top _ h,con_top _ r,← sum_add_distrib,N,Complex.ofReal_sum]
    apply sum_congr rfl
    intro k hkn
    rw [(ih k (mem_range.mp hkn)).1,(ih k (mem_range.mp hkn)).2,
      (highest hk (n-k)).1,(highest hk (n-k)).2]
    push_cast; rfl
  have ve : convol (velC a) v.r n n =
      ((∑ k ∈ range n, (waves u (n-k)).2 * (cols u k).2:ℝ):ℂ) := by
    rw [con_top _ r,Complex.ofReal_sum]
    apply sum_congr rfl
    intro k hkn
    rw [(ih k (mem_range.mp hkn)).2,(highest hk (n-k)).2,Complex.ofReal_mul]
  rw [v.top,v.bot,diag_zero _ le_rfl h,diag_zero _ le_rfl h,diag_zero _ le_rfl r,
    zero_add,ne,ve,force,F]
  push_cast
  constructor <;> ring

theorem columns (n : ℕ) (hn : n < p) :
    v.h n n = ((cols u n).1:ℂ) ∧ v.r n n = ((cols u n).2:ℂ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨t,e⟩ := v.edge hg hk n (fun k h => ih k h (h.trans hn))
    by_cases h : n = 0
    · subst n
      simp [v.start,N] at t
      simp [v.start,t]
    have hp : 0 < n := by omega
    rw [v.off n n hp hn.ne] at e
    have hh := (eq_div_iff (Complex.ofReal_ne_zero.mpr (hg n hp hn.ne))).mpr
      (show v.h n n * (u.D n:ℂ) = -(force u n:ℂ) by rw [mul_comm]; exact eq_neg_of_add_eq_zero_left e.symm)
    rw [cols_step u hp]
    simp only [colStep,t,hh,force]
    push_cast
    exact ⟨rfl,rfl⟩

theorem first :
    (∀ n < p, v.R n p = 0) ∧ v.R p p = (force u p:ℂ) := by
  refine ⟨fun n h => (v.support hg n p h).2.2,?_⟩
  simpa only [v.stop,mul_zero,zero_add] using (v.edge hg hk p (v.columns hg hk)).2

end Column
end HPTBW.General
