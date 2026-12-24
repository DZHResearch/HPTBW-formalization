import HPTBW.Instability.Quintic.FiveBase
/-! Coefficients of η, V = u/c and τ = (c₀/c)^2. The row n carries τ_(n-1),
so that every convolution on the right uses strictly earlier rows. -/
noncomputable section
namespace HPTBW.Five
open Finset

def waveMul (A B : ℕ → ℤ → ℝ) (n : ℕ) (j : ℤ) : ℝ :=
  ∑ k ∈ range (n-1), ∑ i ∈ Icc (-((k:ℤ)+1)) ((k:ℤ)+1),
    A (k+1) i * B (n-(k+1)) (j-i)

private structure Row where
  h : ℤ → ℝ
  v : ℤ → ℝ
  t : ℝ

private def row (a : ℝ) (n : ℕ) (r : ℕ → Row) : Row :=
  let h := fun k => (r k).h
  let v := fun k => (r k).v
  let ev := waveMul h v n
  let vv := waveMul v v n
  let source := fun j => ev j + vv j/2
  let next := fun j =>
    if j = 1 ∨ j = -1 then (if n = 1 then (1/2:ℝ) else 0)
    else (source j + stat a j * ∑ k ∈ range (n-2), (r (k+2)).t * h (n-(k+1)) j) / (1-stat a j)
  ⟨next,fun j => next j - ev j,if n = 1 then 1 else -2 * source 1⟩

private def build (a : ℝ) : ℕ → ℕ → Row :=
  Nat.rec (motive := fun _ => ℕ → Row) (fun _ => ⟨0,0,0⟩)
    (fun n prev k => if k=n then row a n prev else prev k)

private theorem build_succ (a : ℝ) (n k : ℕ) :
    build a (n+1) k = if k=n then row a n (build a n) else build a n k := rfl

private def item (a : ℝ) (n : ℕ) := build a (n+1) n

private theorem stable (a : ℝ) {n k : ℕ} (h : k < n) : build a n k = item a k := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hk : k = n
    · rw [hk]; rfl
    · simp only [build_succ,ite_eq_right hk]; exact ih (by omega)

private theorem prod_stable (a : ℝ) (n : ℕ) (F G : Row → ℤ → ℝ) (j : ℤ) :
    waveMul (fun k => F (build a n k)) (fun k => G (build a n k)) n j =
      waveMul (fun k => F (item a k)) (fun k => G (item a k)) n j := by
  apply sum_congr rfl
  intro k hk
  have := mem_range.mp hk
  simp only [stable a (show k+1 < n by omega),stable a (show n-(k+1) < n by omega)]

private theorem step (a : ℝ) (n : ℕ) : item a n = row a n (item a) := by
  simp only [item,build_succ,ite_true]
  have aux (j : ℤ) : (∑ k ∈ range (n-2), (build a n (k+2)).t * (build a n (n-(k+1))).h j) =
      ∑ k ∈ range (n-2), (item a (k+2)).t * (item a (n-(k+1))).h j := by
    apply sum_congr rfl
    intro k hk
    have := mem_range.mp hk
    rw [stable a (show k+2 < n by omega),stable a (show n-(k+1) < n by omega)]
  simp only [row,prod_stable a n Row.h Row.v,prod_stable a n Row.v Row.v,aux]

def etaC (a : ℝ) (n : ℕ) : ℤ → ℝ := (item a n).h
def velC (a : ℝ) (n : ℕ) : ℤ → ℝ := (item a n).v
def tauC (a : ℝ) (n : ℕ) : ℝ := (item a (n+1)).t
def evaC (a : ℝ) := waveMul (etaC a) (velC a)
def vvaC (a : ℝ) := waveMul (velC a) (velC a)

theorem etaC_carrier (a : ℝ) (n : ℕ) {j : ℤ} (hj : j = 1 ∨ j = -1) :
    etaC a n j = if n=1 then 1/2 else 0 := by
  rw [etaC,step]
  simp only [row,ite_eq_left hj]

theorem etaC_off (a : ℝ) (n : ℕ) {j : ℤ} (hj : ¬(j = 1 ∨ j = -1)) :
    etaC a n j = (evaC a n j + vvaC a n j / 2 +
      stat a j * ∑ k ∈ range (n-2), tauC a (k+1) * etaC a (n-(k+1)) j) / (1-stat a j) := by
  rw [etaC,step]
  simp only [row,ite_eq_right hj]
  rfl

theorem velC_eq (a : ℝ) (n : ℕ) (j : ℤ) :
    velC a n j = etaC a n j - evaC a n j := by
  rw [velC,etaC,step]; rfl

theorem tauC_succ (a : ℝ) (n : ℕ) :
    tauC a (n+1) = -2 * (evaC a (n+2) 1 + vvaC a (n+2) 1 / 2) := by
  rw [tauC,step]
  simp only [row,show n+1+1 ≠ 1 by omega,ite_false]
  rfl

@[simp] theorem tauC_zero (a : ℝ) : tauC a 0 = 1 := by
  rw [tauC,step]
  simp only [row,zero_add,ite_true]

@[simp] theorem etaC_zero (a : ℝ) (j : ℤ) : etaC a 0 j = 0 := by
  by_cases h : j=1 ∨ j= -1
  · simp [etaC_carrier a 0 h]
  · rw [etaC_off a 0 h]; simp [evaC,vvaC,waveMul]

@[simp] theorem velC_zero (a : ℝ) (j : ℤ) : velC a 0 j = 0 := by
  rw [velC_eq]; simp [evaC,waveMul]

theorem etaC_one (a : ℝ) (j : ℤ) :
    etaC a 1 j = if j=1 ∨ j= -1 then 1/2 else 0 := by
  split
  · next h => simp [etaC_carrier a 1 h]
  · next h => rw [etaC_off a 1 h]; simp [evaC,vvaC,waveMul]

theorem velC_one (a : ℝ) (j : ℤ) :
    velC a 1 j = if j=1 ∨ j= -1 then 1/2 else 0 := by
  rw [velC_eq,etaC_one]; simp [evaC,waveMul]

end HPTBW.Five
