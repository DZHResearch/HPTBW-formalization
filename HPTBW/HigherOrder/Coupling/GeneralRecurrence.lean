import HPTBW.Certificates.Quartic.P4Comparison

/-! Highest Fourier harmonics of the normalized Stokes wave and the unique
minimal-length paths across the collision. Only indices strictly below
the target are used in the column recurrence. -/
noncomputable section
namespace HPTBW.General
open Finset

structure Inputs where
  K : ℕ → ℝ
  L : ℕ → ℝ
  D : ℕ → ℝ

abbrev Pair := ℝ × ℝ

def J (w : ℕ → Pair) (n : ℕ) := ∑ j ∈ range n, (w (n-j)).1 * (w j).2
def V2 (w : ℕ → Pair) (n : ℕ) := ∑ j ∈ range n, (w (n-j)).2 * (w j).2
def waveStep (u : Inputs) (n : ℕ) (w : ℕ → Pair) : Pair :=
  let h := (J w n + V2 w n / 2) / (1-u.K n)
  (h,h-J w n)

def waves (u : Inputs) : ℕ → Pair :=
  WellFounded.fix (C := fun _ => Pair) Nat.lt_wfRel.wf (fun n prior =>
  if n = 0 then 0 else if n = 1 then (1/2,1/2) else
    waveStep u n (fun j => if _h : j < n then prior j _h else 0))

theorem waves_unfold (u : Inputs) (n : ℕ) : waves u n =
  if n = 0 then 0 else if n = 1 then (1/2,1/2) else
    waveStep u n (fun j => if _h : j < n then waves u j else 0) := by
  unfold waves
  rw [WellFounded.fix_eq]


@[simp] theorem waves_zero (u : Inputs) : waves u 0 = 0 := by rw [waves_unfold]; simp
@[simp] theorem waves_one (u : Inputs) : waves u 1 = (1/2,1/2) := by rw [waves_unfold]; simp

theorem waves_step (u : Inputs) {n : ℕ} (hn : 2 ≤ n) :
    waves u n = waveStep u n (waves u) := by
  rw [waves_unfold,ite_eq_right (by omega),ite_eq_right (by omega)]
  let w := fun j => if j < n then waves u j else 0
  have he (k : Pair → ℝ) : (∑ j ∈ range n, k (w (n-j)) * (w j).2) =
      ∑ j ∈ range n, k (waves u (n-j)) * (waves u j).2 := by
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    by_cases hz : j = 0
    · subst j; simp [w]
    · simp [w,hj',show n-j < n by omega]
  change waveStep u n w = _
  unfold waveStep J V2
  rw [he Prod.fst,he Prod.snd]

def N (u : Inputs) (col : ℕ → Pair) (i : ℕ) :=
  ∑ j ∈ range i, ((waves u (i-j)).2 * (col j).1 + (waves u (i-j)).1 * (col j).2)
def F (u : Inputs) (col : ℕ → Pair) (i : ℕ) :=
  u.L i * N u col i + ∑ j ∈ range i, (waves u (i-j)).2 * (col j).2
def colStep (u : Inputs) (i : ℕ) (col : ℕ → Pair) : Pair :=
  let h := -F u col i / u.D i
  (h,u.L i*h-N u col i)

def cols (u : Inputs) : ℕ → Pair :=
  WellFounded.fix (C := fun _ => Pair) Nat.lt_wfRel.wf (fun i prior =>
  if i = 0 then (1,u.L 0) else
    colStep u i (fun j => if _h : j < i then prior j _h else 0))

theorem cols_unfold (u : Inputs) (i : ℕ) : cols u i =
  if i = 0 then (1,u.L 0) else
    colStep u i (fun j => if _h : j < i then cols u j else 0) := by
  unfold cols
  rw [WellFounded.fix_eq]


@[simp] theorem cols_zero (u : Inputs) : cols u 0 = (1,u.L 0) := by rw [cols_unfold]; simp

theorem cols_step (u : Inputs) {i : ℕ} (hi : 0 < i) :
    cols u i = colStep u i (cols u) := by
  rw [cols_unfold,ite_eq_right hi.ne']
  let c := fun j => if j < i then cols u j else 0
  have hn : N u c i = N u (cols u) i := by
    apply sum_congr rfl
    intro j hj
    simp [c,mem_range.mp hj]
  have hf : F u c i = F u (cols u) i := by
    rw [F,F,hn]
    congr 1
    apply sum_congr rfl
    intro j hj
    simp [c,mem_range.mp hj]
  change colStep u i c = _
  unfold colStep
  rw [hn,hf]

def force (u : Inputs) (p : ℕ) := F u (cols u) p

end HPTBW.General
