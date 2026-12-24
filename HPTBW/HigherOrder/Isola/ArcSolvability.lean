import HPTBW.ArcMain

/-! The single incoming column, with no frequency splitting term added.
Solvability of its two Fourier equations detects precisely the exceptional
set. The projection is the actual jet of the normalized operator residual. -/
noncomputable section
namespace HPTBW.General
open Finset Leading Five
set_option maxHeartbeats 1600000

def rhs (u : Inputs) (i : ℕ) :=
  ∑ j ∈ range i, (waves u (i-j)).2 * (cols u j).2

def rows (u : Inputs) (i : ℕ) (q : Pair) : Prop :=
  -u.L i*q.1 + q.2 + N u (cols u) i = 0 ∧
  (u.D i + u.L i ^ 2)*q.1 - u.L i*q.2 + rhs u i = 0

theorem eliminate (u : Inputs) (i : ℕ) (q : Pair) :
    rows u i q ↔ q.2 = u.L i*q.1 - N u (cols u) i ∧
      u.D i*q.1 + force u i = 0 := by
  change _ ∧ _ ↔ _ ∧ u.D i*q.1 + (u.L i*N u (cols u) i + rhs u i) = 0
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨by linear_combination h₁,by linear_combination h₂ + u.L i*h₁⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨by linear_combination h₁,by linear_combination h₂ - u.L i*h₁⟩

variable {p : ℕ} {a : ℝ}

theorem internal (hp : 4 ≤ p) (ha : 0 < a) (i : ℕ) (hi : 0 < i) (hip : i < p) :
    ∀ q, rows (physical p a) i q ↔ q = cols (physical p a) i := by
  have hp' : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
  let u := physical p a
  have hn : u.D i ≠ 0 := (gap_pos hp' ha (i:=(i:ℝ))
    (by exact_mod_cast hi) (by exact_mod_cast hip)).ne'
  intro q
  rw [eliminate,cols_step _ hi]
  change q.2 = u.L i*q.1-N u (cols u) i ∧ u.D i*q.1+force u i=0 ↔
    q = (-force u i/u.D i,u.L i*(-force u i/u.D i)-N u (cols u) i)
  constructor
  · rintro ⟨h₁,h₂⟩
    have he : q.1 = -force u i/u.D i := (eq_div_iff hn).mpr (by linarith)
    exact Prod.ext he (by rw [h₁,he])
  · intro he
    rw [he]
    exact ⟨rfl,by dsimp; rw [mul_div_cancel₀ _ hn,neg_add_cancel]⟩

theorem last_gap (hp : 4 ≤ p) (ha : 0 < a) : (physical p a).D p = 0 := by
  have hp' : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
  obtain ⟨hx,he⟩ := loc_spec hp' ha
  let x := loc p a
  have hq : 0 < x + p := by unfold x; linarith
  have h : 1 - (x+wave a x)/(x+p) = wave a (x+p)/(x+p) := by
    field_simp
    change wave a x + wave a (x+p) = p at he
    linarith
  change Real.tanh (a*(x+p))/(Real.tanh a*(x+p)) - (1 - (x+wave a x)/(x+p))^2 = 0
  rw [h,div_pow,wave_sq ha hq]
  have ht := tanh_pos ha
  field_simp
  ring

theorem compatibility (hp : 4 ≤ p) (ha : 0 < a) :
    (∃ q, rows (physical p a) p q) ↔ a ∈ AllOp.exceptional p := by
  simp only [eliminate,last_gap hp ha,zero_mul,zero_add,AllOp.exceptional,Set.mem_ofPred_eq]
  exact ⟨fun ⟨_,_,h⟩ => ⟨ha,h⟩,fun ⟨_,h⟩ => ⟨(0,_),rfl,h⟩⟩

theorem perturbation (hp : 4 ≤ p) (ha : 0 < a) {Y : YType} (hy : Paper.Germ a Y)
    (c : Leading.Path) (v : AllOp.Col p a (loc p a) Y 0) :
    (∀ n < p, jet n (c.residual v p) 0 = 0) ∧
    jet p (c.residual v p) 0 = (AllOp.leading p a:ℂ) ∧
    (jet p (c.residual v p) 0 = 0 ↔ ∃ q, rows (physical p a) p q) ∧
    (0 < AllOp.rate p a ↔ ¬ ∃ q, rows (physical p a) p q) := by
  obtain ⟨h,h'⟩ := c.coupling_jet v ha hp hy
  refine ⟨h,h',?_,?_⟩
  · rw [compatibility hp ha,h',Complex.ofReal_eq_zero]
    simp [AllOp.exceptional,ha]
  · rw [compatibility hp ha]
    exact (AllOp.all_depths hp ha).2.2.1

theorem operator_test (hp : 4 ≤ p) (ha : 0 < a) :
    ∃ (Y : YType) (_ : Paper.Germ a Y)
      (l : AllOp.Col p a (loc p a) Y 0) (r : AllOp.Col p a (loc p a) Y (-(p:ℤ))),
      Arc.Full l r ∧
      (∀ i, 0 < i → i < p → ∀ q, rows (physical p a) i q ↔ q = cols (physical p a) i) ∧
      ∀ c : Leading.Path,
        (∀ n < p, jet n (c.residual l p) 0 = 0) ∧
        jet p (c.residual l p) 0 = (AllOp.leading p a:ℂ) ∧
        (jet p (c.residual l p) 0 = 0 ↔ ∃ q, rows (physical p a) p q) ∧
        (0 < AllOp.rate p a ↔ ¬ ∃ q, rows (physical p a) p q) := by
  have hp' : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
  obtain ⟨_,Y,hY,l,r,h⟩ := AllOp.physical_reduction ha hp'
  exact ⟨Y,hY,l,r,h,internal hp ha,fun c => perturbation hp ha hY c l⟩

theorem fourth_compatible : ∃ q, rows (physical 4 Six.starA) 4 q :=
  (compatibility (by decide) Six.star_pos).mpr AllOp.sixth_isola.2.2.2.1
end HPTBW.General
