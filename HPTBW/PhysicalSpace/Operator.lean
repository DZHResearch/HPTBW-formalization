import HPTBW.Fourier.ProductRule
import HPTBW.PhysicalSpace.EquationEight

/-!
# Equivalence with the matrix eigenvalue problem

See `MatrixEigen` and `matrix_iff`.
-/

noncomputable section
namespace HPTBW.Physical

/-- Both rows of (20), grouped by the terms with and without a factor iμ.
p and q are the weak derivatives of the two periodic perturbations. -/
def action (α c μ : ℝ) (η u dη du h r : Fn) (p q : L) : L × L :=
  ((α:ℂ) • ((c:ℂ) • p - q - (emb (du*h) + timesL u p) -
    (emb (dη*r) + timesL η q) + (Complex.I * μ) • emb (var₁ c η u h r)),
   (α:ℂ) • ((c:ℂ) • q - (emb (du*r) + timesL u q) +
    (Complex.I * μ) • emb (var₂ c u r)) - Complex.I • disp α μ (emb h))

def output (y : L × L) : Paper.Vector :=
  fun j => (coeffL j y.1, coeffL j y.2)

theorem output_injective : Function.Injective output := by
  intro y z he
  apply Prod.ext
  · apply extL
    intro j
    rw [← coeffL_eq, ← coeffL_eq]
    exact congrArg Prod.fst (congrFun he j)
  apply extL
  intro j
  rw [← coeffL_eq, ← coeffL_eq]
  exact congrArg Prod.snd (congrFun he j)

/-- Intertwining on the entire domain, without an eigenvalue hypothesis. -/
theorem action_fourier {α e : ℝ} (ha : 0 < α) {S : Family} {A : Paper.Stokes}
    (hm : Match S A e) (μ : ℝ) {dη du h r : Fn} {p q : L}
    (hη : D (S.η e) dη) (hu : D (S.u e) du)
    (hp : WeakD (emb h) p) (hq : WeakD (emb r) q) :
    output (action α (S.c e) μ (S.η e) (S.u e) dη du h r p q) =
      Paper.linearized α A e μ (pair h r) := by
  let w := action α (S.c e) μ (S.η e) (S.u e) dη du h r p q
  have h₁ : Bloch α μ (var₁ (S.c e) (S.η e) (S.u e) h r) w.1 := by
    have hd := (((hp.const_mul (S.c e)).sub hq).sub
      (product_rule hu hp)).sub (product_rule hη hq)
    unfold var₁
    exact ⟨_,hd,rfl⟩
  have h₂ : Bloch α μ (var₂ (S.c e) (S.u e) r)
      (w.2 + Complex.I • disp α μ (emb h)) := by
    have hd := (hq.const_mul (S.c e)).sub (product_rule hu hq)
    simp only [var₂,map_sub,map_smul,w,action,sub_add_cancel]
    exact ⟨_,hd,rfl⟩
  have prod (a f : Fn) (b : Paper.Profile) (h : ∀ j, cf a j = (b j:ℂ))
      (hf : Domain f) (j : ℤ) : cf (a*f) j = Paper.cross b (cf f) j := by
    rw [← (product_sum a f (sob_abs ((sobolev_iff _).mp hf)) j).tsum_eq]
    simp only [h,Paper.cross]
  funext j
  have b₁ := (bloch_iff ha _ _ _).mp h₁ j
  have b₂ := (bloch_iff ha _ _ _).mp h₂ j
  rw [map_add,map_smul,smul_eq_mul,coeffL_eq (disp _ _ _),disp_cf,cf_emb] at b₂
  simp only [var₁,var₂,cf_sub,cf_smul,prod _ h _ hm.2.2 ⟨p,hp⟩,
    prod _ r _ hm.2.1 ⟨q,hq⟩,prod _ r _ hm.2.2 ⟨q,hq⟩,hm.1] at b₁ b₂
  apply Prod.ext
  · exact b₁.symm
  · rw [← mul_assoc Complex.I] at b₂
    exact (sub_eq_iff_eq_add.mpr b₂).symm

theorem action_iff {α e : ℝ} (ha : 0 < α) {S : Family} {A : Paper.Stokes}
    (hm : Match S A e) (μ : ℝ) {dη du h r : Fn} {p q : L}
    (hη : D (S.η e) dη) (hu : D (S.u e) du)
    (hp : WeakD (emb h) p) (hq : WeakD (emb r) q) (y : L × L) :
    action α (S.c e) μ (S.η e) (S.u e) dη du h r p q = y ↔
      Paper.linearized α A e μ (pair h r) = output y := by
  rw [← output_injective.eq_iff, action_fourier ha hm μ hη hu hp hq]

/-- The expanded H¹ → L² matrix eigenproblem (19)–(20). -/
def MatrixEigen (α c : ℝ) (η u : Fn) (μ : ℝ) (z : ℂ) : Prop :=
  ∃ (dη du h r : Fn) (p q : L), D η dη ∧ D u du ∧
    WeakD (emb h) p ∧ WeakD (emb r) q ∧ (h ≠ 0 ∨ r ≠ 0) ∧
    action α c μ η u dη du h r p q = (z • emb h,z • emb r)

theorem matrix_iff {α e : ℝ} (ha : 0 < α) {S : Family} {A : Paper.Stokes}
    (hm : Match S A e) (hη : Smooth (S.η e)) (hu : Smooth (S.u e)) (μ : ℝ) (z : ℂ) :
    MatrixEigen α (S.c e) (S.η e) (S.u e) μ z ↔ Paper.Eigen α A e μ z := by
  have out (h r : Fn) : output (z • emb h,z • emb r) = z • pair h r := by
    funext j
    simp only [output,pair,map_smul,smul_eq_mul,coeffL_eq,cf_emb,Pi.smul_apply,Prod.smul_mk]
  constructor
  · rintro ⟨dη,du,h,r,p,q,a,b,c,d,n,k⟩
    rw [action_iff ha hm μ a b c d, out] at k
    exact ⟨_,(pair_H1 h r).mpr ⟨⟨p,c⟩,q,d⟩,(pair_ne h r).mpr n,k⟩
  rintro ⟨v,hv,hn,hk⟩
  obtain ⟨h,r,rfl⟩ := pair_surj v hv
  obtain ⟨⟨p,c⟩,q,d⟩ := (pair_H1 h r).mp hv
  obtain ⟨dη,a,_⟩ := hη.derivative
  obtain ⟨du,b,_⟩ := hu.derivative
  refine ⟨dη,du,h,r,p,q,a,b,c,d,(pair_ne h r).mp hn,?_⟩
  rw [action_iff ha hm μ a b c d, out]
  exact hk

end HPTBW.Physical
