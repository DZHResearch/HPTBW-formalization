import HPTBW.HigherOrder.Coupling.GeneralRecurrence
import HPTBW.HigherOrder.Coupling.GeneralCorrection

/-! Clear every denominator before analytic continuation. No assumption on
intermediate denominators on the entire auxiliary slice is necessary. -/
noncomputable section
namespace HPTBW.General
open Set Filter Topology Finset

abbrev Params := (ℝ × ℝ) × ℝ

/-- A quotient of globally analytic functions. Its denominator must be
nonzero on the test set. Outside the test set the formula is guaranteed
wherever the denominator is nonzero. -/
def Regular (S : Set Params) (f : Params → ℝ) : Prop :=
  ∃ N D : Params → ℝ, (∀ x, AnalyticAt ℝ N x) ∧ (∀ x, AnalyticAt ℝ D x) ∧
    (∀ x ∈ S, D x ≠ 0) ∧ ∀ x, D x ≠ 0 → f x = N x / D x

namespace Regular
variable {S : Set Params} {f g : Params → ℝ}

theorem entire (h : ∀ x, AnalyticAt ℝ f x) : Regular S f :=
  ⟨f,fun _ => 1,h,fun _ => analyticAt_const,fun _ _ => one_ne_zero,by simp⟩

theorem const (v : ℝ) : Regular S (fun _ => v) := entire (fun _ => analyticAt_const)

theorem add (hf : Regular S f) (hg : Regular S g) : Regular S (fun x => f x + g x) := by
  obtain ⟨A,B,hA,hB,hb,hf⟩ := hf
  obtain ⟨C,D,hC,hD,hd,hg⟩ := hg
  refine ⟨fun x => A x * D x + C x * B x, fun x => B x * D x,
    fun x => ((hA x).mul (hD x)).add ((hC x).mul (hB x)),
    fun x => (hB x).mul (hD x),fun x hx => mul_ne_zero (hb x hx) (hd x hx),?_⟩
  intro x hx
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hx
  simp only [hf x h₁,hg x h₂]
  field_simp

theorem mul (hf : Regular S f) (hg : Regular S g) : Regular S (fun x => f x * g x) := by
  obtain ⟨A,B,hA,hB,hb,hf⟩ := hf
  obtain ⟨C,D,hC,hD,hd,hg⟩ := hg
  refine ⟨fun x => A x*C x,fun x => B x*D x,fun x => (hA x).mul (hC x),
    fun x => (hB x).mul (hD x),fun x hx => mul_ne_zero (hb x hx) (hd x hx),?_⟩
  intro x hx
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hx
  simp only [hf x h₁,hg x h₂,div_mul_div_comm]

theorem neg (hf : Regular S f) : Regular S (fun x => -f x) := by
  simpa using (const (-1)).mul hf

theorem sub (hf : Regular S f) (hg : Regular S g) : Regular S (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem div (hf : Regular S f) (hg : Regular S g) (hn : ∀ x ∈ S, g x ≠ 0) :
    Regular S (fun x => f x / g x) := by
  obtain ⟨A,B,hA,hB,hb,hf⟩ := hf
  obtain ⟨C,D,hC,hD,hd,hg⟩ := hg
  refine ⟨fun x => A x*D x^2,fun x => B x*D x*C x,fun x => (hA x).mul ((hD x).pow 2),
    fun x => ((hB x).mul (hD x)).mul (hC x),?_,?_⟩
  · intro x hx
    have h := hn x hx
    rw [hg x (hd x hx)] at h
    exact mul_ne_zero (mul_ne_zero (hb x hx) (hd x hx)) (fun e => h (by rw [e,zero_div]))
  · intro x hx
    obtain ⟨h,h₃⟩ := mul_ne_zero_iff.mp hx
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
    simp only [hf x h₁,hg x h₂]
    field_simp

theorem div_const (hf : Regular S f) (b : ℝ) : Regular S (fun x => f x/b) := by
  simpa only [div_eq_mul_inv] using hf.mul (const b⁻¹)

theorem pow (hf : Regular S f) (n : ℕ) : Regular S (fun x => f x^n) := by
  induction n with
  | zero => simpa using (const (S := S) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem sum {s : Finset ℕ} {F : Params → ℕ → ℝ}
    (h : ∀ i ∈ s, Regular S (fun x => F x i)) :
    Regular S (fun x => ∑ i ∈ s, F x i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (const (S := S) 0)
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

end Regular

end HPTBW.General
