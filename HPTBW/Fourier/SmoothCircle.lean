import HPTBW.Fourier.CircleDeriv
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
The one-dimensional Sobolev embedding with an explicit series constant,
and the Fourier characterization of smooth functions on the period circle.
-/
noncomputable section
open MeasureTheory AddCircle
namespace HPTBW.Physical

private def invWt (j : ℤ) : ℝ := 1 / (1 + (j:ℝ)^2)

private theorem invWt_sum : Summable invWt := by
  have h : Summable (fun n : ℕ => invWt n) := by
    let b : ℕ → ℝ := fun n => 4 / ((n:ℝ) + 1)
    apply summable_of_sum_range_le (c := b 0) (fun i => by unfold invWt; positivity)
    intro n
    calc
      _ ≤ ∑ i ∈ Finset.range n, (b i - b (i+1)) := by
        refine Finset.sum_le_sum ?_
        intro i _
        simp only [invWt, b, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
        field_simp
        nlinarith [sq_nonneg ((i:ℝ) - 1/2)]
      _ = b 0 - b n := Finset.sum_range_sub' b n
      _ ≤ b 0 := sub_le_self _ (by unfold b; positivity)
  exact .of_nat_of_neg h (by simpa [invWt] using h)

private theorem sob_sum {a : ℤ → ℂ} (ha : Sob a) (s : Finset ℤ) :
    ∑ j ∈ s, ‖a j‖ ≤ Real.sqrt ((∑' j, invWt j) * ∑' j : ℤ, (1+(j:ℝ)^2)*‖a j‖^2) := by
  let p : ℤ → ℝ := fun j => (Real.sqrt (1+(j:ℝ)^2))⁻¹
  let q : ℤ → ℝ := fun j => Real.sqrt (1+(j:ℝ)^2) * ‖a j‖
  have ep (j : ℤ) : p j ^ 2 = invWt j := by
    unfold p invWt
    rw [inv_pow, Real.sq_sqrt (by positivity), one_div]
  have eq (j : ℤ) : q j ^ 2 = (1+(j:ℝ)^2)*‖a j‖^2 := by
    unfold q
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have epq (j : ℤ) : p j * q j = ‖a j‖ := by
    unfold p q
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hs := Finset.sum_mul_sq_le_sq_mul_sq s p q
  simp only [epq, ep, eq] at hs
  apply Real.le_sqrt_of_sq_le
  exact hs.trans (mul_le_mul
    (invWt_sum.sum_le_tsum s (fun j _ => by unfold invWt; positivity))
    (Summable.sum_le_tsum s (fun j _ => by positivity) ha)
    (by positivity) (tsum_nonneg fun j => by unfold invWt; positivity))

theorem sob_abs {a : ℤ → ℂ} (h : Sob a) : Summable (fun j => ‖a j‖) :=
  summable_of_sum_le (fun _ => norm_nonneg _) (sob_sum h)

theorem sob_bound : ∃ K : ℝ, 0 < K ∧ ∀ a : ℤ → ℂ, Sob a →
    (∑' j, ‖a j‖) ^ 2 ≤ K * ∑' j : ℤ, (1+(j:ℝ)^2)*‖a j‖^2 := by
  have hp : 0 < ∑' j, invWt j :=
    lt_of_lt_of_le (by unfold invWt; positivity : 0 < invWt 0)
      (invWt_sum.le_tsum 0 (fun j _ => by unfold invWt; positivity))
  refine ⟨_, hp, ?_⟩
  intro a h
  have he := pow_le_pow_left₀ (tsum_nonneg fun j => norm_nonneg _)
    ((sob_abs h).tsum_le_of_sum_le (sob_sum h)) 2
  rw [Real.sq_sqrt (mul_nonneg hp.le (tsum_nonneg fun j => by positivity))] at he
  exact he

/-- A continuously differentiable function meets the spectral Sobolev bound. -/
theorem D.sob {f g : Fn} (h : D f g) : Sob (cf f) := by
  have hs (a : Fn) : Summable (fun j => ‖cf a j‖^2) := by
    simpa only [cf_emb] using (hasSum_sq_fourierCoeff (emb a)).summable
  refine ((hs f).add (hs g)).congr ?_
  intro j
  simp only [h.cf_eq j, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_intCast, mul_pow, sq_abs, add_mul]

private theorem rapid_of_tower {u : ℕ → Fn} (hu : ∀ n, D (u n) (u (n+1))) (m : ℕ) :
    Rapid (cf (u m)) := by
  intro n
  induction n generalizing m with
  | zero => simpa using sob_abs (hu m).sob
  | succ n ih =>
    refine ((ih m).add (ih (m+1))).congr ?_
    intro j
    simp only [(hu m).cf_eq j, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_intCast, pow_succ]
    ring

private theorem syn_eval {a : ℤ → ℂ} (ha : Summable (fun j => ‖a j‖)) (t : ℝ) :
    syn a (t : Circle) = ∑' j, a j * fourier j (t : Circle) := by
  exact ((ContinuousMap.evalCLM ℂ (t : Circle)).hasSum (syn_sum ha)).tsum_eq.symm

/-- Uniform summability of the differentiated series permits termwise differentiation. -/
theorem D_syn {a b : ℤ → ℂ} (ha : Summable (fun j => ‖a j‖))
    (hb : Summable (fun j => ‖b j‖)) (hab : ∀ j, b j = Complex.I * (j:ℂ) * a j) :
    D (syn a) (syn b) := by
  intro x
  let term (c : ℤ → ℂ) (j : ℤ) (y : ℝ) := c j * fourier j (y : Circle)
  have hn (c : ℤ → ℂ) (j : ℤ) (y : ℝ) : ‖term c j y‖ = ‖c j‖ := by
    unfold term
    rw [norm_mul, show ‖fourier j (y : Circle)‖ = 1 from _root_.Circle.norm_coe _, mul_one]
  have hd (j : ℤ) (y : ℝ) : HasDerivAt (term a j) (term b j y) y := by
    convert ((D_mode j) y).const_mul (a j) using 1
    simp only [term, hab, ContinuousMap.smul_apply, smul_eq_mul]
    ring
  have hs : Summable (fun j => term a j 0) := Summable.of_norm (by simpa only [hn] using ha)
  simp_rw [syn_eval ha, syn_eval hb]
  exact hasDerivAt_tsum hb hd (fun j y => (hn b j y).le) hs x

theorem smooth_iff (f : Fn) : Smooth f ↔ Rapid (cf f) := by
  constructor
  · rintro ⟨u, rfl, hu⟩
    exact rapid_of_tower hu 0
  intro hf
  let a (n : ℕ) (j : ℤ) : ℂ := (Complex.I * (j:ℂ))^n * cf f j
  have hs (n : ℕ) : Summable (fun j => ‖a n j‖) := by
    refine (hf n).of_nonneg_of_le (fun j => norm_nonneg _) ?_
    intro j
    simp only [a, norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (by linarith) _) (norm_nonneg _)
  refine ⟨fun n => syn (a n), cf_inj ?_, ?_⟩
  · funext j
    rw [cf_syn (hs 0)]
    simp [a]
  · intro n
    apply D_syn (hs n) (hs (n+1))
    intro j
    simp only [a, pow_succ', mul_assoc]

end HPTBW.Physical
