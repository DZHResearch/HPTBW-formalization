import HPTBW.Certificates.Cubic.P3Bounds

/-!
# Exponential bounds by scaling and repeated squaring

See `pos` and `negative`.
-/
noncomputable section
open Set
namespace HPTBW.P3
variable {I : Set ℝ} {f : ℝ → ℝ} {l h : ℤ}

/-- A small positive argument followed by 96 squarings. -/
theorem seed (a : Bound I f l h) (p q : ℤ)
    (w : 0 ≤ l ∧ h ≤ 10*D ∧ (p-D)*2^96 ≤ l ∧ h*2^96+100*D ≤ (q-D)*2^192) :
    Bound I (fun z => Real.exp (f z / 2^96)) p q := by
  have v : 0 ≤ (l:ℝ) ∧ (h:ℝ) ≤ 10*D ∧ ((p:ℝ)-D)*2^96 ≤ l ∧
      (h:ℝ)*2^96+100*D ≤ ((q:ℝ)-D)*2^192 := by exact_mod_cast w
  refine ⟨Real.continuous_exp.comp_continuousOn (a.cont.div_const _),fun z hz => ?_⟩
  obtain ⟨L,H⟩ := a.spec z hz
  have hz0 := nonneg_of_mul_nonneg_right (v.1.trans L) dp
  have hz1 : f z ≤ 10 := by
    apply le_of_mul_le_mul_left _ dp
    linarith only [H,v.2.1]
  have hh : |f z / 2^96| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    linarith only [hz1]
  have hx := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hh)).2
  have hx' : Real.exp (f z / 2^96) ≤ 1 + f z/2^96 + 100/2^192 := by
    linarith only [hx, (sq_le_sq₀ hz0 (show (0:ℝ) ≤ 10 by norm_num)).mpr hz1]
  constructor
  · linarith only [v.2.2.1,L,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (f z / 2^96)) dp.le]
  · linarith only [v.2.2.2,H,mul_le_mul_of_nonneg_left hx' dp.le]

theorem step (n : ℕ) (a : Bound I (fun z => Real.exp (f z / 2^(n+1))) l h)
    (p q : ℤ) (w : 0 ≤ l ∧ l ≤ h ∧ p*D ≤ l*l ∧ h*h ≤ q*D) :
    Bound I (fun z => Real.exp (f z / 2^n)) p q := by
  have e : (fun z => Real.exp (f z / 2^n)) =
      (fun z => Real.exp (f z / 2^(n+1))*Real.exp (f z / 2^(n+1))) := by
    funext z
    rw [← Real.exp_add, pow_succ]
    congr 1
    ring
  rw [e]
  apply times a a
  have u := mul_le_mul_of_nonneg_left w.2.1 w.1
  have v := mul_le_mul_of_nonneg_right w.2.1 (w.1.trans w.2.1)
  rw [mul_comm h l]
  exact ⟨⟨w.2.2.1,(u.trans v).trans w.2.2.2⟩,⟨w.2.2.1.trans u,v.trans w.2.2.2⟩,
    ⟨w.2.2.1.trans u,v.trans w.2.2.2⟩,w.2.2.1.trans (u.trans v),w.2.2.2⟩

theorem finish (a : Bound I (fun z => Real.exp (f z / 2^0)) l h) :
    Bound I (fun z => Real.exp (f z)) l h := by simpa using a

theorem tanh_id (x : ℝ) :
    Real.tanh x = (Real.exp (x+x) + (-1:ℤ)) * (Real.exp (x+x) + (1:ℤ))⁻¹ := by
  rw [Real.tanh_eq, Real.exp_neg, Real.exp_add]
  push_cast
  have hx := Real.exp_pos x
  field_simp
  ring

theorem th (a : Bound I (fun z => (Real.exp (f z+f z) + (-1:ℤ)) *
    (Real.exp (f z+f z) + (1:ℤ))⁻¹) l h) :
    Bound I (fun z => Real.tanh (f z)) l h := by simpa only [tanh_id] using a

theorem pos (a : Bound I f l h) (w : 0 < l) : ∀ z ∈ I, 0 < f z := by
  exact fun z hz => pos_of_mul_pos_right ((show (0:ℝ) < l by exact_mod_cast w).trans_le (a.spec z hz).1) dp.le

theorem negative (a : Bound I f l h) (w : h < 0) : ∀ z ∈ I, f z < 0 := by
  intro z hz
  exact lt_of_not_ge fun v => ((a.spec z hz).2.trans_lt (by exact_mod_cast w : (h:ℝ) < 0)).not_ge (mul_nonneg dp.le v)

end HPTBW.P3
