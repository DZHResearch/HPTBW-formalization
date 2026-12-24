import HPTBW.HigherOrder.Coupling.GeneralInputs
import HPTBW.HigherOrder.Resonance.ResonanceBranch

/-! Global denominator checks along the physical curve and at its
deep-water limit. -/
noncomputable section
namespace HPTBW.General.Leading
open Set Real

private theorem T_regular {p : ℕ} {f : Params → ℝ}
    (hf : Regular (test p) f) (hn : ∀ x ∈ test p, 0 ≤ f x) :
    Regular (test p) (fun x => T (f x)) :=
  ((Regular.const 1).sub hf).div ((Regular.const 1).add hf)
    (fun x hx => (add_pos_of_pos_of_nonneg zero_lt_one (hn x hx)).ne')

private theorem good_point {p : ℕ} (hp : 4 ≤ p) (x : Params) (hx : x ∈ test p) :
    0 ≤ x.1.1 ∧ 0 ≤ x.1.2 ∧ 0 < x.2 ∧ 0 < T x.1.1 := by
  have hp' : 3 < (p:ℝ) := by exact_mod_cast (show 3 < p by omega)
  rcases hx with rfl | ⟨a,ha,rfl⟩
  · exact ⟨le_rfl,le_rfl,zero_lt_one.trans (deepX_gt hp'),by simp [base,T_zero]⟩
  · exact ⟨(small_pos _).le,(small_pos _).le,(loc_spec (by linarith) ha).1,by
      change 0 < T (small a)
      rw [show T (small a) = tanh a from (tanh_small a).symm]
      exact tanh_pos ha⟩

private theorem K_ne {p : ℕ} (n : ℕ) (hn : 2 ≤ n) (x : Params) (hx : x ∈ test p) :
    1-(data p x).K n ≠ 0 := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans hn'
  apply sub_ne_zero.mpr
  apply Ne.symm
  apply LT.lt.ne
  rcases hx with rfl | ⟨a,ha,rfl⟩
  · simp only [data,base,zero_pow (show n ≠ 0 by omega),T_zero,mul_one]
    exact (div_lt_one hn0).mpr hn'
  · rw [K_point]
    apply (div_lt_one (mul_pos hn0 (tanh_pos ha))).mpr
    have h := tanh_ratio ha (show a < a*n by simpa using mul_lt_mul_of_pos_left hn' ha)
    rw [mul_assoc] at h
    exact lt_of_mul_lt_mul_left h ha.le

private theorem D_ne {p : ℕ} (hp : 4 ≤ p) {i : ℕ} (hi : 0 < i) (hip : i < p)
    (x : Params) (hx : x ∈ test p) : (data p x).D i ≠ 0 := by
  have hi' : 0 < (i:ℝ) := by exact_mod_cast hi
  have hip' : (i:ℝ) < p := by exact_mod_cast hip
  rcases hx with rfl | ⟨a,ha,rfl⟩
  · rw [← line_one,D_line hp zero_lt_one hi]
    have h : 0 < Q (line p 1) i := by simp only [Q,line]; positivity
    exact (div_pos (mul_pos hi' (sub_pos.mpr hip')) (sq_pos_of_pos h)).ne'
  · rw [D_point hp ha]
    exact (gap_pos (by exact_mod_cast (show 1 < p by omega)) ha hi' hip').ne'

theorem admissible {p : ℕ} (hp : 4 ≤ p) : Admissible p (test p) (data p) := by
  have E : Regular (test p) (fun x => x.1.1) :=
    .entire (fun _ => analyticAt_fst.comp analyticAt_fst)
  have Z : Regular (test p) (fun x => x.1.2) :=
    .entire (fun _ => analyticAt_snd.comp analyticAt_fst)
  have X : Regular (test p) (fun x => x.2) := .entire (fun _ => analyticAt_snd)
  have h := good_point hp
  have hT := T_regular E (fun x hx => (h x hx).1)
  have hQ (i : ℕ) : Regular (test p) (fun x => Q x i) := X.add (.const i)
  have hq (i : ℕ) (x : Params) (hx : x ∈ test p) : Q x i ≠ 0 :=
    (add_pos_of_pos_of_nonneg (h x hx).2.2.1 (Nat.cast_nonneg i)).ne'
  have hH (i : ℕ) : Regular (test p) (fun x => H x i) :=
    (T_regular (Z.mul (E.pow i)) fun x hx => mul_nonneg (h x hx).2.1
      (pow_nonneg (h x hx).1 _)).div hT (fun x hx => (h x hx).2.2.2.ne')
  have hM : Regular (test p) (M p) :=
    (((Regular.const ((p:ℝ)^2)).add (X.mul (hH 0))).sub
      ((hQ p).mul (hH p))).div_const (2*p)
  have hL (i : ℕ) : Regular (test p) (fun x => ell p x i) :=
    (Regular.const 1).sub ((X.add hM).div (hQ i) (hq i))
  refine ⟨?_, K_ne, fun i _ => hL i,?_,fun _ hi hip => D_ne hp hi hip⟩
  · intro n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact (T_regular (E.pow n) (fun x hx => pow_nonneg (h x hx).1 _)).div
      ((Regular.const n).mul hT) (fun x hx => (mul_pos hn' (h x hx).2.2.2).ne')
  · intro i _ _
    exact ((hH i).div (hQ i) (hq i)).sub ((hL i).pow 2)

end HPTBW.General.Leading
