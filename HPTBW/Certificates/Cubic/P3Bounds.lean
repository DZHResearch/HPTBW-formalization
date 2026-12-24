import HPTBW.Foundations.Resonance
import Mathlib.Tactic.NormNum

/-! Outward integer enclosures. No trust in the generator or floating-point arithmetic. -/
noncomputable section
open Set
namespace HPTBW.P3

def D : ℤ := 10^70
theorem dp : (0:ℝ) < D := by norm_num [D]

structure Bound (I : Set ℝ) (f : ℝ → ℝ) (l h : ℤ) : Prop where
  cont : ContinuousOn f I
  spec : ∀ z ∈ I, (l:ℝ) ≤ (D:ℝ)*f z ∧ (D:ℝ)*f z ≤ h

variable {I : Set ℝ} {f g : ℝ → ℝ} {l h r s : ℤ}

theorem num (I : Set ℝ) (k : ℤ) : Bound I (fun _ => (k:ℝ)) (D*k) (D*k) :=
  ⟨continuousOn_const, by intros; simp⟩

theorem plus (a : Bound I f l h) (b : Bound I g r s) (p q : ℤ)
    (w : p = l+r ∧ q = h+s) : Bound I (fun z => f z + g z) p q := by
  rcases w with ⟨rfl,rfl⟩
  refine ⟨a.cont.add b.cont,fun z hz => ?_⟩
  push_cast
  rw [mul_add]
  exact ⟨add_le_add (a.spec z hz).1 (b.spec z hz).1,add_le_add (a.spec z hz).2 (b.spec z hz).2⟩

theorem neg (a : Bound I f l h) (p q : ℤ) (w : p = -h ∧ q = -l) :
    Bound I (fun z => -f z) p q := by
  rcases w with ⟨rfl,rfl⟩
  refine ⟨a.cont.neg,fun z hz => ?_⟩
  push_cast
  rw [mul_neg]
  exact ⟨neg_le_neg (a.spec z hz).2,neg_le_neg (a.spec z hz).1⟩

private theorem between {x y a b c d : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    {p q : ℝ} (w : ∀ u ∈ ({a,b} : Set ℝ), ∀ v ∈ ({c,d} : Set ℝ), p ≤ u*v ∧ u*v ≤ q) :
    p ≤ x*y ∧ x*y ≤ q := by
  have t : ∀ u ∈ ({a,b} : Set ℝ), p ≤ u*y ∧ u*y ≤ q := by
    intro u hu
    have hc := w u hu c (by simp)
    have hd := w u hu d (by simp)
    rcases le_total 0 u with h | h
    · exact ⟨hc.1.trans (mul_le_mul_of_nonneg_left hy.1 h),(mul_le_mul_of_nonneg_left hy.2 h).trans hd.2⟩
    · exact ⟨hd.1.trans (mul_le_mul_of_nonpos_left hy.2 h),(mul_le_mul_of_nonpos_left hy.1 h).trans hc.2⟩
  have ha := t a (by simp)
  have hb := t b (by simp)
  rcases le_total 0 y with h | h
  · exact ⟨ha.1.trans (mul_le_mul_of_nonneg_right hx.1 h),(mul_le_mul_of_nonneg_right hx.2 h).trans hb.2⟩
  · exact ⟨hb.1.trans (mul_le_mul_of_nonpos_right hx.2 h),(mul_le_mul_of_nonpos_right hx.1 h).trans ha.2⟩

theorem times (a : Bound I f l h) (b : Bound I g r s) (p q : ℤ)
    (w : (p*D ≤ l*r ∧ l*r ≤ q*D) ∧ (p*D ≤ l*s ∧ l*s ≤ q*D) ∧
         (p*D ≤ h*r ∧ h*r ≤ q*D) ∧ (p*D ≤ h*s ∧ h*s ≤ q*D)) :
    Bound I (fun z => f z * g z) p q := by
  refine ⟨a.cont.mul b.cont,fun z hz => ?_⟩
  have h1 := between (a.spec z hz) (b.spec z hz) (p := (p:ℝ)*D) (q := (q:ℝ)*D) (by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro u hu v hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact_mod_cast w.1
    · exact_mod_cast w.2.1
    · exact_mod_cast w.2.2.1
    · exact_mod_cast w.2.2.2)
  constructor
  · apply le_of_mul_le_mul_right _ dp
    linarith only [h1.1]
  · apply le_of_mul_le_mul_right _ dp
    linarith only [h1.2]

theorem recip (a : Bound I f l h) (p q : ℤ)
    (w : (0 < l ∧ 0 ≤ p ∧ p*h ≤ D*D ∧ D*D ≤ q*l) ∨
         (h < 0 ∧ q ≤ 0 ∧ D*D ≤ p*h ∧ q*l ≤ D*D)) :
    Bound I (fun z => (f z)⁻¹) p q := by
  have v : (0 < (l:ℝ) ∧ 0 ≤ (p:ℝ) ∧ (p:ℝ)*h ≤ (D:ℝ)*D ∧ (D:ℝ)*D ≤ (q:ℝ)*l) ∨
         ((h:ℝ) < 0 ∧ (q:ℝ) ≤ 0 ∧ (D:ℝ)*D ≤ (p:ℝ)*h ∧ (q:ℝ)*l ≤ (D:ℝ)*D) := by exact_mod_cast w
  have key (z) (hz : z ∈ I) : f z ≠ 0 ∧ (p:ℝ) ≤ (D:ℝ)*(f z)⁻¹ ∧ (D:ℝ)*(f z)⁻¹ ≤ q := by
    obtain ⟨L,H⟩ := a.spec z hz
    rw [← div_eq_mul_inv]
    rcases v with ⟨hl,hp,h1,h2⟩|⟨hh,hq,h1,h2⟩
    · have hf := pos_of_mul_pos_right (hl.trans_le L) dp.le
      have hq := pos_of_mul_pos_left ((mul_pos dp dp).trans_le h2) hl.le
      refine ⟨hf.ne', (le_div_iff₀ hf).2 ?_,(div_le_iff₀ hf).2 ?_⟩
      · apply le_of_mul_le_mul_right _ dp
        linarith only [h1,mul_le_mul_of_nonneg_left H hp]
      · apply le_of_mul_le_mul_right _ dp
        linarith only [h2,mul_le_mul_of_nonneg_left L hq.le]
    · have hf : f z < 0 := lt_of_not_ge fun h => (H.trans_lt hh).not_ge (mul_nonneg dp.le h)
      have hp : (p:ℝ) < 0 := lt_of_not_ge fun h => (mul_pos dp dp).not_ge (h1.trans (mul_nonpos_of_nonneg_of_nonpos h hh.le))
      refine ⟨hf.ne,(le_div_iff_of_neg hf).2 ?_,(div_le_iff_of_neg hf).2 ?_⟩
      · apply le_of_mul_le_mul_right _ dp
        linarith only [h1,mul_le_mul_of_nonpos_left H hp.le]
      · apply le_of_mul_le_mul_right _ dp
        linarith only [h2,mul_le_mul_of_nonpos_left L hq]
  exact ⟨a.cont.inv₀ (fun z hz => (key z hz).1),fun z hz => (key z hz).2⟩

theorem root (a : Bound I f l h) (p q : ℤ)
    (w : 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ l ∧ p*p ≤ l*D ∧ h*D ≤ q*q) :
    Bound I (fun z => Real.sqrt (f z)) p q := by
  have v : 0 ≤ (p:ℝ) ∧ 0 ≤ (q:ℝ) ∧ 0 ≤ (l:ℝ) ∧ (p:ℝ)*p ≤ (l:ℝ)*D ∧ (h:ℝ)*D ≤ (q:ℝ)*q := by exact_mod_cast w
  refine ⟨a.cont.sqrt,fun z hz => ?_⟩
  obtain ⟨L,H⟩ := a.spec z hz
  have hf := nonneg_of_mul_nonneg_right (v.2.2.1.trans L) dp
  have he : ((D:ℝ)*Real.sqrt (f z))^2 = (D:ℝ)*f z*D := by rw [mul_pow,Real.sq_sqrt hf]; ring
  have hn := mul_nonneg dp.le (Real.sqrt_nonneg (f z))
  constructor
  · apply (sq_le_sq₀ v.1 hn).mp
    linarith only [he,v.2.2.2.1,mul_le_mul_of_nonneg_right L dp.le]
  · apply (sq_le_sq₀ hn v.2.1).mp
    linarith only [he,v.2.2.2.2,mul_le_mul_of_nonneg_right H dp.le]

end HPTBW.P3
