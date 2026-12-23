import HPTBW.P4Location
import HPTBW.Implicit
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Analytic.Basic

/-! Root persistence for any jointly analytic scaled determinant with the
specified zero-amplitude slice. This module does not construct the determinant. -/
noncomputable section
open Filter Topology
namespace HPTBW.P4

def slope (q s : ℝ) := 2*(1-s/q)/q

def product (a : ℝ) : ℝ :=
  let x := loc a
  let s := x + wave a x
  slope x s * slope (x+4) s

theorem opposite {a : ℝ} (ha : 0 < a) : product a < 0 := by
  obtain ⟨⟨hx,_⟩,he⟩ := loc_spec ha
  have h3 : 0 < loc a + 4 := by linarith
  unfold balance at he
  apply mul_neg_of_neg_of_pos
  · apply div_neg_of_neg_of_pos _ hx
    apply mul_neg_of_pos_of_neg (by norm_num)
    rw [sub_neg,lt_div_iff₀ hx]
    linarith [wave_pos ha hx]
  · apply div_pos _ h3
    apply mul_pos (by norm_num)
    rw [sub_pos,div_lt_iff₀ h3]
    linarith [wave_pos ha h3]

def amplitude (a b : ℝ) := b / Real.sqrt (-product a)

theorem split {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < amplitude a b ∧
    ∀ f : ℂ × ℂ → ℂ, AnalyticAt ℂ f (0, Complex.I * (amplitude a b : ℂ)) →
      (∀ z : ℂ, f (0,z) = (product a:ℂ)*z^2-(b:ℂ)^2) →
      ∃ r : ℂ → ℂ, ContinuousAt r 0 ∧ r 0 = Complex.I * (amplitude a b : ℂ) ∧
        ∀ᶠ e in 𝓝 (0:ℂ), f (e,r e) = 0 ∧ 0 < (r e).im := by
  have hn := opposite ha
  have hs := Real.sqrt_pos.mpr (neg_pos.mpr hn)
  have hc : 0 < amplitude a b := div_pos hb hs
  refine ⟨hc,?_⟩
  intro f hf he
  let z : ℂ := Complex.I * (amplitude a b : ℂ)
  have hz : z ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne')
  have heq : product a * (amplitude a b)^2 = -(b^2) := by
    rw [amplitude,div_pow,Real.sq_sqrt (neg_pos.mpr hn).le]
    rw [div_neg,mul_neg,mul_div_cancel₀ _ hn.ne]
  have h0 : f (0,z) = 0 := by
    rw [he]
    unfold z
    rw [mul_pow,Complex.I_sq]
    have hh : (product a:ℂ) * (amplitude a b : ℂ)^2 = -((b:ℂ)^2) := by exact_mod_cast heq
    linear_combination -hh
  have hd : HasDerivAt (fun w => f (0,w)) ((product a:ℂ)*(2*z)) z := by
    simp only [he]
    simpa using (((hasDerivAt_id' z).pow 2).const_mul (product a:ℂ)).sub_const ((b:ℂ)^2)
  have hd' := mul_ne_zero (Complex.ofReal_ne_zero.mpr hn.ne) (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hz)
  obtain ⟨r,hr,hz0,hr0⟩ := implicitRoot_slice f z _ hd' h0 ⟨_,hf.hasStrictFDerivAt⟩ hd
  refine ⟨r,hr,hz0,hr0.and ?_⟩
  have hpos : 0 < (r 0).im := by rw [hz0]; simpa [z] using hc
  exact (Complex.continuous_im.continuousAt.comp hr).eventually (lt_mem_nhds hpos)

end HPTBW.P4
