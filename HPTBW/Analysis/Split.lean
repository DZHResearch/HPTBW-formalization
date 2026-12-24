import Mathlib.Analysis.Calculus.Deriv.Add
import HPTBW.Reduction.Schur
import HPTBW.Analysis.Implicit
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Complex splitting of the reduced roots

See `root_im` and `complex_split`.
-/

noncomputable section
open Filter Topology
namespace HPTBW.Blocks

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

def root (δ b c : ℝ) : ℂ := δ + Complex.I * (Real.sqrt (-(b*c)) : ℂ)

theorem root_im {δ b c : ℝ} (hs : b*c < 0) : 0 < (root δ b c).im := by
  simpa [root] using Real.sqrt_pos.mpr (neg_pos.mpr hs)

theorem complex_split (L : Blocks X) (δ b c : ℝ) (hs : b*c < 0)
    (hreg : L.Regular (0, root δ b c))
    (hn : ∀ w : ℂ, L.reduced (0,w) e₁ = (δ-w,(c:ℂ)))
    (hm : ∀ w : ℂ, L.reduced (0,w) e₂ = ((b:ℂ),δ-w)) :
    ∃ r : ℂ → ℂ, ContinuousAt r 0 ∧ r 0 = root δ b c ∧
    ∀ᶠ e in 𝓝 (0:ℂ), ∃ v w, v ≠ 0 ∧ L.row (e,r e) v w = 0 := by
  let z := root δ b c
  have hz : 0 < z.im := root_im hs
  have hb : (L.reduced (0,z) e₂).1 ≠ 0 := by
    rw [hm]
    exact Complex.ofReal_ne_zero.mpr (left_ne_zero_of_mul hs.ne)
  have hd : (fun w : ℂ => L.det (0,w)) =
      fun w : ℂ => (w - δ)*(w - δ) - b*c := by
    funext w
    simp only [det, hn w, hm w]
    ring
  have h0 : L.det (0,z) = 0 := by
    change (fun w => L.det (0,w)) z = 0
    rw [hd]
    have ht : (Real.sqrt (-(b*c)) : ℂ)^2 = -((b:ℂ)*c) := by
      exact_mod_cast Real.sq_sqrt (neg_pos.mpr hs).le
    simp only [z, root, add_sub_cancel_left]
    rw [← pow_two, mul_pow, Complex.I_sq, ht]
    ring
  have hder : HasDerivAt (fun w : ℂ => L.det (0,w)) (2*(z-δ)) z := by
    rw [hd]
    have k : HasDerivAt (fun t : ℂ => t - δ) 1 z := (hasDerivAt_id' z).sub_const (δ:ℂ)
    convert (k.mul k).sub_const ((b:ℂ)*c) using 1
    ring
  have hne : 2*(z-(δ:ℂ)) ≠ 0 := by
    apply mul_ne_zero (by norm_num)
    apply sub_ne_zero.mpr
    intro he
    simp [he] at hz
  obtain ⟨r,hr,hr0,hrf⟩ := implicitRoot_slice L.det z _ hne h0 (L.regular_det hreg) hder
  have ht : Tendsto (fun e => (e,r e)) (𝓝 (0:ℂ)) (𝓝 ((0:ℂ),z)) := by
    rw [← hr0]
    exact tendsto_id.prodMk_nhds hr
  refine ⟨r,hr,hr0,?_⟩
  filter_upwards [hrf,ht.eventually (L.local_lift hreg hb)] with e h1 h2
  exact h2 h1

end HPTBW.Blocks
