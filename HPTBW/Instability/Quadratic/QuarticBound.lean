import HPTBW.Reduction.SpectralFamily
import HPTBW.Instability.Quadratic.Transfer
import Mathlib.Tactic.LinearCombination

/-!
# Fourth-order remainder for an even expansion

See `even_quadratic` and `fourth_bound`.
-/

noncomputable section
open Filter Topology
namespace HPTBW.Paper

private theorem slope_expand (f : ℂ → ℂ) (e : ℂ) :
    f e = f 0 + e * dslope f 0 e := by
  have h := sub_smul_dslope f 0 e
  rw [sub_zero, smul_eq_mul] at h
  rw [h,add_sub_cancel]

/-- Averaging two exact divided-difference expansions cancels the
linear term, without differentiating the physical eigenvectors. -/
theorem even_quadratic {r : ℂ → ℂ} (ha : AnalyticAt ℂ r 0)
    (he : ∀ᶠ (e : ℝ) in 𝓝[≠] (0:ℝ), r (e:ℂ) = r (-(e:ℂ))) :
    ∃ R : ℝ → ℂ, ContinuousAt R 0 ∧
      ∀ᶠ (e : ℝ) in 𝓝 (0:ℝ), r e = r 0 + (e:ℂ)^2 * R e := by
  let d := dslope r 0
  let g := dslope d 0
  have hg : AnalyticAt ℂ g 0 := (ha.dslope 0).dslope 0
  have ht : Tendsto (fun e : ℝ => (e:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto (0:ℝ)
  let R := fun e : ℝ => (g e + g (-(e:ℂ)))/2
  have ht' : Tendsto (fun e : ℝ => -(e:ℂ)) (𝓝 0) (𝓝 0) := by simpa using ht.neg
  have hg₁ := hg.continuousAt.tendsto.comp ht
  have hg₂ := hg.continuousAt.tendsto.comp ht'
  refine ⟨R,?_,?_⟩
  · simpa [ContinuousAt, R, Function.comp_def] using (hg₁.add hg₂).div_const (2:ℂ)
  have h (t : ℂ) : r t = r 0 + t * (d 0 + t * g t) := by
    calc
      r t = r 0 + t * d t := slope_expand r t
      _ = _ := by rw [slope_expand d t]
  filter_upwards [eventually_nhdsWithin_iff.mp he] with e heq
  by_cases h₀ : e = 0
  · simp [h₀]
  unfold R
  linear_combination (h (e:ℂ) + h (-(e:ℂ)) + heq h₀) / 2

theorem fourth_bound (α : ℝ) {r : ℂ → ℂ} (ha : AnalyticAt ℂ r 0)
    (he : ∀ᶠ (e : ℝ) in 𝓝[≠] (0:ℝ), r (e:ℂ) = r (-(e:ℂ))) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ (e : ℝ) in 𝓝 (0:ℝ),
      ‖(e:ℂ)^2 * shift α (r e) - (e:ℂ)^2 * shift α (r 0)‖ ≤ K * |e|^4 := by
  obtain ⟨R,hR,hr⟩ := even_quadratic ha he
  have hc : ContinuousAt (fun e => shift α (R e)) 0 := hR.const_mul _
  let K := ‖shift α (R 0)‖ + 1
  have hl : ‖shift α (R 0)‖ < K := lt_add_one _
  refine ⟨K, (norm_nonneg _).trans_lt hl, ?_⟩
  filter_upwards [hr, hc.norm.eventually (gt_mem_nhds hl)] with e h hK
  rw [h, show (e:ℂ)^2 * shift α (r 0 + (e:ℂ)^2 * R e) - (e:ℂ)^2 * shift α (r 0) =
    shift α (R e) * (e:ℂ)^4 by unfold shift; ring, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (le_of_lt hK) (by positivity)

end HPTBW.Paper
