import HPTBW.Fourier.Multipliers
import HPTBW.Stokes.Harmonic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Differentiability of the scaled spectral family

See `differentiable_scaledK` and `spectral_family`.
-/

noncomputable section
open Filter Topology
namespace HPTBW

/-- Restrict the analytic multiplier to the physical real detuning t.
R is 1/q and G is K(q), where q = x − j − νt. -/
private theorem real_families {x : ℝ} (hx : 0 < x) (hx' : x < 1/2) (α ν : ℝ) :
    ∃ R G : ℂ → WOp, AnalyticAt ℂ R 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ u : WSeq, ∀ j : ℤ,
        R t u j = ((x - j - ν*t : ℝ) : ℂ)⁻¹ * u j ∧
        G t u j = (scaledK α (x - j - ν*t) : ℂ) * u j := by
  obtain ⟨T, hT, ht⟩ := tanh_family α x
  obtain ⟨F, hF, hf⟩ := reciprocal_family hx hx'
  let μ (t : ℂ) := -(x : ℂ) + ν*t
  have hμ : AnalyticAt ℂ μ 0 :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have he : μ 0 = -(x : ℂ) := by simp [μ]
  rw [← he] at hT hF ht hf
  have hlim : Tendsto (fun t : ℝ => μ t) (𝓝 0) (𝓝 (μ 0)) :=
    hμ.continuousAt.tendsto.comp (by simpa using (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto)
  refine ⟨fun t => -F (μ t), fun t => (Real.tanh α : ℂ)⁻¹ • (T (μ t) * F (μ t)),
    (hF.comp hμ).neg, (analyticAt_const (v := (Real.tanh α : ℂ)⁻¹)).smul
      ((hT.comp hμ).mul (hF.comp hμ)), ?_⟩
  filter_upwards [hlim.eventually ht, hlim.eventually hf] with t ht' hf'
  intro u j
  have hq : (j : ℂ) + μ t = -((x - j - ν*t : ℝ) : ℂ) := by
    unfold μ
    push_cast
    ring
  constructor
  · change -(F (μ t) u j) = _
    rw [hf', hq, one_div, inv_neg, neg_mul, neg_neg]
  · change (Real.tanh α : ℂ)⁻¹ * (T (μ t) (F (μ t) u) j) = _
    rw [ht', hf', hq, mul_neg, Complex.tanh_neg, ← Complex.ofReal_mul,
      ← Complex.ofReal_tanh, scaledK, Complex.ofReal_div, Complex.ofReal_mul]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_neg]
    ring

/-- Coordinate evaluation commutes with differentiation of the operator. -/
private theorem entry_deriv {F : ℂ → WOp} (hF : AnalyticAt ℂ F 0)
    (u : WSeq) (j : ℤ) :
    HasDerivAt (fun t : ℝ => F t u j) (deriv F 0 u j) 0 := by
  let L : WOp →L[ℂ] ℂ := (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 1 j).comp
    (ContinuousLinearMap.apply ℂ WSeq u)
  have h : HasDerivAt (fun t : ℂ => F t u j) (deriv F 0 u j) 0 :=
    L.hasFDerivAt.comp_hasDerivAt _ hF.differentiableAt.hasDerivAt
  exact HasDerivAt.comp_ofReal (e := fun t : ℂ => F t u j) (by simpa using h)

theorem differentiable_scaledK {α q : ℝ} (ha : 0 < α) (hq : q ≠ 0) :
    DifferentiableAt ℝ (scaledK α) q := by
  have h1 := (hasDerivAt_tanh (α*q)).comp q ((hasDerivAt_id' q).const_mul α)
  have h2 := (hasDerivAt_id' q).const_mul (Real.tanh α)
  exact h1.differentiableAt.div h2.differentiableAt (mul_ne_zero (tanh_pos ha).ne' hq)

private theorem symbol_derivs {α x ν : ℝ} (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2)
    {R G : ℂ → WOp} (hR : AnalyticAt ℂ R 0) (hG : AnalyticAt ℂ G 0)
    (h : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ u : WSeq, ∀ j : ℤ,
        R t u j = ((x - j - ν*t : ℝ) : ℂ)⁻¹ * u j ∧
        G t u j = (scaledK α (x - j - ν*t) : ℂ) * u j)
    (u : WSeq) (j : ℤ) :
    deriv R 0 u j = ((ν/(x-j)^2 : ℝ) : ℂ) * u j ∧
    deriv G 0 u j = ((-ν * deriv (scaledK α) (x-j) : ℝ) : ℂ) * u j := by
  have hne : x - (j : ℝ) ≠ 0 := by
    intro hz
    have h0 := shift_bound hx hx' j
    rw [show (j : ℂ) - x = 0 by exact_mod_cast (show (j : ℝ) - x = 0 by linarith),
      norm_zero] at h0
    linarith
  have hd : HasDerivAt (fun t : ℝ => x - j - ν*t) (-ν) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul ν).const_sub (x - (j : ℝ))
  constructor
  · have h1 : HasDerivAt (fun t : ℝ => (x - j - ν*t)⁻¹) (ν/(x-j)^2) 0 := by
      simpa using hd.fun_inv (by simpa using hne)
    apply (entry_deriv hR u j).unique
    apply (h1.ofReal_comp.mul_const (u j)).congr_of_eventuallyEq
    filter_upwards [h] with t ht
    simpa only [Complex.ofReal_inv] using (ht u j).1
  · have h1 : HasDerivAt (fun t : ℝ => scaledK α (x - j - ν*t))
        (-ν * deriv (scaledK α) (x-j)) 0 := by
      have h2 : HasDerivAt (scaledK α) (deriv (scaledK α) (x-j)) (x-j-ν*0) := by
        simpa using (differentiable_scaledK ha hne).hasDerivAt
      simpa only [Function.comp_def, mul_comm] using h2.comp (0 : ℝ) hd
    apply (entry_deriv hG u j).unique
    apply (h1.ofReal_comp.mul_const (u j)).congr_of_eventuallyEq
    filter_upwards [h] with t ht
    exact (ht u j).2

private theorem refl_slope (F : ℂ → WOp) (t : ℂ) :
    F 0 + t • dslope F 0 t = F t := by
  have h := sub_smul_dslope F 0 t
  rw [sub_zero] at h
  rw [h, add_sub_cancel]

/-- Exact analytic expansion in e². The second variable is the complex
spectral displacement, and the physical real slice carries the symbols. -/
theorem spectral_family {α x : ℝ} (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2)
    (ν s : ℝ) :
    ∃ (D0 K0 : WOp) (D K : ℂ × ℂ → WOp),
      (∀ u : WSeq, ∀ j : ℤ, D0 u j = ((s/(x-j)-1 : ℝ):ℂ)*u j ∧
        K0 u j = (scaledK α (x-j):ℂ)*u j) ∧
      ∀ z : ℂ, AnalyticAt ℂ D (0,z) ∧ AnalyticAt ℂ K (0,z) ∧
        (∀ u : WSeq, ∀ j : ℤ,
          D (0,z) u j = (z/((x-j:ℝ):ℂ) + ((s*ν/(x-j)^2:ℝ):ℂ))*u j ∧
          K (0,z) u j = ((-ν * deriv (scaledK α) (x-j) : ℝ):ℂ)*u j) ∧
        ∀ᶠ p : ℝ × ℂ in 𝓝 ((0:ℝ),z), ∀ u : WSeq, ∀ j : ℤ,
          (D0+(p.1:ℂ)^2 • D (p.1,p.2)) u j =
            (((s:ℂ)+(p.1:ℂ)^2*p.2)/((x-j-ν*p.1^2:ℝ):ℂ)-1)*u j ∧
          (K0+(p.1:ℂ)^2 • K (p.1,p.2)) u j = (scaledK α (x-j-ν*p.1^2):ℂ)*u j := by
  obtain ⟨R, G, hR, hG, h⟩ := real_families hx hx' α ν
  have h0 (u : WSeq) (j : ℤ) : R 0 u j = ((x-j:ℝ):ℂ)⁻¹ * u j ∧
      G 0 u j = (scaledK α (x-j):ℂ)*u j := by
    simpa using h.self_of_nhds u j
  let D (p : ℂ × ℂ) := (s:ℂ) • dslope R 0 (p.1^2) + p.2 • R (p.1^2)
  let K (p : ℂ × ℂ) := dslope G 0 (p.1^2)
  refine ⟨(s:ℂ) • R 0 - 1, G 0, D, K, ?_, ?_⟩
  · intro u j
    refine ⟨?_, (h0 u j).2⟩
    change (s:ℂ) * (R 0 u j) - u j = _
    rw [(h0 u j).1]
    push_cast
    simp only [div_eq_mul_inv]
    ring
  intro z
  let E : ℂ × ℂ → ℂ := fun p => p.1^2
  have hE : AnalyticAt ℂ E (0,z) := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).fun_pow 2
  have hZ : AnalyticAt ℂ (fun p : ℂ × ℂ => p.2) (0,z) :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _
  have hE0 : E (0,z) = 0 := by simp [E]
  have hRA : AnalyticAt ℂ R (E (0,z)) := hE0.symm ▸ hR
  have hRD : AnalyticAt ℂ (dslope R 0) (E (0,z)) := hRA.dslope _
  have hGD : AnalyticAt ℂ (dslope G 0) (E (0,z)) := by rw [hE0]; exact hG.dslope _
  refine ⟨((analyticAt_const (v := (s:ℂ))).smul (hRD.comp hE)).add (hZ.smul (hRA.comp hE)),
    hGD.comp hE, ?_, ?_⟩
  · intro u j
    obtain ⟨hr, hg⟩ := symbol_derivs ha hx hx' hR hG h u j
    unfold D K
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), dslope_same]
    refine ⟨?_, hg⟩
    change (s : ℂ) * deriv R 0 u j + z * R 0 u j = _
    rw [hr, (h0 u j).1]
    push_cast
    simp only [div_eq_mul_inv]
    ring
  have ht : Tendsto (fun p : ℝ × ℂ => p.1^2) (𝓝 ((0:ℝ),z)) (𝓝 0) := by
    simpa using! (continuous_fst.pow 2).continuousAt (x := ((0:ℝ),z)) |>.tendsto
  filter_upwards [ht.eventually h] with p hp
  intro u j
  obtain ⟨hr, hg⟩ := hp u j
  rw [Complex.ofReal_pow] at hr hg
  constructor
  · have hid : (s:ℂ) • R 0 - 1 + (p.1:ℂ)^2 • D (p.1,p.2) =
        ((s:ℂ) + (p.1:ℂ)^2*p.2) • R ((p.1:ℂ)^2) - 1 := by
      have he := congrArg (fun T : WOp => (s:ℂ) • T) (refl_slope R ((p.1:ℂ)^2))
      simp only [smul_add, smul_smul] at he
      simp only [D, smul_add, smul_smul]
      have had : ((s:ℂ) + (p.1:ℂ)^2*p.2) • R ((p.1:ℂ)^2) =
          (s:ℂ) • R ((p.1:ℂ)^2) + ((p.1:ℂ)^2*p.2) • R ((p.1:ℂ)^2) := by
        apply ContinuousLinearMap.ext
        intro v
        apply lp.ext
        funext i
        exact add_mul _ _ _
      rw [had, mul_comm ((p.1:ℂ)^2) (s:ℂ), ← he]
      abel
    rw [hid]
    change ((s:ℂ)+(p.1:ℂ)^2*p.2) * R ((p.1:ℂ)^2) u j - u j = _
    rw [hr]
    simp only [div_eq_mul_inv]
    ring
  · unfold K
    rw [refl_slope]
    exact hg

#check spectral_family
#print axioms spectral_family
end HPTBW
