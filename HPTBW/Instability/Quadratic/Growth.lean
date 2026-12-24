import HPTBW.Instability.Quadratic.Main

/-! The coefficient of the growing eigenvalue, in the original time units. -/
noncomputable section
open Filter Topology
namespace HPTBW.Paper

def growth (α x : ℝ) : ℝ :=
  let u := wave α x
  scale α * x * (x+2) * F x u / (2 * Real.sqrt (u*(2-u)))

theorem growth_eq {α x : ℝ} (ha : 0 < α) (hx : 0 < x)
    (he : wave α x + wave α (x+2) = 2)
    (hu : 0 < wave α x) (hl : (wave α x)^2 < x) (hr : x < bound (wave α x)) :
    0 < growth α x ∧
    growth α x = scale α * Real.sqrt (-(physicalN α x * physicalM α x)) := by
  let u := wave α x
  have hg := scale_pos ha
  have h₁ : 0 < 1-u := by change x < 2-4*u+u^2 at hr; change u^2 < x at hl; linarith only [hr,hl]
  have h₂ : 0 < 2-u := by linarith
  have h₃ : 0 < u := hu
  have hn : 0 < N x u := numerator_pos hx hu hl hr
  have hf : 0 < F x u := by unfold F; positivity
  have ht : 0 < u*(2-u) := mul_pos h₃ h₂
  have hc : 0 < growth α x := by
    change 0 < scale α * x * (x+2) * F x u / (2 * Real.sqrt (u*(2-u)))
    positivity
  obtain ⟨en,em⟩ := physical_projections ha hx he hl hr
  rw [en,em]
  have hs := projection_product hx hu hl hr
  have hp := scaled_projection_product (g := scale α) hx hu hl hr
  refine ⟨hc, ?_⟩
  apply (sq_eq_sq₀ hc.le (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (neg_pos.mpr hs).le]
  unfold growth
  rw [div_pow, mul_pow 2, Real.sq_sqrt ht.le]
  rw [show wave α x = u from rfl] at hp ⊢
  field_simp at hp ⊢
  linarith only [hp]

/-- A single growing spectral curve for each depth. Only the eventual
neighbourhood may depend on the chosen small branch. -/
theorem explicit_growth {α : ℝ} (ha : 0 < α) :
    ∃ (x ν : ℝ) (lam₂ : ℂ) (Λ : ℝ → ℂ),
      0 < x ∧ x < 1/2 ∧ wave α x + wave α (x+2) = 2 ∧
      Collision α (-x) (freq α x) ∧ 0 < growth α x ∧ lam₂.re = growth α x ∧
      Tendsto (fun e => (Λ e - freq α x)/(e:ℂ)^2) (𝓝[≠] 0) (𝓝 lam₂) ∧
      Tendsto (fun e => (Λ e).re/e^2) (𝓝[≠] 0) (𝓝 (growth α x)) ∧
      ∀ S, Branch α S → ∀ᶠ e in 𝓝[≠] (0:ℝ),
        Zone (-x+ν*e^2) ∧ growth α x / 2 * e^2 ≤ (Λ e).re ∧
        Eigen α S e (-x+ν*e^2) (Λ e) := by
  obtain ⟨x,hx,hx',he,hu,hl,hr⟩ := resonance ha
  obtain ⟨hc,hc'⟩ := growth_eq ha hx he hu hl hr
  obtain ⟨y,hy,_,hey,_,_,_,_,hs⟩ := physical_signs ha
  have eq := resonance_unique ha hx hy he hey
  subst y
  obtain ⟨Y,hY⟩ := symmetric_germ ha
  obtain ⟨X,i,j,k,L,a,d,⟨C⟩,hreg,hn,hm⟩ := germ_blocks α x Y ha hY hx hx' he
  let ν := drift α x a d
  let δ := a + ν * (-1 + deriv (wave α) (x+2))
  have hm' : ∀ z : ℂ, L.reduced (0,z) Blocks.e₂ = ((physicalN α x:ℂ),δ-z) := by
    intro z
    rw [hm, ← drift_eq ha hx]
  obtain ⟨r,hcont,h0,hrow⟩ := L.complex_split δ _ _ hs (hreg _) hn hm'
  have ht : Tendsto (fun e : ℝ => (e:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto (0:ℝ)
  have htr : Tendsto (fun e : ℝ => r (e:ℂ)) (𝓝 0) (𝓝 (r 0)) := hcont.tendsto.comp ht
  let f := fun e : ℝ => shift α (r (e:ℂ))
  let Λ := fun e : ℝ => freq α x + (e:ℂ)^2 * f e
  have hf : ContinuousAt f 0 := by
    unfold f shift
    apply ContinuousAt.const_mul
    simpa [ContinuousAt] using htr
  have hval : (f 0).re = growth α x := by simp [f, shift, h0, Blocks.root, hc']
  have ht' : Tendsto (fun e => (f e).re) (𝓝 0) (𝓝 (growth α x)) := by
    rw [← hval]
    exact Complex.continuous_re.continuousAt.tendsto.comp hf.tendsto
  have hre (e : ℝ) : (Λ e).re = e^2 * (f e).re := by
    unfold Λ
    rw [← Complex.ofReal_pow]
    have hbase : (freq α x).re = 0 := by simp [freq]
    simp only [Complex.add_re, hbase, zero_add, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hne : ∀ᶠ e in 𝓝[≠] (0:ℝ), e ≠ 0 := eventually_mem_nhdsWithin
  refine ⟨x,ν,f 0,Λ,hx,hx',he,collision ha hx hx' he,hc,hval,?_,?_,?_⟩
  · refine (hf.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hne] with e h
    unfold Λ
    rw [add_sub_cancel_left, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero 2 (by simpa using h : (e:ℂ) ≠ 0))]
  · refine (ht'.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hne] with e h
    rw [hre, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero 2 h)]
  intro S hS
  have hμ : Tendsto (fun e : ℝ => -x+ν*e^2) (𝓝 0) (𝓝 (-x)) := by
    have h : Continuous (fun e : ℝ => -x+ν*e^2) := by fun_prop
    simpa using h.tendsto 0
  have hz := hμ.eventually (Ioo_mem_nhds (show -(1/2) < -x by linarith)
    (show -x < 1/2 by linarith))
  have hlow := ht'.eventually (lt_mem_nhds (half_lt_self hc))
  have hpair : Tendsto (fun e : ℝ => (e,r (e:ℂ))) (𝓝 0) (𝓝 ((0:ℝ),r 0)) :=
    tendsto_id.prodMk_nhds htr
  have hspec : ∀ᶠ e in 𝓝 (0:ℝ), Eigen α (stokes α Y) e (-x+ν*e^2) (Λ e) := by
    filter_upwards [ht.eventually hrow, hpair.eventually (C.factor (r 0))] with e hk h
    obtain ⟨v,w,hv,hw⟩ := hk
    refine ⟨C.synth v w,C.domain v w,fun h => hv (C.recover v w h),?_⟩
    have hres := h v w
    rw [hw, C.out_zero] at hres
    exact sub_eq_zero.mp hres
  filter_upwards [local_unique ha hS (Germ.branch hY ha),
    ((hz.and hlow).and hspec).filter_mono nhdsWithin_le_nhds] with e heq h
  obtain ⟨hη,hu',hspeed⟩ := heq
  obtain ⟨⟨hz',hlo⟩,v,hv,hnv,hw⟩ := h
  refine ⟨⟨hz'.1.le,hz'.2⟩,?_,v,hv,hnv,?_⟩
  · rw [hre, mul_comm (e^2)]
    exact mul_le_mul_of_nonneg_right hlo.le (sq_nonneg _)
  · rw [← hw]
    funext j
    simp only [linearized,hη,hu',hspeed]

end HPTBW.Paper
