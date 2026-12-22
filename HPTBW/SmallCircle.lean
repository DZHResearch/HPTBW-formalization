import HPTBW.SmoothCircle
import HPTBW.Collision
noncomputable section
open Filter Topology MeasureTheory
namespace HPTBW.Physical

private def mass (f : Fn) : ℝ := ∫ x, ‖f x‖ ^ 2 ∂AddCircle.haarAddCircle

private theorem mass_int (f : Fn) :
    Integrable (fun x => ‖f x‖ ^ 2) AddCircle.haarAddCircle :=
  (f.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem mass_sum (f : Fn) : HasSum (fun j => ‖cf f j‖ ^ 2) (mass f) := by
  have h := hasSum_sq_fourierCoeff (emb f)
  simp_rw [cf_emb] at h
  convert h using 1
  unfold mass
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toAEEqFun AddCircle.haarAddCircle f] with x hx
  exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hx.symm

private theorem mass_mono {f g : Fn} {M : ℝ}
    (h : ∀ x, ‖f x‖ ≤ M * ‖g x‖) : mass f ≤ M ^ 2 * mass g := by
  unfold mass
  rw [← integral_const_mul]
  apply integral_mono (mass_int f) ((mass_int g).const_mul _)
  intro x
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (h x) 2

private theorem mass_le (f : Fn) : mass f ≤ ‖f‖^2 := by
  calc
    mass f ≤ ∫ _ : Circle, ‖f‖^2 ∂AddCircle.haarAddCircle := by
      apply integral_mono (mass_int f) (integrable_const _)
      intro x
      exact pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm x) 2
    _ = ‖f‖^2 := by simp

private theorem symbol_bound {α : ℝ} (ha : 0 < α) (j : ℤ) :
    |(j:ℝ)| * |Paper.symbol α j| ≤ α⁻¹ := by
  by_cases hj : j = 0
  · simp [hj,ha.le]
  have hn : 0 < |(j:ℝ)| := abs_pos.mpr (by exact_mod_cast hj)
  simp only [Paper.symbol, ite_eq_right hj, abs_div, abs_mul, abs_of_pos ha]
  calc
    _ = |Real.tanh (α*j)| / α := by field_simp
    _ ≤ 1 / α := div_le_div_of_nonneg_right (Real.abs_tanh_lt_one _).le ha.le
    _ = α⁻¹ := one_div _

private theorem Dmass {f g : Fn} (h : D f g) :
    HasSum (fun j : ℤ => (1+(j:ℝ)^2) * ‖cf f j‖^2) (mass f + mass g) := by
  convert (mass_sum f).add (mass_sum g) using 1
  funext j
  simp only [h.cf_eq, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow,
    sq_abs, add_mul]

private theorem filtered_mass {α : ℝ} (ha : 0 < α) {η F dF : Fn}
    (h : D F dF) (hs : ∀ j, cf F j = (Paper.symbol α j : ℂ) * cf η j) :
    mass dF ≤ α⁻¹ ^ 2 * mass η := by
  apply hasSum_le ?_ (mass_sum dF) ((mass_sum η).mul_left (α⁻¹ ^ 2))
  intro j
  simp only [h.cf_eq, hs, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
    Complex.norm_real, Real.norm_eq_abs]
  rw [← mul_pow, ← mul_assoc]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (symbol_bound ha j) (norm_nonneg _)) 2
private theorem deriv_exists {f : Fn} (h : Smooth f) : ∃ g : Fn, D f g := by
  obtain ⟨u, hu, hD⟩ := h
  rw [← hu]
  exact ⟨u 1,hD 0⟩

private theorem flux_deriv {u du : Fn} (h : D u du) (c : ℝ) :
    D ((c:ℂ) • u - (2:ℂ)⁻¹ • (u * u)) ((c:ℂ) • du - u * du) := by
  intro x
  have he := ((h x).const_mul (c:ℂ)).fun_sub (((h x).fun_mul (h x)).const_mul (2:ℂ)⁻¹)
  convert he using 1
  simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.mul_apply]
  ring

private theorem deriv_relation {η u dη du : Fn} {c : ℝ}
    (hη : D η dη) (hu : D u du)
    (hr : ∀ x, (c:ℂ)*η x = u x + η x*u x) (x : Circle) :
    ((c:ℂ) - u x) * dη x = (1 + η x) * du x := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hd := (hη t).const_mul (c:ℂ)
  simp_rw [hr] at hd
  have he := hd.unique ((hu t).fun_add ((hη t).fun_mul (hu t)))
  change ((c:ℂ) - u (t:Circle)) * dη (t:Circle) = (1 + η (t:Circle)) * du (t:Circle)
  rw [sub_mul, he]
  ring

private theorem slope_estimates {α b c : ℝ} (ha : 0 < α) (hb : 0 < b)
    {η u dη du : Fn} (hη : D η dη) (hu : D u du)
    (hl : b ≤ c - ‖u‖) (hm : ‖η‖ ≤ 1)
    (hr : ∀ x, (c:ℂ)*η x = u x + η x*u x)
    (hs : ∀ j, cf ((c:ℂ) • u - (2:ℂ)⁻¹ • (u * u)) j = (Paper.symbol α j : ℂ)*cf η j) :
    mass du ≤ b⁻¹ ^ 2 * (α⁻¹ ^ 2 * ‖η‖ ^ 2) ∧ mass dη ≤ (b⁻¹ * 2)^2 * mass du := by
  have hgap (x : Circle) : b ≤ ‖(c:ℂ) - u x‖ := by
    apply le_trans _ (norm_sub_norm_le _ _)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hl.trans (sub_le_sub (le_abs_self _) (u.norm_coe_le_norm x))
  constructor
  · have hdf := filtered_mass ha (flux_deriv hu c) hs
    apply le_trans _ (mul_le_mul_of_nonneg_left
        (hdf.trans (mul_le_mul_of_nonneg_left (mass_le η) (sq_nonneg _))) (sq_nonneg _))
    apply mass_mono
    intro x
    rw [le_inv_mul_iff₀ hb]
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.mul_apply]
    rw [← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hgap x) (norm_nonneg _)
  · apply mass_mono
    intro x
    rw [mul_assoc, le_inv_mul_iff₀ hb]
    apply le_trans (mul_le_mul_of_nonneg_right (hgap x) (norm_nonneg _))
    rw [← norm_mul, deriv_relation hη hu hr, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have h := norm_add_le (1 : ℂ) (η x)
    rw [norm_one] at h
    linarith [η.norm_coe_le_norm x]

private theorem sum_limit (f : ℝ → Fn) (U : ℝ → ℝ) (hf : Tendsto f (𝓝 0) (𝓝 0))
    (hU : Tendsto U (𝓝 0) (𝓝 0))
    (hd : ∀ᶠ e in 𝓝 (0:ℝ), ∃ g, D (f e) g ∧ mass g ≤ U e) :
    Tendsto (fun e => ∑' j, ‖cf (f e) j‖) (𝓝 0) (𝓝 0) := by
  obtain ⟨K,hK,h⟩ := sob_bound
  have ht : Tendsto (fun e => Real.sqrt (K*(‖f e‖^2 + U e))) (𝓝 0) (𝓝 0) := by
    simpa using (((hf.norm.pow 2).add hU).const_mul K).sqrt
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ => tsum_nonneg fun _ => norm_nonneg _
  filter_upwards [hd] with e he
  obtain ⟨g,hg,hle⟩ := he
  apply Real.le_sqrt_of_sq_le
  have hb := h _ hg.sob
  rw [(Dmass hg).tsum_eq] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (add_le_add (mass_le _) hle) hK.le)

theorem small_cf {α : ℝ} (ha : 0 < α) (η u : ℝ → Fn) (c : ℝ → ℝ)
    (hc : Tendsto c (𝓝 0) (𝓝 (Paper.c₀ α))) (hη : Tendsto η (𝓝 0) (𝓝 0))
    (hu : Tendsto u (𝓝 0) (𝓝 0))
    (hs : ∀ᶠ e in 𝓝 (0:ℝ), Smooth (η e) ∧ Smooth (u e) ∧
      (∀ x, (c e : ℂ)*η e x = u e x + η e x*u e x) ∧
      ∀ j, cf ((c e : ℂ) • u e - (2:ℂ)⁻¹ • (u e * u e)) j =
        (Paper.symbol α j : ℂ)*cf (η e) j) :
    Tendsto (fun e => ∑' j, ‖cf (η e) j‖) (𝓝 0) (𝓝 0) ∧
    Tendsto (fun e => ∑' j, ‖cf (u e) j‖) (𝓝 0) (𝓝 0) := by
  let b := Paper.c₀ α / 2
  have hp : 0 < Paper.c₀ α := Real.sqrt_pos.mpr (div_pos (tanh_pos ha) ha)
  have hgap : Tendsto (fun e => c e - ‖u e‖) (𝓝 0) (𝓝 (Paper.c₀ α)) := by
    simpa using hc.sub hu.norm
  let U := fun e => b⁻¹ ^ 2 * (α⁻¹ ^ 2 * ‖η e‖ ^ 2)
  have hU : Tendsto U (𝓝 0) (𝓝 0) := by
    simpa only [U, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] using (((hη.norm.pow 2).const_mul (α⁻¹ ^ 2)).const_mul (b⁻¹ ^ 2))
  have hb : ∀ᶠ e in 𝓝 (0:ℝ), (∃ g, D (η e) g ∧ mass g ≤ (b⁻¹ * 2)^2 * U e) ∧
      ∃ g, D (u e) g ∧ mass g ≤ U e := by
    filter_upwards [hs, hgap.eventually (le_mem_nhds (half_lt_self hp)),
      hη.norm.eventually (ge_mem_nhds (show ‖(0:Fn)‖ < 1 by simp))] with e h hl hm
    obtain ⟨p,hp'⟩ := deriv_exists h.1
    obtain ⟨q,hq⟩ := deriv_exists h.2.1
    obtain ⟨hu',hη'⟩ := slope_estimates ha (half_pos hp) hp' hq hl hm h.2.2.1 h.2.2.2
    exact ⟨⟨_,hp',hη'.trans (mul_le_mul_of_nonneg_left hu' (sq_nonneg _))⟩,_,hq,hu'⟩
  exact ⟨sum_limit η _ hη (by simpa using hU.const_mul ((b⁻¹ * 2)^2)) (hb.mono fun _ h => h.1),
    sum_limit u U hu hU (hb.mono fun _ h => h.2)⟩

end HPTBW.Physical
