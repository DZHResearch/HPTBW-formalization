import HPTBW.PhysicalSpace.EquationEight
import HPTBW.PhysicalSpace.Evolution

/-!
# Physical mode numbers and the flat state

See `collision_modes` and `flat`.
-/
noncomputable section
namespace HPTBW.Physical
open Filter Topology

def Mode (α μ : ℝ) (z : ℂ) (n : ℤ) : Prop :=
  ∃ a b : ℂ, a ≠ 0 ∧
    let h : Fn := a • fourier n
    let r : Fn := b • fourier n
    Domain h ∧ Domain r ∧ ∃ P Q : Fn,
      Tangent α (Paper.c₀ α) 0 0 μ h r P Q ∧
      Bloch α μ P (z • emb h) ∧ Bloch α μ Q (z • emb r)

private theorem sq_omega (α q : ℝ) : (Paper.ω α q)^2 = α*q*Real.tanh (α*q) := by
  have hn : 0 ≤ α*q*Real.tanh (α*q) := by
    rcases lt_trichotomy (α*q) 0 with h|h|h
    · have ht : Real.tanh (α*q) < 0 := by simpa using tanh_strictMono h
      exact mul_nonneg_of_nonpos_of_nonpos h.le ht.le
    · simp [h]
    exact mul_nonneg h.le (tanh_pos h).le
  unfold Paper.ω
  rw [mul_pow, Real.sq_sqrt hn]
  split <;> ring

theorem mode_exists {α μ σ : ℝ} (ha : 0 < α) (hs : σ^2 = 1) (n : ℤ)
    {z : ℂ} (hz : z ≠ 0) (he : z = -Complex.I * Paper.Ω α σ (n + μ)) :
    Mode α μ z n := by
  let q : ℝ := n + μ
  have hn : q ≠ 0 := by
    intro h
    apply hz
    rw [he]
    change -Complex.I * (Paper.Ω α σ q : ℂ) = 0
    simp [h,Paper.Ω,Paper.ω]
  let a : ℂ := ↑(α*q)
  let b : ℂ := ↑(σ*Paper.ω α q)
  let h : Fn := a • fourier n
  let r : Fn := b • fourier n
  have hd : Domain (fourier n) := ⟨_, (D_mode n).toWeak⟩
  have hh := hd.scale a
  have hr := hd.scale b
  have hb : b^2 = a * (Real.tanh (α*q):ℂ) := by
    unfold a b
    rw [← Complex.ofReal_pow, mul_pow, hs, one_mul, sq_omega, Complex.ofReal_mul]
  have hz' : z = -Complex.I * (-(Paper.c₀ α:ℂ)*a + b) := by
    rw [he]
    unfold a b q Paper.Ω
    push_cast
    ring
  refine ⟨a,b,Complex.ofReal_ne_zero.mpr (mul_ne_zero ha.ne' hn),hh,hr,_,_,
    tangent_flux α (Paper.c₀ α) 0 0 μ h r,?_,?_⟩
  · rw [bloch_iff ha]
    intro j
    simp only [var₁, zero_mul, sub_zero, cf_sub, cf_smul, map_smul, smul_eq_mul,
      coeffL_eq, cf_emb, h, r]
    simp only [cf, fourierCoeff_fourier, Pi.single_apply]
    split
    next hje =>
      subst j
      rw [hz']
      change Complex.I * (α : ℂ) * (q:ℂ) * _ = _
      unfold a
      push_cast
      ring
    simp
  · apply (bloch_sub_iff ha _ _ _ _ (shifted_deriv ha μ hh)).mpr
    rw [bloch_iff ha]
    intro j
    have hcoef : fourierCoeff (a • emb (fourier n)) j = a * cf (fourier n) j := by
      rw [← coeffL_eq, map_smul, smul_eq_mul, coeffL_eq, cf_emb]
    simp only [var₂, zero_mul, sub_zero, cf_smul, map_add, map_smul, smul_eq_mul,
      coeffL_eq, disp_cf, cf_emb, hcoef, r]
    simp only [cf, fourierCoeff_fourier, Pi.single_apply]
    split
    next hje =>
      subst j
      rw [hz']
      unfold a q at hb ⊢
      simp only [Complex.ofReal_mul, mul_one] at hb ⊢
      linear_combination Complex.I * hb
    simp

theorem collision_modes {α μ : ℝ} {z : ℂ} (ha : 0 < α) (hc : Paper.Collision α μ z) :
    ∃ n m : ℤ, m-n = 2 ∧ Mode α μ z n ∧ Mode α μ z m := by
  obtain ⟨_,hz,n,m,h,hn,hm⟩ := hc
  exact ⟨n,m,h,mode_exists ha (by norm_num : (1:ℝ)^2 = 1) n hz hn,
    mode_exists ha (by norm_num : (-1:ℝ)^2 = 1) m hz hm⟩

theorem flat {α : ℝ} {S : Family} (h : Stokes α S) :
    S.c 0 = Paper.c₀ α ∧ S.η 0 = 0 ∧ S.u 0 = 0 := by
  have aux (f : ℝ → Fn) (ht : Tendsto f (𝓝 0) (𝓝 0)) : f 0 = 0 := by
    exact tendsto_nhds_unique (show Tendsto f (pure 0) (𝓝 (f 0)) from
      tendsto_pure_nhds f 0) (ht.mono_left (pure_le_nhds _))
  exact ⟨h.1,aux _ h.2.2.1,aux _ h.2.2.2.1⟩

end HPTBW.Physical
