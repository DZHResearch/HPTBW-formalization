import HPTBW.Instability.Quintic.FiveBase
/-! Analyticity and exact traveling-wave equations in the divided normalization. -/
noncomputable section
open Filter Topology
namespace HPTBW.Five
open Paper

variable {a : ℝ} {Y : YType}

private theorem anaY (hY : Germ a Y) (z : ℂ) :
    AnalyticAt ℂ (fun p : Two => p.1) (0,z) ∧ AnalyticAt ℂ (fun p : Two => Y p.1) (0,z) := by
  have hp : AnalyticAt ℂ (fun p : Two => p.1) (0,z) :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
  have h : AnalyticAt ℂ Y ((0,z) : Two).1 := hY.1
  exact ⟨hp,h.comp hp⟩

theorem eta_an (hY : Germ a Y) (z : ℂ) : AnalyticAt ℂ (eta Y) (0,z) := by
  obtain ⟨hp,hy⟩ := anaY hY z
  exact hp.smul (analyticAt_const.add (((ContinuousLinearMap.fst ℂ W W).comp (ContinuousLinearMap.snd ℂ ℂ (W × W))).analyticAt _ |>.comp hy))

theorem vel_an (hY : Germ a Y) (z : ℂ) : AnalyticAt ℂ (velN Y) (0,z) := by
  obtain ⟨hp,hy⟩ := anaY hY z
  have hc : AnalyticAt ℂ (fun p : Two => C Y p.1) (0,z) :=
    analyticAt_const.add (hp.mul (((ContinuousLinearMap.fst ℂ ℂ (W × W)).analyticAt _).comp hy))
  exact (hc.inv (by simp [C])).smul (hp.smul (analyticAt_const.add (((ContinuousLinearMap.snd ℂ W W).comp (ContinuousLinearMap.snd ℂ ℂ (W × W))).analyticAt _ |>.comp hy)))

theorem tau_an (hY : Germ a Y) (z : ℂ) : AnalyticAt ℂ (tau Y) (0,z) := by
  obtain ⟨hp,hy⟩ := anaY hY z
  have hc : AnalyticAt ℂ (fun p : Two => C Y p.1) (0,z) :=
    analyticAt_const.add (hp.mul (((ContinuousLinearMap.fst ℂ ℂ (W × W)).analyticAt _).comp hy))
  exact (hc.pow 2).inv (by simp [C])

@[simp] theorem eta_base (Y : YType) (z : ℂ) : eta Y (0,z) = 0 := by simp [eta]
@[simp] theorem vel_base (Y : YType) (z : ℂ) : velN Y (0,z) = 0 := by simp [velN]
@[simp] theorem tau_base (Y : YType) (z : ℂ) : tau Y (0,z) = 1 := by simp [tau,C]

private theorem wave_near (hY : Germ a Y) :
    ∀ᶠ e : ℝ in 𝓝 0, SymJet (Y e) ∧ Y e = (e:ℂ) • (profileData a).G (Y e) ∧ C Y e ≠ 0 := by
  have he : Tendsto (fun e : ℝ => (e:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto (0:ℝ)
  have h : ContinuousAt (C Y) 0 :=
    continuousAt_const.add (continuousAt_id.mul hY.1.continuousAt.fst)
  exact hY.2.2.2.and (he.eventually (hY.2.2.1.and (h.eventually_ne (by simp [C]))))

theorem wave_carrier (ha : 0 < a) (hY : Germ a Y) (z : ℂ) {j : ℤ} (hj : j=1 ∨ j= -1) :
    ∀ᶠ e : ℝ in 𝓝 0, unpack (eta Y (e,z)) j = (e:ℂ) * (1/2) := by
  filter_upwards [wave_near hY] with e h
  change unpack (pr a e (Y e)) j = _
  rcases hj with rfl|rfl
  · rw [carrier_exact ha h.2.1]; ring
  · rw [← unpack_reflectW,(fixed_profiles a e h.1).1,carrier_exact ha h.2.1]; ring

private theorem normalize {c d A B k U V : ℂ} (hc : c ≠ 0) (hd : d ≠ 0)
    (hf : c*d*A = B + U) (hg : c*d*B = k*A + V/2) :
    A = (c*d)⁻¹*B + (c*d)⁻¹*U ∧
    (c*d)⁻¹*B = (d^2)⁻¹ * (k/c^2*A) + ((c*d)⁻¹*((c*d)⁻¹*V)) * (1/2) := by
  constructor
  · rw [← mul_add,← hf,inv_mul_cancel_left₀ (mul_ne_zero hc hd)]
  · have eq : V = 2*(c*d*B-k*A) := by linear_combination -2*hg
    rw [eq]
    field_simp
    ring

theorem wave_system (ha : 0 < a) (hY : Germ a Y) (z : ℂ) (j : ℤ) :
    ∀ᶠ e : ℝ in 𝓝 0,
      let p : Two := (e,z)
      unpack (eta Y p) j = unpack (velN Y p) j + unpack (wc (eta Y p) (velN Y p)) j ∧
      unpack (velN Y p) j = tau Y p * ((stat a j:ℂ)*unpack (eta Y p) j) +
        unpack (wc (velN Y p) (velN Y p)) j * (1/2) := by
  filter_upwards [wave_near hY] with e h
  have hc := Complex.ofReal_ne_zero.mpr (carrier_c₀_pos ha).ne'
  have he : velN Y (e,z) = ((c₀ a:ℂ)*C Y e)⁻¹ • vel a e (Y e) := by
    unfold velN vel
    rw [smul_smul ((_ * C Y e)⁻¹),mul_inv_rev,mul_assoc,inv_mul_cancel₀ hc,mul_one]
    rfl
  obtain ⟨h1,h2⟩ := profile_equations ha h.1 h.2.1 j
  rw [speed_eq a e h.1] at h1 h2
  dsimp only
  simp only [he,map_smul,smul_apply,un_sm]
  simp only [stat, Complex.ofReal_div,Complex.ofReal_pow]
  exact normalize hc h.2.2 h1 h2

end HPTBW.Five
