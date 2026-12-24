import HPTBW.PhysicalSpace.PhysicalSteady
import HPTBW.PhysicalSpace.PhysicalEigen

/-!
# Changing between periodic and Fourier coordinates

The two directions have different inputs. Use `to_fourier` for a periodic
family and `from_fourier` to reconstruct periodic waves from the coefficients.
-/
noncomputable section
namespace HPTBW.Physical
open Filter Topology

private theorem encode_small {f : ℝ → Fn} (he : ∀ᶠ e in 𝓝 (0:ℝ), RealEven (f e))
    (h : Tendsto (fun e => ∑' j, ‖cf (f e) j‖) (𝓝 0) (𝓝 0)) :
    Paper.small (coeff ∘ f) := by
  apply h.congr'
  filter_upwards [he] with e hn
  apply tsum_congr
  intro j
  rw [coeff_eq hn]
  simp only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs]

theorem to_fourier {α : ℝ} (ha : 0 < α) {S : Family} (h : Branch α S) :
    Paper.Branch α (encode S) := by
  obtain ⟨h0,hc,hη,hu,hs⟩ := h
  have ht : Tendsto S.c (𝓝 0) (𝓝 (Paper.c₀ α)) := by rw [← h0]; exact hc.tendsto
  have hh := small_cf ha S.η S.u S.c ht hη hu
  have hA : Tendsto (fun e => ∑' j, ‖cf (S.η e) j‖) (𝓝 0) (𝓝 0) ∧
      Tendsto (fun e => ∑' j, ‖cf (S.u e) j‖) (𝓝 0) (𝓝 0) := by
    apply hh
    filter_upwards [hs] with e he
    obtain ⟨h,_,k,_,_,h₁,h₂⟩ := he
    refine ⟨h,k,?_,?_⟩
    · intro x
      have hp := DFunLike.congr_fun h₁ x
      simp only [flux₁, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
        ContinuousMap.mul_apply, ContinuousMap.zero_apply] at hp
      rw [add_comm, ← sub_eq_iff_eq_add]
      exact sub_eq_zero.mp hp
    · intro j
      rw [← K_cf ha h, ← h₂]
      rfl
  refine ⟨h0,hc,encode_small (hs.mono fun _ v => v.2.1) hA.1,
    encode_small (hs.mono fun _ v => v.2.2.2.1) hA.2, ?_⟩
  exact hs.mono fun _ v => (steady_iff ha v.matches).mp v

private theorem decode_small {a : ℝ → Paper.Profile} (h : Paper.small a)
    (ha : ∀ᶠ e in 𝓝 (0:ℝ), Paper.SmoothEven (a e)) :
    Tendsto (series ∘ a) (𝓝 0) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun _ => norm_nonneg _
  filter_upwards [ha] with e he
  have hs : Summable (fun j => ‖(a e j : ℂ) • (fourier j : Fn)‖) := by
    simpa [norm_smul, fourier_norm] using he.2 0
  simpa only [Function.comp_apply, series, syn, norm_smul, fourier_norm, mul_one,
    Complex.norm_real, Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs

theorem from_fourier {α : ℝ} (ha : 0 < α) {A : Paper.Stokes} (h : Paper.Branch α A) :
    Branch α (decode A) := by
  obtain ⟨h0,hc,hη,hu,hs⟩ := h
  exact ⟨h0,hc,decode_small hη (hs.mono fun _ v => v.1),
    decode_small hu (hs.mono fun _ v => v.2.1),
    hs.mono fun _ v => (steady_iff ha (matches_decode v)).mpr v⟩

theorem roundtrip {α : ℝ} {S : Family} (h : Branch α S) :
    ∀ᶠ e in 𝓝 (0:ℝ), (decode (encode S)).η e = S.η e ∧
      (decode (encode S)).u e = S.u e ∧ (decode (encode S)).c e = S.c e := by
  have inv (f : Fn) (hs : Smooth f) (hr : RealEven f) : series (coeff f) = f := by
    have he := (smooth_match (coeff_eq hr)).mp ⟨hs,hr⟩
    exact cf_inj (funext fun j => (series_eq he j).trans (coeff_eq hr j).symm)
  filter_upwards [h.2.2.2.2] with e v
  exact ⟨inv _ v.1 v.2.1, inv _ v.2.2.1 v.2.2.2.1, rfl⟩

theorem roundtrip_coeff {α : ℝ} {A : Paper.Stokes} (h : Paper.Branch α A) :
    ∀ᶠ e in 𝓝 (0:ℝ), (encode (decode A)).η e = A.η e ∧
      (encode (decode A)).u e = A.u e ∧ (encode (decode A)).c e = A.c e := by
  have inv (a : Paper.Profile) (hs : Paper.SmoothEven a) : coeff (series a) = a := by
    funext j
    simp only [coeff, series_eq hs, Complex.ofReal_re]
  filter_upwards [h.2.2.2.2] with e v
  exact ⟨inv _ v.1,inv _ v.2.1,rfl⟩

end HPTBW.Physical
