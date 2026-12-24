import HPTBW.PhysicalSpace.Multiplier
import HPTBW.PhysicalSpace.Variation
import HPTBW.Fourier.SmallCircle

/-!
# Periodic steady branches and Fourier reconstruction

See `Steady.matches` and `matches_decode`.
-/

noncomputable section
open Filter Topology
namespace HPTBW.Physical

structure Family where
  η : ℝ → Fn
  u : ℝ → Fn
  c : ℝ → ℝ

/-- Smooth, real even profiles with (11) as function identities and (12)
as the normalized Haar integral against the first Fourier character. -/
def Steady (α e : ℝ) (S : Family) : Prop :=
  Smooth (S.η e) ∧ RealEven (S.η e) ∧ Smooth (S.u e) ∧ RealEven (S.u e) ∧
  2 * cf (S.η e) 1 = (e:ℂ) ∧
  flux₁ (S.c e) (S.η e) (S.u e) = 0 ∧ flux₂ (S.c e) (S.u e) = K α (S.η e)

/-- Smallness here is uniform convergence of periodic functions. -/
def Branch (α : ℝ) (S : Family) : Prop :=
  S.c 0 = Paper.c₀ α ∧ ContinuousAt S.c 0 ∧
  Tendsto S.η (𝓝 0) (𝓝 0) ∧ Tendsto S.u (𝓝 0) (𝓝 0) ∧
  ∀ᶠ e in 𝓝 (0:ℝ), Steady α e S

def coeff (f : Fn) : Paper.Profile := fun j => (cf f j).re
def series (a : Paper.Profile) := syn (fun j => (a j : ℂ))
def encode (S : Family) : Paper.Stokes := ⟨coeff ∘ S.η, coeff ∘ S.u, S.c⟩
def decode (S : Paper.Stokes) : Family := ⟨series ∘ S.η, series ∘ S.u, S.c⟩

def Match (S : Family) (A : Paper.Stokes) (e : ℝ) :=
  S.c e = A.c e ∧ (∀ j, cf (S.η e) j = (A.η e j : ℂ)) ∧
    ∀ j, cf (S.u e) j = (A.u e j : ℂ)

theorem coeff_eq {f : Fn} (h : RealEven f) (j : ℤ) : cf f j = (coeff f j : ℂ) :=
  (Complex.conj_eq_iff_re.mp (((realEven_iff f).mp h).2 j)).symm

theorem series_eq {a : Paper.Profile} (h : Paper.SmoothEven a) (j : ℤ) :
    cf (series a) j = (a j : ℂ) := by
  apply cf_syn
  simpa using h.2 0

theorem smooth_match {f : Fn} {a : Paper.Profile} (h : ∀ j, cf f j = (a j : ℂ)) :
    Smooth f ∧ RealEven f ↔ Paper.SmoothEven a := by
  rw [smooth_iff, realEven_iff]
  simp only [Rapid, Paper.SmoothEven, h, Complex.norm_real, Real.norm_eq_abs,
    Complex.ofReal_inj, Complex.conj_ofReal, forall_const, and_true]
  exact and_comm

theorem cf_conv {f g : Fn} {a b : Paper.Profile}
    (hf : ∀ j, cf f j = (a j : ℂ)) (hg : ∀ j, cf g j = (b j : ℂ))
    (hs : Smooth g) (j : ℤ) : cf (f*g) j = (Paper.conv a b j : ℂ) := by
  have hm : Summable (fun k => ‖cf g k‖) := by simpa using (smooth_iff g).mp hs 0
  rw [← (product_sum f g hm j).tsum_eq, Paper.conv, Complex.ofReal_tsum]
  simp only [hf, hg, Complex.ofReal_mul]

theorem steady_iff {α e : ℝ} {S : Family} {A : Paper.Stokes}
    (ha : 0 < α) (hm : Match S A e) :
    Steady α e S ↔ Paper.Steady α e A := by
  obtain ⟨hc,hη,hu⟩ := hm
  have eq (h : Smooth (S.η e)) (k : Smooth (S.u e)) :
      (flux₁ (S.c e) (S.η e) (S.u e) = 0 ∧ flux₂ (S.c e) (S.u e) = K α (S.η e)) ↔
      ∀ j, A.c e * A.η e j = A.u e j + Paper.conv (A.η e) (A.u e) j ∧
        A.c e * A.u e j = Paper.symbol α j * A.η e j + Paper.conv (A.u e) (A.u e) j / 2 := by
    have hz (j : ℤ) : cf 0 j = 0 := by simp [cf_eq]
    rw [← cf_inj.eq_iff, ← cf_inj.eq_iff (a := flux₂ (S.c e) (S.u e)),
      funext_iff, funext_iff, ← forall_and]
    apply forall_congr'
    intro j
    simp only [flux₁, flux₂, cf_sub, cf_smul, hz, K_cf ha h, cf_conv hη hu k,
      cf_conv hu hu k, hc, hη, hu, ← Complex.ofReal_mul]
    rw [sub_eq_zero, sub_eq_iff_eq_add, add_comm, sub_eq_iff_eq_add]
    rw [mul_comm (2:ℂ)⁻¹, ← div_eq_mul_inv]
    norm_cast
  have ea : 2 * cf (S.η e) 1 = (e:ℂ) ↔ 2 * A.η e 1 = e := by rw [hη]; norm_cast
  constructor
  · rintro ⟨h,r,k,s,a,b⟩
    exact ⟨(smooth_match hη).mp ⟨h,r⟩, (smooth_match hu).mp ⟨k,s⟩, ea.mp a, (eq h k).mp b⟩
  rintro ⟨p,q,a,b⟩
  obtain ⟨h,r⟩ := (smooth_match hη).mpr p
  obtain ⟨k,s⟩ := (smooth_match hu).mpr q
  exact ⟨h,r,k,s,ea.mpr a,(eq h k).mpr b⟩

theorem Steady.matches {α e : ℝ} {S : Family} (h : Steady α e S) :
    Match S (encode S) e := ⟨rfl,coeff_eq h.2.1,coeff_eq h.2.2.2.1⟩

theorem matches_decode {α e : ℝ} {A : Paper.Stokes} (h : Paper.Steady α e A) :
    Match (decode A) A e := ⟨rfl,series_eq h.1,series_eq h.2.1⟩

end HPTBW.Physical
