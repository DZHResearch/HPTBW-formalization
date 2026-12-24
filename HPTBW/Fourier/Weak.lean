import HPTBW.Fourier.CircleDeriv
import Mathlib.Tactic.Ring

/-!
# Weak derivatives and Sobolev regularity

See `weak_of_sob` and `sobolev_iff`.
-/

noncomputable section
namespace HPTBW.Physical
open MeasureTheory AddCircle
open scoped ComplexConjugate InnerProductSpace

/-- Integration by parts on the periodic interval, with the test function in
the conjugate-linear slot. No Fourier condition is imposed here. -/
def WeakD (f g : L) : Prop :=
  ∀ φ ψ : Fn, D φ ψ → inner ℂ (emb φ) g = - inner ℂ (emb ψ) f

private theorem inner_mode (f : L) (j : ℤ) :
    inner ℂ (emb (fourier j)) f = fourierCoeff f j := by
  rw [← fourierBasis_repr, HilbertBasis.repr_apply_apply, coe_fourierBasis]
  rfl

private theorem inner_series (f g : L) :
    inner ℂ f g = ∑' j : ℤ, conj (fourierCoeff f j) * fourierCoeff g j := by
  rw [← fourierBasis.tsum_inner_mul_inner f g]
  apply tsum_congr
  intro j
  rw [← fourierBasis_repr, ← fourierBasis_repr, HilbertBasis.repr_apply_apply,
    HilbertBasis.repr_apply_apply, inner_conj_symm]

/-- All periodic continuously differentiable tests give exactly the same
condition as the multiplier i·j, with the zero mode included. -/
theorem weak_iff (f g : L) :
    WeakD f g ↔ ∀ j : ℤ, fourierCoeff g j = Complex.I * (j:ℂ) * fourierCoeff f j := by
  constructor
  · intro h j
    have he := h _ _ (D_mode j)
    rw [map_smul, inner_smul_left, inner_mode, inner_mode] at he
    simpa [map_mul, mul_assoc] using he
  · intro h φ ψ hd
    rw [inner_series, inner_series, ← tsum_neg]
    apply tsum_congr
    intro j
    rw [cf_emb, cf_emb, D.cf_eq hd, h]
    simp only [map_mul, Complex.conj_I, map_intCast]
    ring

/-- Surjectivity of the Fourier transform from L² onto square-summable sequences. -/
theorem realize_L {a : ℤ → ℂ} (h : Summable (fun j => ‖a j‖^2)) :
    ∃ f : L, ∀ j, fourierCoeff f j = a j := by
  have ha : Memℓp a 2 := by
    apply memℓp_gen
    simpa using h
  let b : lp (fun _ : ℤ => ℂ) 2 := ⟨a, ha⟩
  refine ⟨(@fourierBasis T _).repr.symm b, ?_⟩
  intro j
  rw [← fourierBasis_repr, LinearIsometryEquiv.apply_symm_apply]

private theorem norm_mode_sq (j : ℤ) (z : ℂ) :
    ‖Complex.I * (j:ℂ) * z‖^2 = (j:ℝ)^2 * ‖z‖^2 := by
  simp [mul_pow, sq_abs]

theorem D.toWeak {f g : Fn} (h : D f g) : WeakD (emb f) (emb g) := by
  apply (weak_iff _ _).mpr
  intro j
  rw [cf_emb, cf_emb, D.cf_eq h]

theorem WeakD.unique {f g₁ g₂ : L} (h₁ : WeakD f g₁) (h₂ : WeakD f g₂) : g₁ = g₂ := by
  apply fourierBasis.repr.injective
  ext j
  rw [fourierBasis_repr, fourierBasis_repr, (weak_iff _ _).mp h₁, (weak_iff _ _).mp h₂]


private theorem mode_parseval (f : L) :
    HasSum (fun j : ℤ => ‖fourierCoeff f j‖^2) (‖f‖^2) := by
  simp_rw [← fourierBasis_repr]
  have h : HasSum (fun j => ‖fourierBasis.repr f j‖^2) (‖fourierBasis.repr f‖^2) := by
    apply_mod_cast lp.hasSum_norm ?_ (fourierBasis.repr f)
    simp
  simpa using h

/-- Parseval's identity for the periodic graph norm, with normalized Haar measure. -/
theorem weak_parseval {f g : L} (h : WeakD f g) :
    HasSum (fun j : ℤ => (1+(j:ℝ)^2)*‖fourierCoeff f j‖^2) (‖f‖^2+‖g‖^2) := by
  have he := (mode_parseval f).add (mode_parseval g)
  simp only [(weak_iff f g).mp h, norm_mode_sq] at he
  simpa only [add_mul, one_mul] using he

theorem sobolev_L_iff (f : L) : (∃ g : L, WeakD f g) ↔ Sob (fourierCoeff f) := by
  constructor
  · rintro ⟨g, h⟩
    exact (weak_parseval h).summable
  · intro h
    unfold Sob at h
    have hs : Summable (fun j : ℤ => ‖Complex.I * (j:ℂ) * fourierCoeff f j‖^2) := by
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ h
      intro j
      rw [norm_mode_sq, add_mul, one_mul]
      exact le_add_of_nonneg_left (sq_nonneg _)
    obtain ⟨g, hg⟩ := realize_L hs
    exact ⟨g, (weak_iff f g).mpr hg⟩

theorem sob_of_weak {f g : L} (h : WeakD f g) : Sob (fourierCoeff f) :=
  (sobolev_L_iff f).mp ⟨g, h⟩

theorem weak_of_sob {f : L} (h : Sob (fourierCoeff f)) : ∃ g : L, WeakD f g :=
  (sobolev_L_iff f).mpr h

theorem sobolev_iff (f : Fn) : (∃ g : L, WeakD (emb f) g) ↔ Sob (cf f) := by
  rw [sobolev_L_iff, show fourierCoeff (emb f) = cf f from funext (cf_emb f)]

end HPTBW.Physical


