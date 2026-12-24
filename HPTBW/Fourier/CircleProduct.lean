import Mathlib.MeasureTheory.Measure.Haar.Unique
import HPTBW.Fourier.CircleBase

/-!
# Fourier coefficients of products and symmetries

See `cf_bar` and `realEven_iff`.
-/

noncomputable section
namespace HPTBW.Physical
open MeasureTheory AddCircle
open scoped ComplexConjugate

def coeffL (j : ℤ) : L →L[ℂ] ℂ := innerSL ℂ (emb (fourier j))

theorem coeffL_eq (f : L) (j : ℤ) : coeffL j f = fourierCoeff f j := by
  rw [← fourierBasis_repr, HilbertBasis.repr_apply_apply, coe_fourierBasis]
  rfl

theorem extL {f g : L} (h : ∀ j, fourierCoeff f j = fourierCoeff g j) : f = g := by
  apply fourierBasis.repr.injective
  ext j
  rw [fourierBasis_repr, fourierBasis_repr, h]

theorem cf_eq (f : Fn) (j : ℤ) : cf f j = coeffL j (emb f) := by
  rw [coeffL_eq, cf_emb]

theorem cf_sub (f g : Fn) (j : ℤ) : cf (f-g) j = cf f j - cf g j := by
  simp only [cf_eq, map_sub]

theorem cf_smul (z : ℂ) (f : Fn) (j : ℤ) : cf (z • f) j = z * cf f j := by
  simp only [cf_eq, map_smul, smul_eq_mul]

theorem cf_mode (f : Fn) (j k : ℤ) : cf (f * fourier k) j = cf f (j-k) := by
  unfold cf fourierCoeff
  apply integral_congr_ae
  filter_upwards with x
  rw [ContinuousMap.mul_apply, neg_sub, sub_eq_add_neg, fourier_add]
  simp only [smul_eq_mul]
  ring

theorem product_sum (f g : Fn) (hg : Summable (fun j => ‖cf g j‖)) (j : ℤ) :
    HasSum (fun k => cf f (j-k) * cf g k) (cf (f*g) j) := by
  have hs := hasSum_fourier_series_of_summable (f := g) (Summable.of_norm hg)
  have ht := (coeffL j).hasSum (emb.hasSum (hs.mul_left f))
  rw [← cf_eq] at ht
  refine ht.congr_fun ?_
  intro k
  rw [← cf_eq, mul_smul_comm, cf_smul, cf_mode, mul_comm]
  rfl

def RealEven (f : Fn) : Prop := (∀ x, f (-x) = f x) ∧ ∀ x, conj (f x) = f x

def flip (f : Fn) : Fn := ⟨fun x => f (-x), by fun_prop⟩
def bar (f : Fn) : Fn := ⟨fun x => conj (f x), by fun_prop⟩

theorem cf_flip (f : Fn) (j : ℤ) : cf (flip f) j = cf f (-j) := by
  unfold cf fourierCoeff
  let : (@haarAddCircle T _).Regular := by unfold haarAddCircle; infer_instance
  rw [← integral_neg_eq_self (fun x : Circle => fourier (-j) x • flip f x)]
  apply integral_congr_ae
  filter_upwards with x
  simp [flip, fourier_apply, smul_neg, neg_smul]

theorem cf_bar (f : Fn) (j : ℤ) : cf (bar f) j = conj (cf f (-j)) := by
  unfold cf fourierCoeff
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp only [neg_neg, fourier_neg, smul_eq_mul, map_mul]
  rfl

theorem realEven_iff (f : Fn) :
    RealEven f ↔ (∀ j, cf f (-j) = cf f j) ∧ ∀ j, conj (cf f j) = cf f j := by
  constructor
  · rintro ⟨h, hr⟩
    have h₁ : flip f = f := ContinuousMap.ext h
    have h₂ : bar f = f := ContinuousMap.ext hr
    have he (j : ℤ) : cf f (-j) = cf f j := by rw [← cf_flip, h₁]
    exact ⟨he, fun j => by simpa only [h₂, he] using (cf_bar f j).symm⟩
  · rintro ⟨he, hr⟩
    have h₁ : flip f = f := cf_inj (funext fun j => (cf_flip f j).trans (he j))
    have h₂ : bar f = f := cf_inj (funext fun j => by rw [cf_bar, he, hr])
    exact ⟨fun x => DFunLike.congr_fun h₁ x, fun x => DFunLike.congr_fun h₂ x⟩

end HPTBW.Physical
