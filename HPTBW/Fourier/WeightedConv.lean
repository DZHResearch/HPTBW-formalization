import HPTBW.Fourier.Weight
import HPTBW.Fourier.Wiener
import Mathlib.Topology.Algebra.Module.Star

/-! The weight 2^|j| is submultiplicative. In weighted coordinates this
gives a contractive bilinear product whose physical coefficients are
ordinary convolution. Both Fourier symmetries act isometrically. -/

noncomputable section
namespace HPTBW
open scoped ComplexConjugate

private def weightRatio (j k : ℤ) : ℂ :=
  ((wt j / (wt (j-k) * wt k) : ℝ) : ℂ)

private theorem weightRatio_le (j k : ℤ) : ‖weightRatio j k‖ ≤ 1 := by
  have hd := mul_pos (wt_pos (j-k)) (wt_pos k)
  rw [weightRatio, Complex.norm_real,
    Real.norm_of_nonneg (div_pos (wt_pos j) hd).le, div_le_iff₀ hd, one_mul]
  exact wt_sub_mul j k

def wc : W →L[ℂ] W →L[ℂ] W := convK weightRatio weightRatio_le

theorem norm_wc_le (f g : W) : ‖wc f g‖ ≤ ‖f‖ * ‖g‖ :=
  norm_convK_le weightRatio weightRatio_le f g

theorem opNorm_wc_le : ‖wc‖ ≤ 1 := opNorm_convK_le weightRatio weightRatio_le

theorem unpack_wc (f g : W) (j : ℤ) :
    unpack (wc f g) j = ∑' k : ℤ, unpack f (j-k)*unpack g k := by
  unfold unpack wc
  rw [convK_apply, ← tsum_div_const]
  apply tsum_congr
  intro k
  have hw (i : ℤ) : (wt i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (wt_pos i).ne'
  unfold weightRatio
  push_cast
  field_simp [hw]

theorem unpack_injective : Function.Injective unpack := by
  intro f g h
  apply lp.ext
  funext j
  exact (div_left_inj₀ (Complex.ofReal_ne_zero.mpr (wt_pos j).ne')).mp (congrFun h j)

private theorem reflected_norm_sum (f : W) :
    HasSum (fun j : ℤ => ‖f (-j)‖) ‖f‖ :=
  (Equiv.neg ℤ).hasSum_iff.mpr (wiener_hasSum_norm f)

def reflectW : W →L[ℂ] W := by
  let T : W →ₗ[ℂ] W := {
    toFun := fun f => ⟨fun j => f (-j), by
      apply memℓp_gen
      simpa using (reflected_norm_sum f).summable⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  apply T.mkContinuous 1
  intro f
  rw [one_mul]
  exact ((wiener_hasSum_norm (T f)).unique (reflected_norm_sum f)).le

def conjW : W →L[ℝ] W := (starL' ℝ (A := W)).toContinuousLinearMap

@[simp] theorem reflectW_apply (f : W) (j : ℤ) : reflectW f j = f (-j) := rfl
@[simp] theorem conjW_apply (f : W) (j : ℤ) : conjW f j = conj (f j) := rfl

@[simp] theorem reflectW_involutive (f : W) : reflectW (reflectW f) = f := by
  apply lp.ext
  funext j
  simp

@[simp] theorem conjW_involutive (f : W) : conjW (conjW f) = f := star_star f

@[simp] theorem norm_reflectW (f : W) : ‖reflectW f‖ = ‖f‖ :=
  (wiener_hasSum_norm (reflectW f)).unique (reflected_norm_sum f)

@[simp] theorem norm_conjW (f : W) : ‖conjW f‖ = ‖f‖ := norm_star f

@[simp] theorem unpack_reflectW (f : W) (j : ℤ) :
    unpack (reflectW f) j = unpack f (-j) := by simp [unpack]

@[simp] theorem unpack_conjW (f : W) (j : ℤ) :
    unpack (conjW f) j = conj (unpack f j) := by simp [unpack]

theorem reflectW_wc (f g : W) : reflectW (wc f g) = wc (reflectW f) (reflectW g) := by
  apply unpack_injective
  funext j
  rw [unpack_reflectW, unpack_wc, unpack_wc, ← (Equiv.neg ℤ).tsum_eq]
  apply tsum_congr
  intro k
  simp [sub_eq_add_neg, add_comm]

theorem conjW_wc (f g : W) : conjW (wc f g) = wc (conjW f) (conjW g) := by
  apply unpack_injective
  funext j
  rw [unpack_conjW, unpack_wc, unpack_wc, Complex.conj_tsum]
  simp only [unpack_conjW, map_mul]

theorem summable_unpack_mul (f g : W) (j : ℤ) :
    Summable (fun k : ℤ => unpack f (j-k)*unpack g k) := by
  have hs : Summable (fun k : ℤ => ‖unpack g k‖) := by simpa using unpack_summable g 0
  refine (hs.mul_left ‖f‖).of_norm_bounded ?_
  intro k
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (unpack_norm_le f (j-k)) (norm_nonneg _)

theorem conjW_smul (z : ℂ) (f : W) : conjW (z • f) = conj z • conjW f := by
  apply lp.ext
  funext j
  simp only [conjW_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, map_mul]

theorem unpack_real {f : W} (hf : conjW f = f) (j : ℤ) :
    ((unpack f j).re : ℂ) = unpack f j := by
  apply Complex.conj_eq_iff_re.mp
  rw [← unpack_conjW, hf]

theorem unpack_cross {f : W} (hf : conjW f = f) (g : W) (j : ℤ) :
    unpack (wc f g) j = Paper.cross (fun k => (unpack f k).re) (unpack g) j := by
  simp only [unpack_wc, Paper.cross, unpack_real hf]

theorem unpack_conv {f g : W} (hf : conjW f = f) (hg : conjW g = g) (j : ℤ) :
    (unpack (wc f g) j).re =
      Paper.conv (fun k => (unpack f k).re) (fun k => (unpack g k).re) j := by
  have hw : conjW (wc f g) = wc f g := by rw [conjW_wc, hf, hg]
  apply Complex.ofReal_injective
  rw [unpack_real hw]
  simp only [unpack_wc, Paper.conv, Complex.ofReal_tsum, Complex.ofReal_mul,
    unpack_real hf, unpack_real hg]

theorem wc_comm (f g : W) : wc f g = wc g f := by
  apply unpack_injective
  funext j
  rw [unpack_wc, unpack_wc, ← (Equiv.subLeft j).tsum_eq]
  apply tsum_congr
  intro k
  simp [mul_comm]

theorem unpack_smoothEven_of_fixed {f : W} (hf : reflectW f = f) :
    Paper.SmoothEven (fun j => (unpack f j).re) :=
  unpack_smoothEven f (fun j => by rw [← reflectW_apply, hf])

#print axioms unpack_wc
#print axioms reflectW_wc
#print axioms conjW_wc
#print axioms unpack_conv
#print axioms unpack_cross

end HPTBW
