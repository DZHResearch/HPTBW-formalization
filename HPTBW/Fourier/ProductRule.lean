import HPTBW.Fourier.Weak
import HPTBW.Fourier.CircleProduct

/-!
# Product rule for weak derivatives

See `WeakD.sub` and `WeakD.const_mul`.
-/
noncomputable section
namespace HPTBW.Physical
open MeasureTheory AddCircle
open scoped ComplexConjugate

private theorem mul_mem (a : Fn) (g : L) :
    MemLp (fun x => a x * g x) 2 haarAddCircle := by
  apply (Lp.memLp g).of_le_mul (c := ‖a‖)
  · exact a.continuous.aestronglyMeasurable.mul (Lp.memLp g).aestronglyMeasurable
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm x) (norm_nonneg _)

def timesL (a : Fn) (g : L) : L := (mul_mem a g).toLp _

theorem timesL_inner (φ a : Fn) (g : L) :
    inner ℂ (emb φ) (timesL a g) = inner ℂ (emb (bar a * φ)) g := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(mul_mem a g).coeFn_toLp, ContinuousMap.coeFn_toAEEqFun haarAddCircle φ,
    ContinuousMap.coeFn_toAEEqFun haarAddCircle (bar a * φ)] with x h k l
  change timesL a g x = a x * g x at h
  change emb φ x = φ x at k
  change emb (bar a * φ) x = (bar a * φ) x at l
  rw [h,k,l,ContinuousMap.mul_apply]
  simp [bar]
  ring

theorem timesL_emb (a f : Fn) : timesL a (emb f) = emb (a*f) := by
  apply Lp.ext
  filter_upwards [(mul_mem a (emb f)).coeFn_toLp, ContinuousMap.coeFn_toAEEqFun haarAddCircle f,
    ContinuousMap.coeFn_toAEEqFun haarAddCircle (a*f)] with x h k l
  change timesL a (emb f) x = a x * emb f x at h
  change emb f x = f x at k
  change emb (a*f) x = (a*f) x at l
  rw [h,k,l,ContinuousMap.mul_apply]

theorem D.bar_deriv {a b : Fn} (h : D a b) : D (bar a) (bar b) := by
  intro x
  exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt x (h x)

/-- Weak Leibniz rule with a C¹ multiplier and an H¹ argument. -/
theorem product_rule {a b f : Fn} {g : L} (ha : D a b) (hf : WeakD (emb f) g) :
    WeakD (emb (a*f)) (emb (b*f) + timesL a g) := by
  intro φ ψ ht
  have hd : D (bar a * φ) (bar b * φ + bar a * ψ) := fun x =>
    (ha.bar_deriv x).fun_mul (ht x)
  have he := hf _ _ hd
  rw [map_add,inner_add_left] at he
  rw [inner_add_right, ← timesL_emb b f, timesL_inner, timesL_inner, he,
    ← timesL_emb a f, timesL_inner]
  ring

theorem WeakD.sub {f g h k : L} (hf : WeakD f g) (hh : WeakD h k) :
    WeakD (f-h) (g-k) := by
  intro φ ψ ht
  rw [inner_sub_right,inner_sub_right,hf φ ψ ht,hh φ ψ ht]
  ring

theorem WeakD.const_mul {f g : L} (hf : WeakD f g) (c : ℂ) :
    WeakD (c • f) (c • g) := by
  intro φ ψ ht
  rw [inner_smul_right,inner_smul_right,hf φ ψ ht]
  ring

end HPTBW.Physical
