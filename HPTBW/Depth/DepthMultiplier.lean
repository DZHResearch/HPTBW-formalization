import HPTBW.Stokes.Carrier
import HPTBW.HigherOrder.Resonance.ResonanceBranch

/-! Analyticity in operator norm of the depth-dependent Fourier multiplier.
The projections onto the modes of absolute index n give a power series
with a fixed unit radius bound. -/
noncomputable section
namespace HPTBW.Depth
open Filter Topology
set_option maxHeartbeats 900000

def tangent (u : ℝ × ℝ) : WOp :=
  multiplier (fun j => (Real.tanh (u.1*(u.2-j)):ℂ)) (C:=1) (by
    intro j
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (Real.abs_tanh_lt_one _).le)

theorem tangent_apply (a x : ℝ) (v : WSeq) (j : ℤ) :
    tangent (a,x) v j = (Real.tanh (a*(x-j)):ℂ)*v j := rfl

private def P (n : ℕ) : WOp :=
  multiplier (fun j => if j.natAbs = n then 1 else 0) (C:=1) (by intro j; split <;> simp)

private theorem norm_P (n : ℕ) : ‖P n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul]
  apply hasSum_le _ (wseq_hasSum (P n u)) (wseq_hasSum u)
  intro j
  rw [P,multiplier_apply]
  split <;> simp

private def series : FormalMultilinearSeries ℝ ℝ WOp :=
  fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (P n)

private theorem radius : 1 ≤ series.radius := by
  have h := series.le_radius_of_bound (r:=1) 1 (by
    intro n
    simpa only [series,ContinuousMultilinearMap.norm_mkPiRing,NNReal.coe_one,one_pow,mul_one]
      using norm_P n)
  simpa using h

private theorem inside {a : ℝ} (ha : 0 < a) :
    Real.exp (-2*a) ∈ Metric.eball (0:ℝ) series.radius := by
  rw [Metric.mem_eball,edist_dist,dist_zero_right,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact lt_of_lt_of_le (ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (by linarith))) radius

private def radial (a : ℝ) : WOp := series.sum (Real.exp (-2*a))

private theorem radial_an {a : ℝ} (ha : 0 < a) : AnalyticAt ℝ radial a := by
  have h := (series.hasFPowerSeriesOnBall (zero_lt_one.trans_le radius)).analyticAt_of_mem (inside ha)
  exact h.comp (f := fun t : ℝ => Real.exp (-2*t))
    (analyticAt_rexp.comp (f := fun t : ℝ => -2*t) (analyticAt_const.mul analyticAt_id))

private theorem radial_apply {a : ℝ} (ha : 0 < a) (u : WSeq) (j : ℤ) :
    radial a u j = (Real.exp ((j.natAbs:ℝ)*(-2*a)):ℂ) * u j := by
  let L := (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 1 j).comp (ContinuousLinearMap.apply ℂ WSeq u)
  change L (∑' n, series n (fun _ => Real.exp (-2*a))) = _
  rw [L.map_tsum (series.summable (inside ha)),tsum_eq_single j.natAbs,Real.exp_nat_mul]
  · change (series _ _ u) j = _
    simp [series,ContinuousMultilinearMap.mkPiRing_apply,lp.coeFn_smul,Complex.real_smul,P]
  · intro n hn
    change (series _ _ u) j = 0
    simp [series,ContinuousMultilinearMap.mkPiRing_apply,lp.coeFn_smul,P,Ne.symm hn]

private def plus : WOp :=
  multiplier (fun j => if 0 ≤ j then 1 else 0) (C:=1) (by intro j; split <;> simp)

private def minus : WOp :=
  multiplier (fun j => if 0 ≤ j then 0 else 1) (C:=1) (by intro j; split <;> simp)

private def factor (u : ℝ × ℝ) : WOp :=
  (Real.exp (2*u.1*u.2) • plus + Real.exp (-2*u.1*u.2) • minus) * radial u.1

private theorem factor_an {a : ℝ} (ha : 0 < a) (x : ℝ) :
    AnalyticAt ℝ factor (a,x) := by
  have h (c : ℝ) : AnalyticAt ℝ (fun u : ℝ × ℝ => Real.exp (c*u.1*u.2)) (a,x) :=
    analyticAt_rexp.comp (f := fun u : ℝ × ℝ => c*u.1*u.2)
      ((analyticAt_const.mul analyticAt_fst).mul analyticAt_snd)
  have hp : AnalyticAt ℝ (fun _ : ℝ × ℝ => plus) (a,x) := analyticAt_const
  have hm : AnalyticAt ℝ (fun _ : ℝ × ℝ => minus) (a,x) := analyticAt_const
  have hr : AnalyticAt ℝ (fun u : ℝ × ℝ => radial u.1) (a,x) :=
    (radial_an ha).comp_of_eq (f:=fun u : ℝ × ℝ => u.1) analyticAt_fst rfl
  exact (((h 2).smul hp).add ((h (-2)).smul hm)).mul hr

private def signed (j : ℤ) (t : ℝ) := if 0 ≤ j then t else -t

private theorem factor_apply {a : ℝ} (ha : 0 < a) (x : ℝ) (v : WSeq) (j : ℤ) :
    factor (a,x) v j = (Real.exp (2*signed j (a*(x-j))):ℂ) * v j := by
  simp only [factor,mul_apply_eq_comp,add_apply,lp.coeFn_add,Pi.add_apply,
    smul_apply,lp.coeFn_smul,Pi.smul_apply,Complex.real_smul,
    plus,minus,multiplier_apply,radial_apply ha,signed]
  split
  next h =>
    have he : (j.natAbs:ℝ) = j := by
      simpa using congrArg (fun s : ℤ => (s:ℝ)) (Int.natAbs_of_nonneg h)
    rw [he,one_mul,zero_mul,mul_zero,add_zero,← mul_assoc,← Complex.ofReal_mul,← Real.exp_add]
    congr 3
    ring
  next h =>
    have he : (j.natAbs:ℝ) = -(j:ℝ) := by
      simpa using congrArg (fun s : ℤ => (s:ℝ)) (Int.ofNat_natAbs_of_nonpos (not_le.mp h).le)
    rw [he,zero_mul,mul_zero,zero_add,one_mul,← mul_assoc,← Complex.ofReal_mul,← Real.exp_add]
    congr 3
    ring

private theorem factor_unit {a : ℝ} (ha : 0 < a) (x : ℝ) :
    IsUnit (1 + factor (a,x)) := by
  let d := fun j => 1 + Real.exp (2*signed j (a*(x-j)))
  have hd (j : ℤ) : 1 ≤ d j := le_add_of_nonneg_right (Real.exp_pos _).le
  have hn (j : ℤ) : (d j:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (hd j)).ne'
  let B : WOp := multiplier (fun j => (d j:ℂ)⁻¹) (C:=1) (by
    intro j
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs]
    exact inv_le_one_of_one_le₀ ((hd j).trans (le_abs_self _)))
  have he (v : WSeq) (j : ℤ) : (1 + factor (a,x)) v j = (d j:ℂ) * v j := by
    change v j + factor (a,x) v j = _
    rw [factor_apply ha]
    simp only [d,Complex.ofReal_add,Complex.ofReal_one,add_mul,one_mul]
  have hB (v : WSeq) (j : ℤ) : B v j = (d j:ℂ)⁻¹ * v j := rfl
  refine isUnit_iff_exists.mpr ⟨B,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext j
    rw [mul_apply_eq_comp,he,hB,mul_inv_cancel_left₀ (hn j)]
    rfl
  · apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext j
    rw [mul_apply_eq_comp,hB,he,inv_mul_cancel_left₀ (hn j)]
    rfl

private theorem tanh_identity (t : ℝ) :
    (1 + Real.exp (2*t)) * Real.tanh t = Real.exp (2*t) - 1 := by
  rw [Real.tanh_eq,two_mul,Real.exp_add,Real.exp_neg]
  have h := Real.exp_pos t
  field_simp
  ring

private theorem factor_eq {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (1 + factor (a,x)) * tangent (a,x) = (plus - minus) * (factor (a,x) - 1) := by
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext j
  change tangent (a,x) v j + factor (a,x) (tangent (a,x) v) j =
    plus (factor (a,x) v - v) j - minus (factor (a,x) v - v) j
  rw [factor_apply ha,tangent_apply,plus,minus,multiplier_apply,multiplier_apply,
    lp.coeFn_sub,Pi.sub_apply,factor_apply ha]
  have he : (1 + (Real.exp (2*signed j (a*(x-j))):ℂ)) *
      (Real.tanh (signed j (a*(x-j))):ℂ) = (Real.exp (2*signed j (a*(x-j))):ℂ) - 1 := by
    exact_mod_cast tanh_identity (signed j (a*(x-j)))
  unfold signed at *
  by_cases hj : 0 ≤ j
  · simp only [ite_eq_left hj] at he ⊢
    linear_combination v j * he
  · simp only [ite_eq_right hj,Real.tanh_neg,Complex.ofReal_neg] at he ⊢
    linear_combination -v j * he

/-- Real analyticity in both parameters in the operator norm topology. -/
theorem tangent_an {a : ℝ} (ha : 0 < a) (x : ℝ) : AnalyticAt ℝ tangent (a,x) := by
  let D := fun u => 1 + factor u
  let N := fun u => (plus - minus) * (factor u - 1)
  have hD : AnalyticAt ℝ D (a,x) := analyticAt_const.add (factor_an ha x)
  have hN : AnalyticAt ℝ N (a,x) := analyticAt_const.mul ((factor_an ha x).sub analyticAt_const)
  have hi : AnalyticAt ℝ (fun u => Ring.inverse (D u)) (a,x) :=
    (analyticAt_inverse (𝕜:=ℝ) (factor_unit ha x).unit).comp (f:=D) hD
  apply (hi.mul hN).congr
  have hc : ContinuousAt (fun u : ℝ × ℝ => u.1) (a,x) := continuousAt_fst
  filter_upwards [hc.eventually (lt_mem_nhds ha)] with u hu
  change Ring.inverse (D u) * N u = tangent u
  rw [show N u = D u * tangent u from (factor_eq hu u.2).symm,← mul_assoc,
    Ring.inverse_mul_cancel _ (factor_unit hu u.2),one_mul]

end HPTBW.Depth
