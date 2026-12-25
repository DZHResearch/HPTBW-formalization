import HPTBW.Depth.DepthMultiplier

/-! The steady profile inverse as the inverse of a jointly bounded
diagonal operator, with the two carrier modes replaced by the identity. -/
noncomputable section
namespace HPTBW.Depth
open Filter Topology Paper
set_option maxHeartbeats 900000

private def zeroMode : WOp :=
  multiplier (fun j => if j = 0 then 1 else 0) (C:=1) (by intro j; split <;> simp)

private def carrier : WOp :=
  multiplier (fun j => if j = 1 ∨ j = -1 then 1 else 0) (C:=1) (by intro j; split <;> simp)

private def reciprocal : WOp :=
  multiplier (fun j => (j:ℂ)⁻¹) (C:=1) (by
    intro j
    by_cases h : j = 0
    · simp [h]
    have hl : 1 ≤ |(j:ℝ)| := by exact_mod_cast Int.one_le_abs h
    have he : ‖(j:ℂ)‖ = |(j:ℝ)| := by rw [← Real.norm_eq_abs,← Complex.norm_real]; simp
    rw [norm_inv,he]
    exact inv_le_one_of_one_le₀ hl)

private def normalized (a : ℝ) : WOp :=
  (a / Real.tanh a) • zeroMode - (Real.tanh a)⁻¹ • (reciprocal * tangent (a,0))

private theorem normalized_an {a : ℝ} (ha : 0 < a) :
    AnalyticAt ℝ normalized a := by
  have h := General.tanh_analytic a
  have hn := (tanh_pos ha).ne'
  have ht : AnalyticAt ℝ (fun t => tangent (t,0)) a :=
    (tangent_an ha 0).comp (f:=fun t => (t,0)) (analyticAt_id.prod analyticAt_const)
  have hz : AnalyticAt ℝ (fun _ : ℝ => zeroMode) a := analyticAt_const
  have hr : AnalyticAt ℝ (fun _ : ℝ => reciprocal) a := analyticAt_const
  exact ((analyticAt_id.div h hn).smul hz).sub ((h.inv hn).smul (hr.mul ht))

private theorem normalized_apply {a : ℝ} (ha : 0 < a) (v : WSeq) (j : ℤ) :
    normalized a v j = ((symbol a j:ℂ) / (c₀ a:ℂ)^2) * v j := by
  simp only [normalized,sub_apply,lp.coeFn_sub,Pi.sub_apply,smul_apply,lp.coeFn_smul,
    Pi.smul_apply,Complex.real_smul,zeroMode,reciprocal,mul_apply_eq_comp,
    multiplier_apply,tangent_apply,← Complex.ofReal_pow,carrier_c₀_sq ha,symbol]
  by_cases h : j = 0
  · simp [h]
  simp only [ite_eq_right h,zero_sub,mul_zero,zero_mul,mul_neg,Real.tanh_neg]
  have hn := Complex.ofReal_ne_zero.mpr (tanh_pos ha).ne'
  have hj : (j:ℂ) ≠ 0 := by exact_mod_cast h
  have hp := Complex.ofReal_ne_zero.mpr ha.ne'
  push_cast
  field_simp

private def augmented (a : ℝ) : WOp := 1 - (1 - carrier) * normalized a

private theorem augmented_apply {a : ℝ} (ha : 0 < a) (v : WSeq) (j : ℤ) :
    augmented a v j = if j = 1 ∨ j = -1 then v j
      else (1 - (symbol a j:ℂ) / (c₀ a:ℂ)^2) * v j := by
  change v j - (normalized a v j - carrier (normalized a v) j) = _
  rw [carrier,multiplier_apply,normalized_apply ha]
  split <;> ring

private theorem inverse_formula {a : ℝ} (ha : 0 < a) :
    augmented a * (Rop a + carrier) = 1 ∧ (Rop a + carrier) * augmented a = 1 := by
  have hc (v : WSeq) (j : ℤ) : (Rop a + carrier) v j =
      if j = 1 ∨ j = -1 then v j else v j / (1 - (symbol a j:ℂ) / (c₀ a:ℂ)^2) := by
    change Rop a v j + carrier v j = _
    rw [Rop_apply ha,carrier,multiplier_apply]
    split <;> ring
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext j
    rw [mul_apply_eq_comp,augmented_apply ha,hc]
    split
    · rfl
    next hj =>
      rw [mul_div_cancel₀ _ (carrier_ne ha (not_or.mp hj).1 (not_or.mp hj).2)]
      rfl
  · apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext j
    rw [mul_apply_eq_comp,hc,augmented_apply ha]
    split
    · rfl
    next hj =>
      rw [mul_div_cancel_left₀ _ (carrier_ne ha (not_or.mp hj).1 (not_or.mp hj).2)]
      rfl

theorem rop_an {a : ℝ} (ha : 0 < a) : AnalyticAt ℝ Rop a := by
  have hu {b : ℝ} (hb : 0 < b) : IsUnit (augmented b) :=
    isUnit_iff_exists.mpr ⟨_,inverse_formula hb⟩
  have hc : AnalyticAt ℝ (fun _ : ℝ => 1 - carrier) a := analyticAt_const
  have hA : AnalyticAt ℝ augmented a := analyticAt_const.sub (hc.mul (normalized_an ha))
  have hi : AnalyticAt ℝ (fun t => Ring.inverse (augmented t)) a :=
    (analyticAt_inverse (𝕜:=ℝ) (hu ha).unit).comp (f:=augmented) hA
  have ht : AnalyticAt ℝ (fun _ : ℝ => carrier) a := analyticAt_const
  apply (hi.sub ht).congr
  filter_upwards [lt_mem_nhds ha] with b hb
  change Ring.inverse (augmented b) - carrier = Rop b
  rw [sub_eq_iff_eq_add]
  calc
    _ = Ring.inverse (augmented b) * (augmented b * (Rop b + carrier)) := by
      rw [(inverse_formula hb).1,mul_one]
    _ = _ := by rw [← mul_assoc,Ring.inverse_mul_cancel _ (hu hb),one_mul]

end HPTBW.Depth
