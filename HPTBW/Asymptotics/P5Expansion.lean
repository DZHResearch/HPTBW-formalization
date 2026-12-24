import HPTBW.Asymptotics.P5Collision

/-!
# Recovering the constant term

The error q (1 − tanh(α q)) tends to zero at fixed positive α.
Absolute control of this error is needed when squaring the relation.
-/

/-! The depth is fixed. The defect of t * wave(a,q)^2 from q is small
in absolute value, which recovers the constant term after squaring. -/
noncomputable section
namespace HPTBW.P5
open General Real Filter Topology

def defect (a q : ℝ) := q * (1 - tanh (a*q))

theorem defect_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (defect a) atTop (𝓝 0) := by
  have hm : Tendsto (fun q : ℝ => q * small (a*q)) atTop (𝓝 0) := by
    have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      ((tendsto_id (x := atTop)).const_mul_atTop (show 0 < 2*a by positivity))
    have h' := h.div_const (2*a)
    rw [zero_div] at h'
    apply h'.congr
    intro q
    simp only [Function.comp_apply,id_eq,pow_one,small]
    rw [show -2*(a*q) = -(2*a*q) by ring]
    field_simp
  have hs : Tendsto (fun q => small (a*q)) atTop (𝓝 0) :=
    small_zero.comp (tendsto_id.const_mul_atTop ha)
  have h := (hm.const_mul 2).div (hs.const_add 1) (by norm_num)
  rw [mul_zero,zero_div] at h
  apply h.congr
  intro q
  change 2 * (q * small (a*q)) / (1 + small (a*q)) = defect a q
  rw [defect,tanh_small]
  have hn : 1 + small (a*q) ≠ 0 := (add_pos zero_lt_one (small_pos (a*q))).ne'
  rw [one_sub_div hn,← mul_div_assoc]
  ring

theorem corrected_square {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    tanh a * wave a q ^ 2 = q - defect a q := by
  rw [wave_sq ha hq,mul_div_cancel₀ _ (tanh_pos ha).ne',defect]
  ring

private theorem sq_bound {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    tanh a * wave a q ^ 2 ≤ q := by
  rw [corrected_square ha hq]
  exact sub_le_self _ (mul_nonneg hq.le (sub_nonneg.mpr (tanh_lt_one _).le))

theorem lower {p a : ℝ} (ha : 0 < a) (hp : 1 < p) :
    tanh a * p^2 ≤ 4 * (loc p a + p) := by
  obtain ⟨hx,he⟩ := loc_spec hp ha
  have hp0 := zero_lt_one.trans hp
  have hlt := wave_mono ha hx (lt_add_of_pos_right (loc p a) hp0)
  unfold sumWave at he
  have hl : p ≤ 2 * wave a (loc p a + p) := by linarith
  have hs := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp0.le hl 2) (tanh_pos ha).le
  linarith only [hs,sq_bound ha (add_pos hx hp0)]

theorem loc_large {a : ℝ} (ha : 0 < a) :
    Tendsto (fun p => loc p a) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop (8 / tanh a),
    eventually_ge_atTop b] with p hp h hb
  have hl := mul_le_mul_of_nonneg_right ((div_le_iff₀ (tanh_pos ha)).mp h)
    (zero_lt_one.trans hp).le
  linarith only [lower ha hp,hl,hb]

def delta (a p : ℝ) := wave a (loc p a + p) - wave a (loc p a)

theorem delta_eq {a p : ℝ} (ha : 0 < a) (hp : 1 < p) :
    delta a p = (1 + (defect a (loc p a) - defect a (loc p a+p))/p) / tanh a := by
  obtain ⟨hx,he⟩ := loc_spec hp ha
  have hp0 := zero_lt_one.trans hp
  unfold sumWave at he
  have h : tanh a * p * delta a p =
      p + (defect a (loc p a) - defect a (loc p a+p)) := by
    unfold delta
    linear_combination
      corrected_square ha (add_pos hx hp0) - corrected_square ha hx -
      tanh a * (wave a (loc p a+p) - wave a (loc p a)) * he
  have ht := tanh_pos ha
  field_simp
  linarith only [h]

theorem delta_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (delta a) atTop (𝓝 (1 / tanh a)) := by
  have hx := loc_large ha
  have h := (((defect_zero ha).comp hx).sub
    ((defect_zero ha).comp (hx.atTop_add_atTop tendsto_id))).div_atTop tendsto_id
  have hl := (h.const_add 1).div_const (tanh a)
  rw [add_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 1] with p hp
  exact (delta_eq ha hp).symm

/-- Exact remainder identity on the positive gap axis. -/
theorem balance {a p : ℝ} (ha : 0 < a) (hp : 1 < p) :
    loc p a + p - (tanh a*p^2/4 + p/2) =
      tanh a * (delta a p)^2 / 4 +
      (defect a (loc p a) + defect a (loc p a+p))/2 := by
  obtain ⟨hx,he⟩ := loc_spec hp ha
  unfold sumWave at he
  unfold delta
  linear_combination
    tanh a * (wave a (loc p a) + wave a (loc p a+p) + p) / 4 * he -
    corrected_square ha hx / 2 -
    corrected_square ha (add_pos hx (zero_lt_one.trans hp)) / 2

theorem offset {a : ℝ} (ha : 0 < a) :
    Tendsto (fun p : ℝ => loc p a + p - (tanh a*p^2/4 + p/2))
      atTop (𝓝 (1/(4*tanh a))) := by
  have hx := loc_large ha
  have hd := ((defect_zero ha).comp hx).add
    ((defect_zero ha).comp (hx.atTop_add_atTop tendsto_id))
  have h := ((((delta_limit ha).pow 2).const_mul (tanh a)).div_const 4).add
    (hd.div_const 2)
  rw [show tanh a * (1 / tanh a)^2 / 4 + (0 + 0) / 2 = 1/(4*tanh a) by
    have := tanh_pos ha
    field_simp
    ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with p hp
  exact (balance ha hp).symm

end HPTBW.P5
