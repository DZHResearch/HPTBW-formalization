import HPTBW.HigherOrder.Resonance.GeneralResonance

/-! The linear correction of the actual collision follows algebraically by
subtracting the two squared dispersion relations. No implicit expansion of
the collision or interchange of limits is needed here. -/
noncomputable section
namespace HPTBW.General
open Set Filter Topology Real

theorem small_product {q : ℝ → ℝ} {Q : ℝ} (hQ : 0 < Q) (hq : Tendsto q atTop (𝓝 Q)) :
    Tendsto (fun a => small (a * q a)) atTop (𝓝 0) := by
  apply small_zero.comp
  apply tendsto_atTop_mono' _ _ (tendsto_id.atTop_mul_const (half_pos hQ))
  filter_upwards [eventually_ge_atTop 0,hq.eventually (lt_mem_nhds (half_lt_self hQ))]
    with a ha h
  exact mul_le_mul_of_nonneg_left h.le ha

def delta (a q : ℝ) := (wave a q ^ 2 - q) / small a

private theorem delta_eq {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    delta a q = 2*q*(1-small (a*(q-1))) / ((1+small (a*q))*(1-small a)) := by
  have hs : small (a*q) = small a * small (a*(q-1)) := by
    unfold small
    rw [← exp_add]; congr 1; ring
  have hu : 0 < 1 - small a := by
    apply sub_pos.mpr
    unfold small
    exact exp_lt_one_iff.mpr (by linarith)
  have ht := small_pos a
  have hr := small_pos (a*(q-1))
  rw [delta,wave_sq ha hq,tanh_small,tanh_small,hs]
  field_simp
  ring

theorem delta_limit {q : ℝ → ℝ} {Q : ℝ} (hQ : 1 < Q) (hq : Tendsto q atTop (𝓝 Q)) :
    Tendsto (fun a => delta a (q a)) atTop (𝓝 (2*Q)) := by
  have hQ' := zero_lt_one.trans hQ
  have hu := small_product (sub_pos.mpr hQ) (hq.sub_const 1)
  have hv := small_product hQ' hq
  have h := ((hq.const_mul 2).mul ((tendsto_const_nhds (x := (1:ℝ))).sub hu)).div
    (((tendsto_const_nhds (x := (1:ℝ))).add hv).mul
      ((tendsto_const_nhds (x := (1:ℝ))).sub small_zero)) (by norm_num)
  simp only [sub_zero,add_zero,mul_one,div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0,hq.eventually (lt_mem_nhds hQ')] with a ha h
  exact (delta_eq ha h).symm

private theorem correction_eq {p a x : ℝ} (hp : 0 < p) (he : sumWave p a x = p) :
    (x - deepX p)/small a =
      let d := (delta a x - delta a (x+p)) / (2*p)
      d*(p-1+small a*d) - delta a x := by
  have hs := small_pos a
  let d := (delta a x - delta a (x+p)) / (2*p)
  have hm : wave a x = (p-1)/2 + small a*d := by
    unfold sumWave at he
    have hy : wave a (x+p) = p - wave a x := by linarith
    unfold d delta
    rw [hy]
    field_simp
    ring
  change (x - deepX p)/small a = d*(p-1+small a*d) - delta a x
  unfold delta deepX
  rw [hm]
  field_simp
  ring

theorem loc_correction {p : ℝ} (hp : 3 < p) :
    Tendsto (fun a => (loc p a - deepX p) / small a) atTop (𝓝 (-(p^2-1)/2)) := by
  have hp' : 1 < p := by linarith
  have hq := loc_limit hp'
  have hx := deepX_gt hp
  have hl := delta_limit hx hq
  have hr := delta_limit (show 1 < deepX p + p by linarith) (hq.add_const p)
  let d := fun a => (delta a (loc p a) - delta a (loc p a+p)) / (2*p)
  have hd : Tendsto d atTop (𝓝 (-1)) := by
    have h := (hl.sub hr).div_const (2*p)
    rw [show (2*deepX p - 2*(deepX p+p))/(2*p) = -1 by
      have hp0 : 0 < p := by linarith
      field_simp; ring] at h
    exact h
  have h := (hd.mul ((tendsto_const_nhds (x := p-1)).add (small_zero.mul hd))).sub hl
  rw [show -1 * (p-1 + 0 * -1) - 2*deepX p = -(p^2-1)/2 by unfold deepX; ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with a ha
  exact (correction_eq (zero_lt_one.trans hp') (loc_spec hp' ha).2).symm

/-- A nonzero slice suffices, for each integer mode gap at least four. -/
theorem physical_nonzero {p : ℕ} (hp : 4 ≤ p)
    {B : ℝ × ℝ → ℝ} (hB : AnalyticAt ℝ B (0,0))
    (hb : ∀ᶠ e in 𝓝[>] (0:ℝ), B (e,0) ≠ 0) :
    ∀ᶠ a in atTop, B (small a,small (a * loc p a)) ≠ 0 := by
  have hp' : 3 < (p:ℝ) := by exact_mod_cast (show 3 < p by omega)
  have hd : -((p:ℝ)^2-1)/2 ≠ 0 := by nlinarith
  have hx := loc_correction hp'
  have hm : 0 < (p-1)^2 := by have h : 0 < p-1 := by omega
                              exact pow_pos h _
  rw [show deepX p = (((p-1)^2:ℕ):ℝ)/4 by unfold deepX; push_cast [Nat.cast_sub (show 1 ≤ p by omega)]; rfl] at hx
  simpa only [small,mul_assoc] using deep_nonzero hm hd hx hB hb

/-- Final passage to a finite exceptional set; the analytic realization and
the nonzero slice are hypotheses to be established for a given recurrence. -/
theorem finite_exceptional {p : ℕ} (hp : 4 ≤ p)
    {b : ℝ → ℝ} (ha : AnalyticOnNhd ℝ b (Ioi 0)) (hs : Shallow b)
    {B : ℝ × ℝ → ℝ} (hB : AnalyticAt ℝ B (0,0))
    (hb : ∀ᶠ e in 𝓝[>] (0:ℝ), B (e,0) ≠ 0)
    (he : ∀ᶠ a in atTop, b a = B (small a,small (a * loc p a))) :
    {a | 0 < a ∧ b a = 0}.Finite := by
  apply finite_zeros ha hs
  filter_upwards [physical_nonzero hp hB hb,he] with a hn h
  exact h.symm ▸ hn

end HPTBW.General
