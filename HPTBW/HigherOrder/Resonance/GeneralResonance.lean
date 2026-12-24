import HPTBW.HigherOrder.Resonance.GeneralDeep

/-! Exact collision for arbitrary mode gap, its unique positive solution,
and the deep-water limit. The existence interval grows quadratically. -/
noncomputable section
namespace HPTBW.General
open Set Filter Topology Real

def sumWave (p a x : ℝ) := wave a x + wave a (x+p)

theorem rising {a p : ℝ} (hp : 1 < p) (ha : 0 < a) :
    StrictMonoOn (sumWave p a) (Ioi 0) := by
  intro x hx y _ h
  exact add_lt_add (wave_mono ha hx h)
    (wave_mono ha (add_pos hx (zero_lt_one.trans hp)) (add_lt_add_left h p))

theorem exists_collision {p a : ℝ} (hp : 1 < p) (ha : 0 < a) :
    ∃ x ∈ Ioo 0 (p^2), sumWave p a x = p := by
  have hp' := zero_lt_one.trans hp
  have h1 : 1 < p^2 := by nlinarith
  have hx : 0 < p^2 := zero_lt_one.trans h1
  have hc : Continuous (sumWave p a) :=
    (wave_continuous a).add ((wave_continuous a).comp (continuous_id.add continuous_const))
  have hlo : sumWave p a 0 < p := by
    simpa [sumWave,wave_zero] using wave_lt_self ha hp
  have hhi : p < sumWave p a (p^2) := by
    have ht : p^2 < wave a (p^2)^2 := by
      rw [wave_sq ha hx,lt_div_iff₀ (tanh_pos ha)]
      exact mul_lt_mul_of_pos_left (tanh_strictMono (by simpa using mul_lt_mul_of_pos_left h1 ha)) hx
    exact lt_add_of_lt_of_pos ((sq_lt_sq₀ hp'.le (wave_pos ha hx).le).mp ht)
      (wave_pos ha (add_pos hx hp'))
  exact intermediate_value_Ioo hx.le hc.continuousOn
    (show p ∈ Ioo _ _ from ⟨hlo,hhi⟩)

def loc (p a : ℝ) : ℝ :=
  if h : 1 < p ∧ 0 < a then (exists_collision h.1 h.2).choose else 0

theorem loc_spec {p a : ℝ} (hp : 1 < p) (ha : 0 < a) :
    0 < loc p a ∧ sumWave p a (loc p a) = p := by
  unfold loc
  rw [dite_eq_left (show 1 < p ∧ 0 < a from ⟨hp,ha⟩)]
  exact ⟨(exists_collision hp ha).choose_spec.1.1,(exists_collision hp ha).choose_spec.2⟩

theorem loc_iff {p a x : ℝ} (hp : 1 < p) (ha : 0 < a) (hx : 0 < x) :
    x = loc p a ↔ sumWave p a x = p := by
  obtain ⟨hx',h⟩ := loc_spec hp ha
  exact ⟨fun e => e.symm ▸ h,fun e => (rising hp ha).injOn hx hx' (e.trans h.symm)⟩

theorem tanh_small (x : ℝ) : tanh x = (1 - small x) / (1 + small x) := by
  rw [tanh_eq_sinh_div_cosh,sinh_eq,cosh_eq,small,show -2*x = -x + -x by ring,
    exp_add,exp_neg]
  have hx := exp_pos x
  field_simp

theorem small_zero : Tendsto small atTop (𝓝 0) := by
  exact tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2:ℝ) < 0))

theorem tanh_one : Tendsto tanh atTop (𝓝 1) := by
  rw [show tanh = fun x => (1 - small x) / (1 + small x) from funext tanh_small]
  simpa using! ((tendsto_const_nhds (x := (1:ℝ))).sub small_zero).div
    ((tendsto_const_nhds (x := (1:ℝ))).add small_zero) (by norm_num)

theorem wave_limit {q : ℝ} (hq : 0 < q) :
    Tendsto (fun a => wave a q) atTop (𝓝 (sqrt q)) := by
  simpa [wave] using! (((tendsto_const_nhds (x := q)).mul
    (tanh_one.comp (tendsto_id.atTop_mul_const hq))).div tanh_one one_ne_zero).sqrt

def deepX (p : ℝ) := (p-1)^2/4

theorem deepX_gt {p : ℝ} (hp : 3 < p) : 1 < deepX p := by unfold deepX; nlinarith

theorem loc_limit {p : ℝ} (hp : 1 < p) : Tendsto (loc p) atTop (𝓝 (deepX p)) := by
  have hx : 0 < deepX p := div_pos (sq_pos_of_pos (sub_pos.mpr hp)) (by norm_num)
  have hp' := zero_lt_one.trans hp
  have he : sqrt (deepX p) + sqrt (deepX p + p) = p := by
    rw [show deepX p + p = ((p+1)/2)^2 by unfold deepX; ring,
      show deepX p = ((p-1)/2)^2 by unfold deepX; ring,
      sqrt_sq (by linarith : 0 ≤ (p-1)/2),sqrt_sq (by linarith : 0 ≤ (p+1)/2)]
    ring
  have hh {x : ℝ} (h : 0 < x) :
      Tendsto (fun a => sumWave p a x) atTop (𝓝 (sqrt x + sqrt (x+p))) :=
    (wave_limit h).add (wave_limit (add_pos h hp'))
  apply tendsto_order.mpr
  constructor
  · intro x h
    by_cases hx' : 0 < x
    · have hb : sqrt x + sqrt (x+p) < p :=
        (add_lt_add (sqrt_lt_sqrt hx'.le h)
          (sqrt_lt_sqrt (add_pos hx' hp').le (by linarith))).trans_eq he
      filter_upwards [eventually_gt_atTop 0,(hh hx').eventually (gt_mem_nhds hb)] with a ha h'
      obtain ⟨hr,hr'⟩ := loc_spec hp ha
      exact (rising hp ha).lt_iff_lt hx' hr |>.mp (h'.trans_eq hr'.symm)
    · filter_upwards [eventually_gt_atTop 0] with a ha
      exact (not_lt.mp hx').trans_lt (loc_spec hp ha).1
  · intro x h
    have hb : p < sqrt x + sqrt (x+p) :=
      he.symm.trans_lt (add_lt_add (sqrt_lt_sqrt hx.le h)
        (sqrt_lt_sqrt (add_pos hx hp').le (show deepX p + p < x+p by linarith)))
    filter_upwards [eventually_gt_atTop 0,(hh (hx.trans h)).eventually (lt_mem_nhds hb)] with a ha h'
    obtain ⟨hr,hr'⟩ := loc_spec hp ha
    exact (rising hp ha).lt_iff_lt hr (hx.trans h) |>.mp (hr'.trans_lt h')

end HPTBW.General
