import HPTBW.Certificates.Cubic.P3Exp

/-!
# Bracketing the collision location for the cubic coupling

See `fixed` and `bracket`.
-/
noncomputable section
open Set Filter Topology
namespace HPTBW.P3

def balance (a x : ℝ) := wave a x + wave a (x+3) - 3

theorem rising {a x y : ℝ} (ha : 0 < a) (hx : 0 < x) (h : x < y) :
    balance a x < balance a y := by
  unfold balance
  linarith [wave_mono ha hx h, wave_mono ha (by linarith : 0 < x+3) (by linarith : x+3 < y+3)]

theorem resonance3 {a : ℝ} (ha : 0 < a) : ∃ x ∈ Ioo (0:ℝ) 1, balance a x = 0 := by
  have hc : Continuous (balance a) :=
    ((wave_continuous a).add ((wave_continuous a).comp (continuous_id.add continuous_const))).sub continuous_const
  have h0 : balance a 0 < 0 := by
    unfold balance
    rw [wave_zero,zero_add,zero_add]
    linarith [wave_lt_self ha (by norm_num : (1:ℝ) < 3)]
  have h1 : 0 < balance a 1 := by
    have hw := wave_sq ha (by norm_num : (0:ℝ) < 1 + 3)
    have hm : 4 < wave a (1+3)^2 := by
      rw [hw,lt_div_iff₀ (tanh_pos ha)]
      linarith [tanh_strictMono (by linarith : a < a*(1+3))]
    unfold balance
    rw [wave_one ha]
    nlinarith [wave_pos ha (by norm_num : (0:ℝ) < 1 + 3)]
  exact intermediate_value_Ioo zero_le_one hc.continuousOn (show (0:ℝ) ∈ Ioo _ _ from ⟨h0,h1⟩)

def loc (a : ℝ) := if ha : 0 < a then (resonance3 ha).choose else 0

theorem loc_spec {a : ℝ} (ha : 0 < a) : loc a ∈ Ioo (0:ℝ) 1 ∧ balance a (loc a) = 0 := by
  unfold loc
  rw [dif_pos ha]
  exact (resonance3 ha).choose_spec

theorem loc_lt {a x : ℝ} (ha : 0 < a) (h : 0 < balance a x) (hx : 0 < x) : loc a < x := by
  have hs := loc_spec ha
  rcases lt_trichotomy (loc a) x with e | e | e
  · exact e
  · rw [← e,hs.2] at h; exact False.elim (lt_irrefl _ h)
  · linarith [rising ha hx e,hs.2]

theorem lt_loc {a x : ℝ} (ha : 0 < a) (h : balance a x < 0) : x < loc a := by
  have hs := loc_spec ha
  rcases lt_trichotomy x (loc a) with e | e | e
  · exact e
  · rw [e,hs.2] at h; exact False.elim (lt_irrefl _ h)
  · linarith [rising ha hs.1.1 e,hs.2]

theorem loc_cont {a : ℝ} (ha : 0 < a) : ContinuousAt loc a := by
  have cw (x : ℝ) : ContinuousAt (fun z => wave z x) a :=
    ((continuousAt_const.mul (continuous_tanh.continuousAt.comp
      (continuousAt_id.mul continuousAt_const))).div continuous_tanh.continuousAt (tanh_pos ha).ne').sqrt
  have cb (x : ℝ) : ContinuousAt (fun z => balance z x) a :=
    ((cw x).add (cw (x+3))).sub continuousAt_const
  have hs := loc_spec ha
  apply tendsto_order.2
  constructor
  · intro x hx
    by_cases hp : 0 < x
    · have hh : balance a x < 0 := by linarith [rising ha hp hx,hs.2]
      filter_upwards [lt_mem_nhds ha,(cb x).eventually (gt_mem_nhds hh)] with z hz hu
      exact lt_loc hz hu
    · filter_upwards [lt_mem_nhds ha] with z hz
      exact (le_of_not_gt hp).trans_lt (loc_spec hz).1.1
  · intro x hx
    have hh : 0 < balance a x := by linarith [rising ha hs.1.1 hx,hs.2]
    filter_upwards [lt_mem_nhds ha,(cb x).eventually (lt_mem_nhds hh)] with z hz hu
    exact loc_lt hz hu (hs.1.1.trans hx)

def scaled (k : ℤ) : ℝ := (k:ℝ)/D
theorem fixed (I : Set ℝ) (k : ℤ) : Bound I (fun _ => scaled k) k k := by
  refine ⟨continuousOn_const,fun z _ => ?_⟩
  rw [scaled, mul_div_cancel₀ _ dp.ne']
  exact ⟨le_rfl,le_rfl⟩

theorem bracket {I : Set ℝ} {a : ℝ → ℝ} {l h : ℤ} (ha : ∀ z ∈ I, 0 < a z)
    (hc : ContinuousOn a I) (hh : 0 < h)
    (left : ∀ z ∈ I, balance (a z) (scaled l) < 0)
    (right : ∀ z ∈ I, 0 < balance (a z) (scaled h)) :
    Bound I (fun z => loc (a z)) l h := by
  refine ⟨fun z hz => (loc_cont (ha z hz)).comp_continuousWithinAt (hc z hz),fun z hz => ?_⟩
  have hp : 0 < scaled h := div_pos (by exact_mod_cast hh) dp
  have L := (div_lt_iff₀ dp).mp (lt_loc (ha z hz) (left z hz))
  have H := (lt_div_iff₀ dp).mp (loc_lt (ha z hz) (right z hz) hp)
  rw [mul_comm]
  exact ⟨L.le,H.le⟩

end HPTBW.P3
