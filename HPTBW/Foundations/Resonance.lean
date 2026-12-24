import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Dispersion derivatives and separation of the colliding modes

See `mode_distinct` and `detuning_pos`.
-/

noncomputable section
namespace HPTBW

open Real Set

/-- Unsigned dispersion, extended evenly to negative wave numbers. -/
def wave (α q : ℝ) := Real.sqrt (q * Real.tanh (α * q) / Real.tanh α)

theorem hasDerivAt_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hn := (hasDerivAt_id' x).fun_neg.exp
  have hs : HasDerivAt Real.sinh (Real.cosh x) x := by
    rw [show Real.sinh = fun r => (Real.exp r - Real.exp (-r)) / 2 from funext Real.sinh_eq]
    simpa only [Real.cosh_eq, mul_neg_one, sub_neg_eq_add] using
      ((Real.hasDerivAt_exp x).fun_sub hn).div_const 2
  have hc : HasDerivAt Real.cosh (Real.sinh x) x := by
    rw [show Real.cosh = fun r => (Real.exp r + Real.exp (-r)) / 2 from funext Real.cosh_eq]
    simpa only [Real.sinh_eq, mul_neg_one, sub_eq_add_neg] using
      ((Real.hasDerivAt_exp x).fun_add hn).div_const 2
  rw [show Real.tanh = fun r => Real.sinh r / Real.cosh r from funext Real.tanh_eq_sinh_div_cosh]
  convert hs.fun_div hc (Real.cosh_pos x).ne' using 1
  field_simp [(Real.cosh_pos x).ne']

theorem tanh_strictMono : StrictMono Real.tanh := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(hasDerivAt_tanh x).deriv, sub_pos]
  simpa using (sq_lt_sq.mpr (show |Real.tanh x| < |(1 : ℝ)| by
    simpa using Real.abs_tanh_lt_one x))

theorem tanh_pos {α : ℝ} (hα : 0 < α) : 0 < Real.tanh α := by
  simpa using tanh_strictMono hα

theorem continuous_tanh : Continuous Real.tanh :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_tanh x).continuousAt

/-- The slopes of tanh on adjacent positive intervals strictly decrease. -/
theorem tanh_ratio {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    a * Real.tanh b < b * Real.tanh a := by
  have mvt := fun {x y : ℝ} (h : x < y) =>
    exists_hasDerivAt_eq_slope Real.tanh (fun r => 1 - Real.tanh r ^ 2)
      h continuous_tanh.continuousOn (fun r _ => hasDerivAt_tanh r)
  obtain ⟨c, hc, ec⟩ := mvt ha
  obtain ⟨d, hd, ed⟩ := mvt hab
  have hs := (sq_lt_sq₀ (tanh_pos hc.1).le (tanh_pos (ha.trans hd.1)).le).mpr
    (tanh_strictMono (hc.2.trans hd.1))
  have h : (Real.tanh b - Real.tanh a) / (b - a) < Real.tanh a / a := by
    simp only [Real.tanh_zero, sub_zero] at ec
    rw [← ec, ← ed]
    linarith
  linarith [(div_lt_div_iff₀ (sub_pos.mpr hab) ha).mp h]

theorem wave_pos {α q : ℝ} (hα : 0 < α) (hq : 0 < q) : 0 < wave α q :=
  Real.sqrt_pos.mpr (div_pos (mul_pos hq (tanh_pos (mul_pos hα hq))) (tanh_pos hα))

theorem wave_sq {α q : ℝ} (hα : 0 < α) (hq : 0 < q) :
    (wave α q)^2 = q * Real.tanh (α * q) / Real.tanh α :=
  Real.sq_sqrt (div_pos (mul_pos hq (tanh_pos (mul_pos hα hq))) (tanh_pos hα)).le

theorem wave_continuous (α : ℝ) : Continuous (wave α) :=
  (continuous_id.mul (continuous_tanh.comp (continuous_const.mul continuous_id))).div_const
    (Real.tanh α) |>.sqrt

theorem wave_one {α : ℝ} (hα : 0 < α) : wave α 1 = 1 := by
  simp [wave, (tanh_pos hα).ne']

theorem wave_zero (α : ℝ) : wave α 0 = 0 := by simp [wave]

theorem wave_neg (α q : ℝ) : wave α (-q) = wave α q := by
  simp [wave, Real.tanh_neg]

theorem wave_mono {α a b : ℝ} (hα : 0 < α) (ha : 0 < a) (hab : a < b) :
    wave α a < wave α b := by
  have hb := ha.trans hab
  apply (sq_lt_sq₀ (wave_pos hα ha).le (wave_pos hα hb).le).mp
  rw [wave_sq hα ha, wave_sq hα hb]
  apply div_lt_div_of_pos_right _ (tanh_pos hα)
  exact mul_lt_mul hab (tanh_strictMono (mul_lt_mul_of_pos_left hab hα)).le
    (tanh_pos (mul_pos hα ha)) hb.le

theorem wave_ratio {α a b : ℝ} (hα : 0 < α) (ha : 0 < a) (hab : a < b) :
    a * wave α b < b * wave α a := by
  have hb := ha.trans hab
  have h := tanh_ratio (mul_pos hα ha) (mul_lt_mul_of_pos_left hab hα)
  rw [mul_assoc, mul_assoc] at h
  have h' := lt_of_mul_lt_mul_left h hα.le
  apply (sq_lt_sq₀ (mul_pos ha (wave_pos hα hb)).le
    (mul_pos hb (wave_pos hα ha)).le).mp
  rw [mul_pow, mul_pow, wave_sq hα hb, wave_sq hα ha, ← mul_div_assoc, ← mul_div_assoc]
  apply div_lt_div_of_pos_right _ (tanh_pos hα)
  linarith only [mul_lt_mul_of_pos_left h' (mul_pos ha hb)]

theorem wave_lt_self {α q : ℝ} (hα : 0 < α) (hq : 1 < q) : wave α q < q := by
  simpa [wave_one hα] using wave_ratio hα zero_lt_one hq

theorem self_lt_wave {α q : ℝ} (hα : 0 < α) (hq : 0 < q) (hq' : q < 1) :
    q < wave α q := by
  simpa [wave_one hα] using wave_ratio hα hq hq'

/-- The resonant parameter exists at every positive finite depth and obeys
both strict inequalities used by the polynomial certificate. -/
theorem resonance {α : ℝ} (hα : 0 < α) :
    ∃ x : ℝ, 0 < x ∧ x < 1 / 2 ∧ wave α x + wave α (x + 2) = 2 ∧
      0 < wave α x ∧ (wave α x)^2 < x ∧ x < 2 - 4 * wave α x + (wave α x)^2 := by
  have hc : Continuous (fun x => wave α x + wave α (x + 2)) :=
    (wave_continuous α).add ((wave_continuous α).comp (continuous_id.add continuous_const))
  have hlo : wave α 0 + wave α (0 + 2) < 2 := by
    simpa [wave_zero] using wave_lt_self hα (show (1 : ℝ) < 2 by norm_num)
  have hhi : 2 < wave α 1 + wave α (1 + 2) := by
    have h := wave_mono hα zero_lt_one (show (1 : ℝ) < 1 + 2 by norm_num)
    linarith [wave_one hα]
  obtain ⟨x, ⟨hx, hx'⟩, he⟩ :=
    intermediate_value_Ioo (show (0 : ℝ) ≤ 1 by norm_num) hc.continuousOn
      (show (2 : ℝ) ∈ Ioo _ _ from ⟨hlo, hhi⟩)
  change wave α x + wave α (x + 2) = 2 at he
  have hl : (wave α x)^2 < x := by
    rw [wave_sq hα hx, div_lt_iff₀ (tanh_pos hα)]
    exact mul_lt_mul_of_pos_left (tanh_strictMono (mul_lt_of_lt_one_right hα hx')) hx
  have hy : 0 < x + 2 := by linarith
  have hr : x + 2 < (wave α (x + 2))^2 := by
    rw [wave_sq hα hy, lt_div_iff₀ (tanh_pos hα)]
    exact mul_lt_mul_of_pos_left (tanh_strictMono (lt_mul_of_one_lt_right hα (by linarith))) hy
  rw [show wave α (x + 2) = 2 - wave α x by linarith] at hr
  exact ⟨x, hx, by linarith [self_lt_wave hα hx hx'], he, wave_pos hα hx, hl, by linarith⟩

theorem resonance_unique {α x y : ℝ} (hα : 0 < α) (hx : 0 < x) (hy : 0 < y)
    (ex : wave α x + wave α (x + 2) = 2)
    (ey : wave α y + wave α (y + 2) = 2) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · linarith [wave_mono hα hx h,
      wave_mono hα (show 0 < x + 2 by linarith) (add_lt_add_left h 2)]
  · exact h
  · linarith [wave_mono hα hy h,
      wave_mono hα (show 0 < y + 2 by linarith) (add_lt_add_left h 2)]

theorem minus_strictMono {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (fun q => q - wave α q) (Ioi 1) := by
  intro a ha b _ hab
  change 1 < a at ha
  have ha' : 0 < a := by linarith
  apply lt_of_mul_lt_mul_left _ ha'.le
  linarith only [wave_ratio hα ha' hab,
    mul_lt_mul_of_pos_left (wave_lt_self hα ha) (sub_pos.mpr hab)]

/-- Exact multiplicity at Floquet parameter μ = -x, in the convention q = -(j + μ).
The two signs here use the unsigned (even) dispersion. -/
theorem modes {α x : ℝ} (hα : 0 < α) (hx : 0 < x) (hx' : x < 1 / 2)
    (he : wave α x + wave α (x + 2) = 2) (j : ℤ) :
    (x - j + wave α (x - j) = x + wave α x ↔ j = 0) ∧
    (x - j - wave α (x - j) = x + wave α x ↔ j = -2) := by
  have hu := wave_pos hα hx
  constructor
  · constructor
    · intro h
      rcases lt_trichotomy j 0 with hj | hj | hj
      · have hn : (j : ℝ) < 0 := by exact_mod_cast hj
        linarith [wave_mono hα hx (show x < x - j by linarith)]
      · exact hj
      · have hp : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
        have hq : 0 < -(x - j) := by linarith
        rw [← wave_neg α (x - j)] at h
        rcases lt_trichotomy (-(x - j)) 1 with h₁ | h₁ | h₁
        · linarith [wave_mono hα hq h₁, wave_one hα]
        · rw [h₁, wave_one hα] at h
          linarith
        · linarith [wave_lt_self hα h₁]
    · rintro rfl
      simp
  · constructor
    · intro h
      have hn : j < 0 := by
        by_contra! hj
        have hnn : (0 : ℝ) ≤ j := by exact_mod_cast hj
        have hw : 0 ≤ wave α (x - j) := Real.sqrt_nonneg _
        linarith
      have hj : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
      have hm : x - (j : ℝ) - wave α (x - j) = x + 2 - wave α (x + 2) := by linarith
      have eq : x - (j : ℝ) = x + 2 :=
        (minus_strictMono hα).injOn
          (show 1 < x - (j : ℝ) by linarith) (show 1 < x + 2 by linarith) hm
      exact_mod_cast (show (j : ℝ) = -2 by linarith)
    · rintro rfl
      norm_num
      linarith

theorem wave_deriv_pos {α q : ℝ} (hα : 0 < α) (hq : 0 < q) :
    0 < deriv (wave α) q := by
  have ht := tanh_pos hα
  have htq := tanh_pos (mul_pos hα hq)
  have hd := (hasDerivAt_tanh (α * q)).comp q ((hasDerivAt_id' q).const_mul α)
  have h := (((hasDerivAt_id' q).fun_mul hd).div_const (Real.tanh α)).sqrt
    (div_pos (mul_pos hq htq) ht).ne'
  have he : 0 < 1 - Real.tanh (α * q)^2 := by
    rw [sub_pos]
    simpa using (sq_lt_sq.mpr (show |Real.tanh (α * q)| < |(1 : ℝ)| by
      simpa using Real.abs_tanh_lt_one _))
  simp only [Function.comp_apply, one_mul, mul_one] at h
  unfold wave
  rw [h.deriv]
  positivity

theorem mode_distinct {α x : ℝ} (hα : 0 < α) (hx : 0 < x) (hx' : x < 1 / 2)
    (j : ℤ) : x - j - wave α (x - j) < x - j + wave α (x - j) := by
  have hw : 0 < wave α (x - j) := by
    rcases le_or_gt j 0 with hj | hj
    · have h : (j : ℝ) ≤ 0 := by exact_mod_cast hj
      exact wave_pos hα (by linarith)
    · have h : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
      rw [← wave_neg]
      exact wave_pos hα (by linarith)
  linarith

theorem detuning_pos {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    0 < (-1 + deriv (wave α) (x + 2)) - (-1 - deriv (wave α) x) := by
  linarith [wave_deriv_pos hα hx, wave_deriv_pos hα (show 0 < x + 2 by linarith)]

#check resonance
#print axioms resonance
#print axioms modes
#print axioms resonance_unique
#print axioms wave_deriv_pos
#print axioms mode_distinct
#print axioms detuning_pos
end HPTBW
