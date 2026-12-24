import HPTBW.HigherOrder.Resonance.GeneralSubstitution
import HPTBW.HigherOrder.Resonance.GeneralFinite
import Mathlib.Analysis.Calculus.DSlope

/-! Deep water. The normalized frequency correction induces a flat path
in the coordinates of GeneralSubstitution. No lower bound on a
particular multivariate Taylor coefficient is required. -/
noncomputable section
namespace HPTBW.General
open Set Filter Topology Real

def small (a : ℝ) := exp (-2*a)
def fourth (a : ℝ) := exp (-(a/2))

theorem fourth_pow (a : ℝ) : fourth a ^ 4 = small a := by
  rw [fourth,← exp_nat_mul,small]
  congr 1
  push_cast
  ring

theorem small_pos (a : ℝ) : 0 < small a := exp_pos _

private theorem exp_dominates (s : ℝ) (hs : 0 < s) (k : ℕ) :
    Tendsto (fun a : ℝ => a^k * exp (-(s*a))) atTop (𝓝 0) := by
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    ((tendsto_id (x := atTop)).const_mul_atTop hs)
  have hh := h.div_const (s^k)
  rw [zero_div] at hh
  apply hh.congr
  intro a
  simp only [Function.comp_apply,id_eq,mul_pow]
  field_simp

private theorem flat_chart {c : ℝ → ℝ} {L : ℝ} (hL : L ≠ 0)
    (hc : Tendsto c atTop (𝓝 L)) {m : ℕ} (hm : 0 < m)
    {B : ℝ × ℝ → ℝ} (hB : AnalyticAt ℝ B (0,0))
    (hb : ∀ᶠ e in 𝓝[>] (0:ℝ), B (e,0) ≠ 0) :
    ∀ᶠ a in atTop, B (small a,fourth a ^ m * (1+a*small a*c a)) ≠ 0 := by
  let r := fun a => fourth a * (a*c a)
  let w := fun a => (a*c a)⁻¹
  have hflat (k : ℕ) : Tendsto (fun a => r a / w a ^ k) atTop (𝓝 0) := by
    have h := (exp_dominates (1/2) (by norm_num) (k+1)).mul (hc.pow (k+1))
    rw [zero_mul] at h
    apply h.congr
    intro a
    simp only [r,w,fourth,div_eq_mul_inv,inv_pow,inv_inv,one_mul,mul_assoc]
    ring_nf
  have hr : Tendsto r atTop (𝓝 0) := by simpa using hflat 0
  have hw : Tendsto w atTop (𝓝 0) := by
    simpa [w,mul_inv_rev] using! (hc.inv₀ hL).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hne : ∀ᶠ a in atTop, a*c a ≠ 0 :=
    ((eventually_gt_atTop (0:ℝ)).and (hc.eventually_ne hL)).mono
      fun _ h => mul_ne_zero h.1.ne' h.2
  have hA : AnalyticAt ℝ (B ∘ chart m) (0,0) :=
    (show AnalyticAt ℝ B (chart m (0,0)) by rw [chart_zero hm]; exact hB).comp (chart_analytic m)
  have h := off_flat_path hA (chart_nonzero hB hb hm) hr hw
    (hne.mono fun _ h => mul_ne_zero (exp_pos _).ne' h)
    (hne.mono fun _ h => inv_ne_zero h) hflat
  filter_upwards [h,hne] with a ha hn
  have hrw : r a * w a = fourth a := by
    unfold r w
    rw [mul_assoc,mul_inv_cancel₀ hn,mul_one]
  have hr3 : r a * fourth a^3 = a * small a * c a := by
    rw [← fourth_pow]
    unfold r
    ring
  simpa only [Function.comp_apply,chart,hrw,hr3,fourth_pow] using ha

/-- On the physical curve, a nonzero linear correction to x forces eventual
nonvanishing of every analytic coupling with nonzero rational slice. -/
theorem deep_nonzero {m : ℕ} (hm : 0 < m) {x : ℝ → ℝ} {D : ℝ} (hD : D ≠ 0)
    (hx : Tendsto (fun a => (x a - (m:ℝ)/4) / small a) atTop (𝓝 D))
    {B : ℝ × ℝ → ℝ} (hB : AnalyticAt ℝ B (0,0))
    (hb : ∀ᶠ e in 𝓝[>] (0:ℝ), B (e,0) ≠ 0) :
    ∀ᶠ a in atTop, B (small a,exp (-2*a*x a)) ≠ 0 := by
  let d := fun a => -2 * ((x a - (m:ℝ)/4) / small a)
  let z := fun a => a * small a * d a
  let c := fun a => d a * dslope exp 0 (z a)
  have hd : Tendsto d atTop (𝓝 (-2*D)) := tendsto_const_nhds.mul hx
  have hz : Tendsto z atTop (𝓝 0) := by
    have h : Tendsto (fun a => a * small a) atTop (𝓝 0) := by
      simpa only [pow_one,small,neg_mul] using exp_dominates 2 (by norm_num) 1
    simpa [z] using! h.mul hd
  have hc : Tendsto c atTop (𝓝 (-2*D)) := by
    have hs := continuousAt_dslope_same.mpr (hasDerivAt_exp 0).differentiableAt
    simpa [dslope_same,(hasDerivAt_exp 0).deriv] using! hd.mul (hs.tendsto.comp hz)
  filter_upwards [flat_chart (mul_ne_zero (by norm_num) hD) hc hm hB hb] with a ha
  have hz' : z a = -2*a*(x a - (m:ℝ)/4) := by
    have := small_pos a
    unfold z d
    field_simp
  have hds : 1 + a * small a * c a = exp (z a) := by
    have h := sub_smul_dslope exp 0 (z a)
    rw [sub_zero,smul_eq_mul,exp_zero] at h
    unfold c
    rw [← mul_assoc,show a * small a * d a = z a from rfl,h]
    ring
  rw [hds,hz',fourth,← exp_nat_mul,← exp_add] at ha
  rwa [show (m:ℝ)*(-(a/2)) + -2*a*(x a - (m:ℝ)/4) = -2*a*x a by ring] at ha

end HPTBW.General
