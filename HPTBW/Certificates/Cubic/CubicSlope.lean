import HPTBW.Certificates.Cubic.P3Signed
import HPTBW.HigherOrder.Resonance.ResonanceBranch

/-! Analyticity of the signed cubic and transversality at the isolated
critical depth.  We use the two intermediate Fourier rows, without taking
a square root of the paper's squared coupling. -/
noncomputable section
namespace HPTBW.P3
open Five Paper Filter Topology
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
attribute [local irreducible] etaC velC tauC b3Core

theorem loc_analytic {a : ℝ} (ha : 0 < a) : AnalyticAt ℝ loc a := by
  apply (General.loc_analytic (by norm_num : (1:ℝ) < 3) ha).congr
  filter_upwards [lt_mem_nhds ha] with t ht
  obtain ⟨hx,he⟩ := loc_spec ht
  exact ((General.loc_iff (by norm_num : (1:ℝ) < 3) ht hx.1).mpr (sub_eq_zero.mp he)).symm

private theorem kernel_an {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : AnalyticAt ℝ q a) (hn : q a ≠ 0) :
    AnalyticAt ℝ (fun t => scaledK t (q t)) a :=
  ((General.tanh_analytic (a*q a)).comp (f := fun t => t*q t) (analyticAt_id.mul hq)).div
    ((General.tanh_analytic a).mul hq) (mul_ne_zero (tanh_pos ha).ne' hn)

private theorem stat_an {a : ℝ} (ha : 0 < a) {j : ℤ} (hj : j ≠ 0) :
    AnalyticAt ℝ (fun t => stat t j) a := by
  have h : (j:ℝ) ≠ 0 := by exact_mod_cast hj
  apply (kernel_an ha (q := fun _ => j) analyticAt_const h).congr
  filter_upwards [lt_mem_nhds ha] with t ht
  have ht' := tanh_pos ht
  rw [stat,symbol,ite_eq_right hj,carrier_c₀_sq ht,scaledK]
  field_simp

private theorem harmonics {a : ℝ} (ha : 0 < a) :
    AnalyticAt ℝ (fun t => etaC t 2 2) a ∧ AnalyticAt ℝ (fun t => etaC t 3 3) a := by
  have h2 : AnalyticAt ℝ (fun t => 3/8 / (1-stat t 2)) a :=
    analyticAt_const.div (analyticAt_const.sub (stat_an ha (j := 2) (by decide))) (stat_ne ha (j := 2) (by decide))
  have he : AnalyticAt ℝ (fun t => etaC t 2 2) a := by
    apply h2.congr
    filter_upwards with t
    rw [etaC_off _ _ (by decide),source22]
    simp
  refine ⟨he,?_⟩
  have h3 : AnalyticAt ℝ (fun t => (3*etaC t 2 2/2-1/4) / (1-stat t 3)) a :=
    (((analyticAt_const.mul he).div analyticAt_const (by norm_num)).sub analyticAt_const).div
      (analyticAt_const.sub (stat_an ha (j := 3) (by decide))) (stat_ne ha (j := 3) (by decide))
  apply h3.congr
  filter_upwards with t
  rw [etaC_off t 3 (j:=3) (by decide),source33]
  norm_num [Finset.sum_range_succ,tauC_odd t (show 1%2 = 1 by decide)]

private theorem nonres {a : ℝ} (ha : 0 < a) (j : ℤ) (hj : ¬ (j = -1 ∨ j = -4)) :
    gap a j ≠ 0 := by
  obtain ⟨⟨hx,hx'⟩,he⟩ := loc_spec ha
  have e := off_ne ha hx hx' (sub_eq_zero.mp he) j (not_or.mp hj).1 (not_or.mp hj).2
  rw [gap,u0,show (1-s0 a/q0 a j)^2 = (s0 a/q0 a j - 1)^2 by ring]
  exact e

private theorem rows_an {a : ℝ}
    {r₀ r₁ r₂ r₃ d₁ d₂ H₁ H₂ H₃ V₁ V₂ V₃ : ℝ → ℝ}
    (u : AnalyticAt ℝ r₀ a) (v : AnalyticAt ℝ r₁ a) (w : AnalyticAt ℝ r₂ a)
    (s : AnalyticAt ℝ r₃ a) (d : AnalyticAt ℝ d₁ a) (e : AnalyticAt ℝ d₂ a)
    (hd : d₁ a ≠ 0) (he : d₂ a ≠ 0)
    (h : AnalyticAt ℝ H₁ a) (i : AnalyticAt ℝ H₂ a) (j : AnalyticAt ℝ H₃ a)
    (k : AnalyticAt ℝ V₁ a) (l : AnalyticAt ℝ V₂ a) (m : AnalyticAt ℝ V₃ a) :
    AnalyticAt ℝ (fun t => CDT.residual (r₃ t) (CDT.forcing (r₀ t) (r₁ t) (r₂ t)
      (d₁ t) (d₂ t) (H₁ t) (H₂ t) (H₃ t) (V₁ t) (V₂ t) (V₃ t))) a := by
  have f₁ := k.add (h.mul u)
  have h₁ := ((v.mul f₁).add (k.mul u)).neg.div d hd
  have v₁ := (v.mul h₁).sub f₁
  have f₂ := (((k.mul h₁).add l).add (h.mul v₁)).add (i.mul u)
  have h₂ := ((w.mul f₂).add ((k.mul v₁).add (l.mul u))).neg.div e he
  have v₂ := (w.mul h₂).sub f₂
  exact (s.mul (((((k.mul h₂).add (l.mul h₁)).add m).add (h.mul v₂)).add
    (i.mul v₁) |>.add (j.mul u))).add (((k.mul v₂).add (l.mul v₁)).add (m.mul u))


/-- The actual signed coupling is analytic along the collision curve. -/
theorem cubic_analytic {a : ℝ} (ha : 0 < a) : AnalyticAt ℝ b3 a := by
  have hx := (loc_spec ha).1
  have hl := loc_analytic ha
  have hs : AnalyticAt ℝ s0 a :=
    hl.add ((General.wave_analytic ha hx.1).comp (f := fun t => (t,loc t))
      (analyticAt_id.prod hl))
  have hq (j : ℤ) : AnalyticAt ℝ (fun t => q0 t j) a :=
    (hl.sub analyticAt_const).sub analyticAt_const
  have hn (j : ℤ) : q0 a j ≠ 0 := qNonzero hx.1 hx.2 j
  have hu (j : ℤ) : AnalyticAt ℝ (fun t => 1-u0 t j) a :=
    analyticAt_const.sub (hs.div (hq j) (hn j))
  have hg (j : ℤ) : AnalyticAt ℝ (fun t => gap t j) a :=
    (kernel_an ha (hq j) (hn j)).sub ((hu j).pow 2)
  obtain ⟨h₂,h₃⟩ := harmonics ha
  have hh : AnalyticAt ℝ (fun _ : ℝ => (1:ℝ)/2) a := analyticAt_const
  have hv : AnalyticAt ℝ (fun t => etaC t 2 2 - 1/4) a := h₂.sub analyticAt_const
  have hw : AnalyticAt ℝ (fun t => -etaC t 2 2 + etaC t 3 3 + 1/8) a :=
    (h₂.neg.add h₃).add analyticAt_const
  apply (rows_an (hu (-1)) (hu (-2)) (hu (-3)) (hu (-4)) (hg (-2)) (hg (-3))
    (nonres ha (-2) (by decide)) (nonres ha (-3) (by decide)) hh h₂ h₃ hh hv hw).congr
  filter_upwards [lt_mem_nhds ha] with t ht
  rw [← (CDT.rows ht).1,CDT.path,eta11,vel11,vel22,vel33]

/-- The certified two-point slope lower bound passes to the right-hand
limit, which is the ordinary derivative by analyticity. -/
theorem cubic_slope : 0.03 ≤ deriv b3 starA := by
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp
    (cubic_analytic star_pos).differentiableAt.hasDerivAt).2
  apply ge_of_tendsto h
  have hR : starA < 1.18630 := by
    have hr := fixed_depth.1.2
    exact lt_trans hr (by norm_num [right])
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds hR).filter_mono nhdsWithin_le_nhds]
    with t ht hu
  have ht' : starA < t := ht
  have hw : t ∈ Secant.window := ⟨CDT.star_mem.1.trans ht'.le,le_of_lt hu⟩
  rw [slope_def_field]
  exact ((lt_div_iff₀ (sub_pos.mpr ht')).mpr (Secant.slope_lower CDT.star_mem hw ht')).le

end HPTBW.P3
