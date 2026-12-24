import HPTBW.HigherOrder.Resonance.GeneralFlat

/-! Make the logarithmic deviation a second coordinate. This is an
analytic change on a punctured sector and preserves nonzero germs. -/
noncomputable section
namespace HPTBW.General
open Set Filter Topology

def chart (m : ℕ) (x : ℝ × ℝ) : ℝ × ℝ :=
  let v := x.1 * x.2
  (v^4, v^m * (1 + x.1 * v^3))

theorem chart_zero {m : ℕ} (hm : 0 < m) : chart m (0,0) = (0,0) := by
  simp [chart,zero_pow hm.ne']

theorem chart_analytic (m : ℕ) : AnalyticAt ℝ (chart m) (0,0) := by
  have hf : AnalyticAt ℝ (@Prod.fst ℝ ℝ) (0,0) := analyticAt_fst
  have hs : AnalyticAt ℝ (@Prod.snd ℝ ℝ) (0,0) := analyticAt_snd
  have hv := hf.mul hs
  exact (hv.pow 4).prod ((hv.pow m).mul (analyticAt_const.add (hf.mul (hv.pow 3))))

private theorem vary {B : ℝ × ℝ → ℝ} {m : ℕ} {d : ℝ}
    (hd : 0 < d) (hz : ∀ᶠ x in 𝓝 (d,d), B (chart m x) = 0) :
    ∀ᶠ z in 𝓝 (chart m (d,d)).2, B ((d*d)^4,z) = 0 := by
  let v := d*d
  let z₀ := (chart m (d,d)).2
  let r := fun z : ℝ => (z / v^m - 1) / v^3
  have hv : 0 < v := mul_pos hd hd
  have hr : r z₀ = d := by
    change (v^m * (1+d*v^3) / v^m - 1) / v^3 = d
    field_simp
    ring
  have ht : Tendsto r (𝓝 z₀) (𝓝 d) := by
    have hc : ContinuousAt r z₀ :=
      ((continuousAt_id.div_const _).sub continuousAt_const).div_const _
    simpa only [hr] using hc.tendsto
  have hw : Tendsto (fun z => v / r z) (𝓝 z₀) (𝓝 d) := by
    have h : v / d = d := by unfold v; field_simp
    simpa only [h] using! (tendsto_const_nhds (x := v)).div ht hd.ne'
  filter_upwards [(ht.prodMk_nhds hw).eventually hz,ht.eventually_ne hd.ne'] with z h hne
  have h1 : r z * (v / r z) = v := by field_simp
  have h2 : v^m * (1+r z*v^3) = z := by unfold r; field_simp; ring
  simpa only [chart,h1,h2] using h

theorem chart_nonzero {B : ℝ × ℝ → ℝ} (hB : AnalyticAt ℝ B (0,0))
    (hb : ∀ᶠ e in 𝓝[>] (0:ℝ), B (e,0) ≠ 0)
    {m : ℕ} (hm : 0 < m) : ¬∀ᶠ x in 𝓝 ((0,0):ℝ × ℝ), B (chart m x) = 0 := by
  intro hz
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hB.eventually_analyticAt
  have ht : Tendsto (fun d : ℝ => (d,d)) (𝓝[>] 0) (𝓝 (0,0)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hc : Tendsto (fun d : ℝ => chart m (d,d)) (𝓝[>] 0) (𝓝 (0,0)) := by
    simpa only [chart_zero hm] using! (chart_analytic m).continuousAt.tendsto.comp ht
  have he : Tendsto (fun d : ℝ => (d*d)^4) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact (continuousAt_fst (p := ((0,0):ℝ × ℝ))).tendsto.comp hc
    filter_upwards [self_mem_nhdsWithin] with d hd
    change 0 < d at hd
    exact pow_pos (mul_pos hd hd) 4
  obtain ⟨d,hd,hdz,hdB,hdn⟩ := ((eventually_mem_nhdsWithin (a := 0) (s := Ioi (0:ℝ))).and
    ((ht.eventually hz.eventually_nhds).and
      ((hc.eventually (Metric.ball_mem_nhds _ hε)).and (he.eventually hb)))).exists
  let z₀ := (chart m (d,d)).2
  have hd' : 0 < d := hd
  have hpos : 0 ≤ z₀ := by unfold z₀ chart; dsimp; positivity
  have hA : AnalyticOnNhd ℝ (fun z => B ((d*d)^4,z)) (Icc 0 z₀) := by
    intro z hz'
    have hy : ((d*d)^4,z) ∈ Metric.ball ((0,0):ℝ × ℝ) ε := by
      change ((d*d)^4,z) ∈ Metric.ball (0:ℝ × ℝ) ε
      change ((d*d)^4,z₀) ∈ Metric.ball (0:ℝ × ℝ) ε at hdB
      rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at hdB ⊢
      refine ⟨hdB.1,lt_of_le_of_lt ?_ hdB.2⟩
      simp only [Real.norm_eq_abs, abs_of_nonneg hz'.1,abs_of_nonneg hpos]
      exact hz'.2
    have hA' : AnalyticAt ℝ B ((d*d)^4,z) := hball hy
    exact hA'.comp (f := fun z => ((d*d)^4,z)) (analyticAt_const.prod analyticAt_id)
  exact hdn (hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Icc
    (right_mem_Icc.mpr hpos) (vary hd' hdz) (left_mem_Icc.mpr hpos))

end HPTBW.General
