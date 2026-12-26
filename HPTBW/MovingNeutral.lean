import HPTBW.Depth.NeutralWindow

/-! Local spectral neutrality on the analytic critical-depth curve.
The same witnesses give the critical drift, the double kernel, both
physical branches and a fixed open window with growth set {0}. -/
noncomputable section
namespace HPTBW.Depth
open Filter Topology Asymptotics Paper
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
attribute [local irreducible] P3.b3 P3.b5 Five.starA P3.loc pencil entry

theorem moving_neutral :
    let a := Five.starA
    ∃ (Y : Plane → Data.Jet W) (R : Plane → Plane) (r : ℝ → ℝ),
      WaveFamily a Y ∧
      (∀ᶠ v : Plane in 𝓝 (a,0), Y v = (v.2:ℂ) • (profileData v.1).G (Y v)) ∧
      AnalyticAt ℝ R (a,0) ∧ R (a,0) = 0 ∧
      AnalyticAt ℝ r 0 ∧ r 0 = a ∧
      (∀ᶠ e in 𝓝 (0:ℝ), r (-e) = r e) ∧
      (∀ᶠ e in 𝓝[≠] (0:ℝ), r e < a) ∧
      (fun e => r e - (a - P3.b5 a / deriv P3.b3 a * e^2)) =O[𝓝 0] (fun e => e^4) ∧
      (∀ᶠ w : Params in 𝓝 ((a,0),0), DoubleKernel (pencil Y w) ↔
        w.2 = R w.1 ∧ (w.1.2 = 0 ∨ w.1.1 = r w.1.2)) ∧
      (∀ᶠ e in 𝓝 (0:ℝ), DoubleKernel (pencil Y (atCenter R (e,r e)))) ∧
      NeutralPair Y R r ∧ NeutralWindow Y r := by
  intro a
  obtain ⟨_,_,Y,R,r,U,hY,hw,hR,h0,_,_,hr,hr0,hev,hl,hO,_,_,_,hk,hc⟩ := moving_zero
  have hs := Neutral.wave_at Five.star_pos hY hw
  have hp := Neutral.physical_pair Five.star_pos hY hs hR h0 hr hr0 hc
  have ht : Tendsto r (𝓝 0) (𝓝 a) := by simpa only [hr0] using hr.continuousAt.tendsto
  have hv : Tendsto (fun e => (r e,e)) (𝓝 0) (𝓝 (a,0)) := ht.prodMk_nhds tendsto_id
  have hm : Tendsto (fun e => R (r e,e)) (𝓝 0) (𝓝 0) := by
    simpa only [h0,Function.comp_def] using hR.continuousAt.tendsto.comp hv
  exact ⟨Y,R,r,hY,hw,hR,h0,hr,hr0,hev,hl,hO,hk,hc,hp,Neutral.window (hv.eventually hs) hm hp⟩

end HPTBW.Depth
