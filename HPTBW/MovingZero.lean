import HPTBW.Depth.JointThird
import HPTBW.Depth.DepthRop
import HPTBW.Depth.DepthWave
import HPTBW.Depth.DepthConverse

/-! Exact moving zero on a joint Stokes branch. The factor and zero
statements use (amplitude, depth); the underlying pencil and diagonal
center use (depth, amplitude). -/
noncomputable section
namespace HPTBW.Depth
open Filter Topology Asymptotics Paper
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def atCenter (R : Plane → Plane) (u : Plane) : Params :=
  ((u.2,u.1),R (u.2,u.1))

def coupling (Y : Plane → Data.Jet W) (R : Plane → Plane) (u : Plane) :=
  entry Y 0 (-3) (atCenter R u)

attribute [local irreducible] P3.b3 P3.b5 Five.starA P3.loc pencil entry

theorem moving_zero :
    let a := Five.starA
    0.03 ≤ deriv P3.b3 a ∧ 0 < P3.b5 a ∧
    ∃ (Y : Plane → Data.Jet W) (R : Plane → Plane) (r : ℝ → ℝ) (U : Plane → ℝ),
      WaveFamily a Y ∧
      (∀ᶠ v : Plane in 𝓝 (a,0), Y v = (v.2:ℂ) • (profileData v.1).G (Y v)) ∧
      AnalyticAt ℝ R (a,0) ∧ R (a,0) = 0 ∧
      (∀ᶠ v : Params in 𝓝 ((a,0),0),
        (entry Y 0 0 v = 0 ∧ entry Y (-3) (-3) v = 0) ↔ v.2 = R v.1) ∧
      AllOp.JointThird (coupling Y R) ∧
      AnalyticAt ℝ r 0 ∧ r 0 = a ∧
      (∀ᶠ e in 𝓝 (0:ℝ), r (-e) = r e) ∧
      (∀ᶠ e in 𝓝[≠] (0:ℝ), r e < a) ∧
      (fun e => r e - (a - P3.b5 a / deriv P3.b3 a * e^2)) =O[𝓝 0] (fun e => e^4) ∧
      AnalyticAt ℝ U (0,a) ∧ U (0,a) = deriv P3.b3 a ∧
      (∀ᶠ u in 𝓝 ((0:ℝ),a),
        0 < U u ∧ coupling Y R u = u.1^3 * (u.2-r u.1) * U u ∧
        (coupling Y R u = 0 ↔ u.1 = 0 ∨ u.2 = r u.1)) ∧
      (∀ᶠ w : Params in 𝓝 ((a,0),0), DoubleKernel (pencil Y w) ↔
        w.2 = R w.1 ∧ (w.1.2 = 0 ∨ w.1.1 = r w.1.2)) ∧
      ∀ᶠ e in 𝓝 (0:ℝ), DoubleKernel (pencil Y (atCenter R (e,r e))) := by
  intro a
  have ha := Five.star_pos
  obtain ⟨Y,hY,hw⟩ := joint_fixed_wave (rop_an ha)
  obtain ⟨R,hR,h0,hdiag,hb⟩ := joint_third
    (block_rep ha hY 0 0 (.inl rfl) (.inl rfl))
    (block_rep ha hY (-3) (-3) (.inr rfl) (.inr rfl))
    (block_rep ha hY 0 (-3) (.inl rfl) (.inr rfl))
  change AllOp.JointThird (coupling Y R) at hb
  obtain ⟨r,hr,hr0,hz,hev,hl,⟨U,hU,hU0,hf⟩,hO⟩ := AllOp.critical_drift hb
  refine ⟨P3.cubic_slope,Five.star_fifth,Y,R,r,U,hY,hw,hR,h0,hdiag,hb,hr,hr0,hev,hl,
    hO,hU,hU0,?_,?_,?_⟩
  · filter_upwards [hz,hf] with u hu hh
    exact ⟨hh.1,hh.2,hu⟩
  · have hswap : Tendsto (fun w : Params => (w.1.2,w.1.1)) (𝓝 ((a,0),0)) (𝓝 (0,a)) :=
      (continuousAt_snd.tendsto.comp continuousAt_fst.tendsto).prodMk_nhds
        (continuousAt_fst.tendsto.comp continuousAt_fst.tendsto)
    filter_upwards [kernel_iff ha hY,hdiag,hswap.eventually hz] with w hk hd he
    rw [hk,← and_assoc,hd]
    apply and_congr_right
    intro hc
    have hw : atCenter R (w.1.2,w.1.1) = w := Prod.ext rfl hc.symm
    change entry Y 0 (-3) (atCenter R (w.1.2,w.1.1)) = 0 ↔ _ at he
    rw [hw] at he
    exact he
  have ht : Tendsto r (𝓝 0) (𝓝 a) := by simpa only [hr0] using hr.continuousAt.tendsto
  have ht' := ht.prodMk_nhds (tendsto_id (α:=ℝ) (x:=𝓝 0))
  have hv : Tendsto (fun e => atCenter R (e,r e)) (𝓝 0) (𝓝 ((a,0),0)) :=
    ht'.prodMk_nhds (by simpa only [h0,Function.comp_def,id] using hR.continuousAt.tendsto.comp ht')
  filter_upwards [hv.eventually (double_kernel ha hY),hv.eventually hdiag,
    (tendsto_id.prodMk_nhds ht).eventually hz] with e hk hd he
  exact hk (hd.mpr rfl).1 (hd.mpr rfl).2 (he.mpr (.inr rfl))

end HPTBW.Depth
