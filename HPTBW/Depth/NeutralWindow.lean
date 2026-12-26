import HPTBW.Depth.NeutralCrossing
import HPTBW.Depth.NeutralPhysical

/-! The common neighbourhood contains the double point and controls every
physical periodic Bloch eigenvalue, in an unshifted open window as well. -/
noncomputable section
namespace HPTBW.Depth
open Filter Topology Paper AllOp Neutral
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

/-- Coordinates of the two analytic branches are relative to the moving
center. They parametrize the entire local spectrum as a set. -/
def NeutralPair (Y : Plane → Data.Jet W) (R : Plane → Plane) (r : ℝ → ℝ) : Prop :=
  ∃ l h : Plane → ℝ, AnalyticAt ℝ l 0 ∧ AnalyticAt ℝ h 0 ∧ l 0 = 0 ∧ h 0 = 0 ∧
    (∀ᶠ e in 𝓝 (0:ℝ), l (e,0) = 0) ∧
    (∀ᶠ p in 𝓝 (0:Plane), l p = h p ↔ p.2 = 0) ∧
    ∀ᶠ u in 𝓝 (0:Neutral.V),
      let e := u.1.1
      let m := R (r e,e)
      Mode Y (r e) e (m.2 + u.1.2) ((m.1:ℂ) + u.2) ↔
        u.2 = (l u.1:ℂ) ∨ u.2 = (h u.1:ℂ)

namespace Neutral
variable {a : ℝ} {Y : Plane → Data.Jet W} {R : Plane → Plane} {r : ℝ → ℝ}

private theorem freq_cont (ha : 0 < a) : ContinuousAt Depth.freq ((a,0),0) := by
  have h1 : AnalyticAt ℝ (fun w : Params => w.1.1) ((a,0),0) := analyticAt_fst.comp analyticAt_fst
  have hl : AnalyticAt ℝ (fun w : Params => P3.loc w.1.1) ((a,0),0) :=
    (P3.loc_analytic ha).comp_of_eq h1 rfl
  have hw : AnalyticAt ℝ (fun w : Params => wave w.1.1 (P3.loc w.1.1)) ((a,0),0) :=
    (General.wave_analytic ha (P3.loc_spec ha).1.1).comp_of_eq
      (f:=fun w : Params => (w.1.1,P3.loc w.1.1)) (h1.prod hl) rfl
  exact (((Complex.ofRealCLM.analyticAt _).comp (hl.add hw)).add
    ((Complex.ofRealCLM.analyticAt _).comp (f:=fun w : Params => w.2.1)
      (analyticAt_fst.comp analyticAt_snd))).continuousAt

theorem physical_pair (ha : 0 < a) (hy : WaveFamily a Y)
    (hw : ∀ᶠ v in 𝓝 (a,(0:ℝ)), WaveAt Y v)
    (hR : AnalyticAt ℝ R (a,0)) (hR0 : R (a,0) = 0)
    (hr : AnalyticAt ℝ r 0) (hr0 : r 0 = a)
    (hk : ∀ᶠ e in 𝓝 (0:ℝ), DoubleKernel (pencil Y (atCenter R (e,r e)))) :
    NeutralPair Y R r := by
  let c := fun e => atCenter R (e,r e)
  have av : AnalyticAt ℝ (fun e => (r e,e)) 0 := hr.prod analyticAt_id
  have ac : AnalyticAt ℝ c 0 := av.prod (hR.comp_of_eq av (by simp [hr0]))
  have hc : c 0 = ((a,0),0) := by simp [c,atCenter,hr0,hR0]
  obtain ⟨l,h,al,ah,l0,h0,hzero,hs,he⟩ := two_real ha hy ac hc hk
  refine ⟨l,h,al,ah,l0,h0,hzero,hs,?_⟩
  have aw := offset_an ac
  have h0' := offset_zero hc
  have ht : Tendsto (fun u : V => offset c u.1) (𝓝 0) (𝓝 ((a,0),0)) := by
    have ht := aw.continuousAt.tendsto
    rw [h0'] at ht
    exact ht.comp continuousAt_fst.tendsto
  have hv : Tendsto (fun u : V => (offset c u.1).1) (𝓝 0) (𝓝 (a,0)) :=
    continuousAt_fst.tendsto.comp ht
  have hx : 0 < X ((a,0),0) := by simpa [X] using (P3.loc_spec ha).1.1
  have hn : Depth.freq ((a,0),0) + 0 ≠ 0 := by
    simpa [Depth.freq] using Complex.ofReal_ne_zero.mpr
      (add_pos (P3.loc_spec ha).1.1 (wave_pos ha (P3.loc_spec ha).1.1)).ne'
  have hf : Tendsto (fun u : V => Depth.freq (offset c u.1) + u.2) (𝓝 0)
      (𝓝 (Depth.freq ((a,0),0) + 0)) := ((freq_cont ha).tendsto.comp ht).add continuousAt_snd.tendsto
  filter_upwards [he,hv.eventually hw,(units ha hy aw h0').2,ht.eventually
    ((X_an ha).continuousAt.eventually (lt_mem_nhds hx)),hf.eventually (eventually_ne_nhds hn)]
    with u hu hS hi hX hn'
  have hh := (determinant_iff hS hi hX hn').symm.trans hu
  simpa only [offset,move,c,atCenter,add_zero] using hh

theorem window (hw : ∀ᶠ e in 𝓝 (0:ℝ), WaveAt Y (r e,e))
    (ht : Tendsto (fun e => R (r e,e)) (𝓝 0) (𝓝 0)) (hp : NeutralPair Y R r) :
    NeutralWindow Y r := by
  obtain ⟨l,h,_,_,_,_,hl,_,he⟩ := hp
  let m := fun e => R (r e,e)
  have ht1 : Tendsto (fun e => ((m e).1:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using! (Complex.continuous_ofReal.tendsto _).comp
      ((continuousAt_fst (p:=(0:Plane))).tendsto.comp ht)
  have ht2 : Tendsto (fun e => (m e).2) (𝓝 0) (𝓝 0) := continuousAt_snd.tendsto.comp ht
  have ht0 : Tendsto (fun e => ((e,(0:ℝ)),(0:ℂ))) (𝓝 0) (𝓝 (0:V)) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds
  have hhit : ∀ᶠ e in 𝓝 (0:ℝ), Mode Y (r e) e (m e).2 (m e).1 := by
    filter_upwards [ht0.eventually he,hl] with e h' hh
    simp only [add_zero] at h'
    exact h'.mpr (.inl (by simp [hh]))
  have ha : Tendsto (fun u : V => u.1.1) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.tendsto.comp continuousAt_fst.tendsto
  have hb : Tendsto (fun u : V => u.1.2) (𝓝 0) (𝓝 0) :=
    continuousAt_snd.tendsto.comp continuousAt_fst.tendsto
  have hz : Tendsto (fun u : V => u.2) (𝓝 0) (𝓝 0) := continuousAt_snd
  let shift := fun u : V => ((u.1.1,u.1.2 - (m u.1.1).2),u.2 - (m u.1.1).1)
  have hshift : Tendsto shift (𝓝 0) (𝓝 0) := by
    simpa only [sub_zero] using! (ha.prodMk_nhds (hb.sub (ht2.comp ha))).prodMk_nhds
      (hz.sub (ht1.comp ha))
  have bound : ∀ᶠ u in 𝓝 (0:V), Mode Y (r u.1.1) u.1.1 u.1.2 u.2 → u.2.im = 0 := by
    filter_upwards [hshift.eventually he] with u hu hmode
    simp only [shift,m,← add_sub_assoc,add_sub_cancel_left] at hu
    rcases hu.mp hmode with h'|h' <;> simpa using congrArg Complex.im h'
  obtain ⟨d,hd,hb'⟩ := Metric.mem_nhds_iff.mp bound
  refine ⟨d,d,hd,hd,?_⟩
  filter_upwards [hw,hhit,Metric.ball_mem_nhds (0:ℝ) hd,
    ht1.eventually (Metric.ball_mem_nhds _ hd),ht2.eventually (Metric.ball_mem_nhds _ hd)]
    with e hw' hhit' he' hw1 hw2
  obtain ⟨hα,hc,_,hS⟩ := hw'
  refine ⟨hα,hc,(Physical.steady_iff hα (Physical.matches_decode hS)).mpr hS,?_⟩
  ext v
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨y,hy,z,hz,_,hmode,rfl⟩
    have hu : ((e,y),z) ∈ Metric.ball (0:V) d := by
      rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff]
      exact ⟨⟨he',by simpa using hy⟩,by simpa using hz⟩
    have him : z.im = 0 := hb' hu hmode
    rw [frequency_re,him,mul_zero]
  · rintro rfl
    rw [dist_zero_right] at hw1 hw2
    exact ⟨(m e).2,by simpa [Real.norm_eq_abs] using hw2,((m e).1:ℂ),hw1,in_zone _,
      hhit',by rw [frequency_re,Complex.ofReal_im,mul_zero]⟩

end Neutral
end HPTBW.Depth
