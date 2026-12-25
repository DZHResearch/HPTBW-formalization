import HPTBW.Depth.DepthSpec

/-! Elimination in the Stokes equation leaves a fixed-point
problem whose nonlinear map depends on depth only through Rop. -/
noncomputable section
namespace HPTBW.Depth
open Filter Topology Paper
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

private theorem parametric_fixed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a : ℝ} {G : Plane × E → E}
    (h : AnalyticAt ℝ G ((a,0),0)) :
    ∃ Y : Plane → E, AnalyticAt ℝ Y (a,0) ∧
      (∀ᶠ v : Plane in 𝓝 (a,0), Y v = v.2 • G (v,Y v)) ∧
      ∀ᶠ p : Plane × E in 𝓝 ((a,0),0), p.2 = p.1.2 • G p → Y p.1 = p.2 := by
  let P := ContinuousLinearMap.fst ℝ Plane E
  let Q := ContinuousLinearMap.snd ℝ Plane E
  let π := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp P
  let A := P.prod (Q - π.smulRight (G ((a,0),0)))
  let B := P.prod (Q + π.smulRight (G ((a,0),0)))
  have h₁ : Function.LeftInverse B A := by
    intro x
    exact Prod.ext rfl (sub_add_cancel x.2 (x.1.2 • G ((a,0),0)))
  have h₂ : Function.RightInverse B A := by
    intro x
    exact Prod.ext rfl (add_sub_cancel_right x.2 (x.1.2 • G ((a,0),0)))
  let L := ContinuousLinearEquiv.equivOfInverse A B h₁ h₂
  let F := fun x : Plane × E => (x.1, x.2 - x.1.2 • G x)
  have ha : AnalyticAt ℝ F ((a,0),0) :=
    (P.analyticAt _).prod ((Q.analyticAt _).sub ((π.analyticAt _).smul h))
  have hD : HasStrictFDerivAt F (L : (Plane × E) →L[ℝ] Plane × E) ((a,0),0) := by
    have hm := (π.hasStrictFDerivAt (x := ((a,0),0))).smul h.hasStrictFDerivAt
    rw [show π ((a,0),0) = 0 from rfl,zero_smul,zero_add] at hm
    exact hasStrictFDerivAt_fst.prodMk (hasStrictFDerivAt_snd.sub hm)
  let J := hD.toOpenPartialHomeomorph F
  have hzero : F ((a,0),0) = ((a,0),0) := by simp [F]
  have hinv : AnalyticAt ℝ J.symm (F ((a,0),0)) := by
    obtain ⟨p,hp⟩ := ha
    have hp1 := hp.hasFDerivAt.unique hD.hasFDerivAt
    apply (J.hasFPowerSeriesAt_symm (i := L) hD.mem_toOpenPartialHomeomorph_source hp _).analyticAt
    exact (continuousMultilinearCurryFin1 ℝ (Plane × E) (Plane × E)).eq_symm_apply.mpr hp1
  rw [hzero] at hinv
  refine ⟨fun v => (J.symm (v,0)).2,(Q.analyticAt _).comp
    (hinv.comp (f := fun v => (v,0)) (analyticAt_id.prod analyticAt_const)),?_,?_⟩
  · have ht : Tendsto (fun v : Plane => (v,(0:E))) (𝓝 (a,0)) (𝓝 ((a,0),0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    have hh : ∀ᶠ x in 𝓝 (((a,0):Plane),(0:E)), F (J.symm x) = x :=
      hzero ▸ hD.eventually_right_inverse
    filter_upwards [ht.eventually hh] with v he
    have hv : (J.symm (v,0)).1 = v := congrArg Prod.fst he
    have hq : (J.symm (v,0)).2 - (J.symm (v,0)).1.2 • G (J.symm (v,0)) = 0 :=
      congrArg Prod.snd he
    rw [hv] at hq
    exact (sub_eq_zero.mp hq).trans (congrArg (fun z => v.2 • G z) (Prod.ext hv rfl))
  have hh : ∀ᶠ x in 𝓝 (((a,0):Plane),(0:E)), J.symm (F x) = x := hD.eventually_left_inverse
  filter_upwards [hh] with x hx he
  rw [show F x = (x.1,0) from Prod.ext rfl (sub_eq_zero.mpr he)] at hx
  exact congrArg Prod.snd hx

private abbrev Input := WOp × Data.Jet W
private def dataR (R : WOp) : Data W := ⟨phi,R,wc,avg1⟩

private theorem analytic_map (p : Input) :
    AnalyticAt ℂ (fun y : Input => (dataR y.1).G y.2) p := by
  have hp : AnalyticAt ℂ (fun y : Input => y.2) p := analyticAt_snd
  have ha : AnalyticAt ℂ (fun y : Input => y.2.1) p :=
    ((ContinuousLinearMap.fst ℂ ℂ (W × W)).analyticAt _).comp hp
  have hb : AnalyticAt ℂ (fun y : Input => y.2.2) p :=
    ((ContinuousLinearMap.snd ℂ ℂ (W × W)).analyticAt _).comp hp
  have hc : AnalyticAt ℂ (fun _ : Input => phi) p := analyticAt_const
  have hu := hc.add (((ContinuousLinearMap.fst ℂ W W).analyticAt _).comp hb)
  have hv := hc.add (((ContinuousLinearMap.snd ℂ W W).analyticAt _).comp hb)
  have half : AnalyticAt ℂ (fun _ : Input => (1/2:ℂ)) p := analyticAt_const
  have prod {F H : Input → W} (hF : AnalyticAt ℂ F p) (hH : AnalyticAt ℂ H p) :
      AnalyticAt ℂ (fun y => wc (F y) (H y)) p :=
    (wc.analyticAt_bilinear _).comp₂ hF hH
  have hl : AnalyticAt ℂ (fun y : Input => (dataR y.1).lhs y.2) p := (prod hu hv).sub (ha.smul hu)
  have hr : AnalyticAt ℂ (fun y : Input => (dataR y.1).rhs y.2) p :=
    (half.smul (prod hv hv)).sub (ha.smul hv)
  have hf : AnalyticAt ℂ (fun y : Input => (dataR y.1).f y.2) p :=
    ((ContinuousLinearMap.id ℂ WOp).analyticAt_bilinear _).comp₂ analyticAt_fst (hl.add hr)
  have hg : AnalyticAt ℂ (fun y : Input => (dataR y.1).g y.2) p := hf.sub hl
  have hs : AnalyticAt ℂ (fun y : Input => (dataR y.1).speed y.2) p := (avg1.analyticAt _).comp
    ((((prod hf hv).add (prod hc hg)).add
      (half.smul ((prod hg hv).add (prod hc hg)))).sub (ha.smul (hf.add hg)))
  exact hs.prod (hf.prod hg)

/-- A jointly analytic representative of all fixed-depth wave germs. -/
theorem joint_fixed_wave {a : ℝ} (hR : AnalyticAt ℝ Rop a) :
    ∃ Y : Plane → Data.Jet W, WaveFamily a Y ∧
      ∀ᶠ v : Plane in 𝓝 (a,0), Y v = (v.2:ℂ) • (profileData v.1).G (Y v) := by
  let G := fun p : Plane × Data.Jet W => (profileData p.1.1).G p.2
  have hG : AnalyticAt ℝ G ((a,0),0) := by
    have hA : AnalyticAt ℝ (fun p : Plane × Data.Jet W => Rop p.1.1) ((a,0),0) :=
      hR.comp_of_eq (f := fun p : Plane × Data.Jet W => p.1.1)
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (f := Prod.fst) analyticAt_fst) rfl
    exact (analytic_map (Rop a,0)).restrictScalars.comp
      (f := fun p : Plane × Data.Jet W => (Rop p.1.1,p.2)) (hA.prod analyticAt_snd)
  obtain ⟨Y,ay,heq,hu⟩ := parametric_fixed hG
  refine ⟨Y,⟨ay,?_⟩,?_⟩
  case refine_2 =>
    filter_upwards [heq] with v hv
    simpa only [Complex.coe_smul] using! hv
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hu
  filter_upwards [Metric.ball_mem_nhds a hr] with b hb'
  intro Z hZ
  have hc : Tendsto (fun e : ℝ => (e:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto (0:ℝ)
  have ht := hZ.1.continuousAt.tendsto.comp hc
  rw [hZ.2.1] at ht
  filter_upwards [hc.eventually hZ.2.2.1, Metric.ball_mem_nhds (0:ℝ) hr,
    ht.eventually (Metric.ball_mem_nhds _ hr)] with e he he' hz
  have hmem : ((b,e),Z e) ∈ Metric.ball (((a,0):Plane),0) r := by
    rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff]
    exact ⟨⟨hb',he'⟩,hz⟩
  apply hb hmem
  simpa only [Complex.coe_smul] using! he

theorem wave_family {a : ℝ} (_ha : 0 < a) (hR : AnalyticAt ℝ Rop a) :
    ∃ Y : Plane → Data.Jet W, WaveFamily a Y := by
  obtain ⟨Y,hY,_⟩ := joint_fixed_wave hR
  exact ⟨Y,hY⟩

end HPTBW.Depth
