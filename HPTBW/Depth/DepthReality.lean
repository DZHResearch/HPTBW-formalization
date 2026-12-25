import HPTBW.Depth.DepthBlocks
import HPTBW.Depth.DepthKernel

/-! The fixed-depth identities extend to a common neighbourhood by
real analytic continuation in the remaining three parameters. This
allows depth to vary with amplitude in the exact bordered system. -/
noncomputable section
namespace HPTBW.Depth
open Filter Topology Paper AllOp
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {a : ℝ} {Y : Plane → Data.Jet W}

private theorem joint {F G : Params → ℂ} (hf : AnalyticAt ℝ F ((a,0),0))
    (hg : AnalyticAt ℝ G ((a,0),0))
    (he : ∀ᶠ b in 𝓝 a, ∀ᶠ u : ℝ × Plane in 𝓝 0,
      F ((b,u.1),u.2) = G ((b,u.1),u.2)) :
    ∀ᶠ w : Params in 𝓝 ((a,0),0), F w = G w := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp
    (hf.eventually_analyticAt.and hg.eventually_analyticAt)
  have h1 : Tendsto (fun w : Params => w.1.1) (𝓝 ((a,0),0)) (𝓝 a) :=
    continuousAt_fst.tendsto.comp continuousAt_fst.tendsto
  filter_upwards [Metric.ball_mem_nhds ((a,0),0) hr,h1.eventually he] with w hw he
  rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff] at hw
  let I := Metric.ball (0:ℝ × Plane) r
  let f := fun u : ℝ × Plane => ((w.1.1,u.1),u.2)
  have hm (u : ℝ × Plane) (hu : u ∈ I) : f u ∈ Metric.ball ((a,0),0) r := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at hu
    rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff]
    exact ⟨⟨hw.1.1,hu.1⟩,hu.2⟩
  have ha (u : ℝ × Plane) : AnalyticAt ℝ f u :=
    (analyticAt_const.prod analyticAt_fst).prod analyticAt_snd
  have hF : AnalyticOnNhd ℝ (F ∘ f) I := fun u hu => (h (hm u hu)).1.comp (ha u)
  have hG : AnalyticOnNhd ℝ (G ∘ f) I := fun u hu => (h (hm u hu)).2.comp (ha u)
  have h0 : (0:ℝ × Plane) ∈ I := Metric.mem_ball_self hr
  have hu : (w.1.2,w.2) ∈ I := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hw.1.2,hw.2⟩
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_ball _ _).isPreconnected h0 he hu

theorem real_symmetric (ha : 0 < a) (hY : WaveFamily a Y)
    (k j : ℤ) (hk : k = 0 ∨ k = -3) (hj : j = 0 ∨ j = -3) :
    ∀ᶠ w : Params in 𝓝 ((a,0),0),
      complexEntry Y k j w = (entry Y k j w : ℂ) ∧
      complexEntry Y k j w = complexEntry Y j k w := by
  have he : ∀ᶠ b in 𝓝 a, ∀ᶠ u : ℝ × Plane in 𝓝 0,
      let w := ((b,u.1),u.2)
      complexEntry Y k j w = (entry Y k j w : ℂ) ∧
      complexEntry Y k j w = complexEntry Y j k w := by
    filter_upwards [lt_mem_nhds ha,hY.2] with b hb hy
    obtain ⟨Z,hZ⟩ := symmetric_germ hb
    have hx := (P3.loc_spec hb).1.1
    have hr : wave b (P3.loc b) + wave b (P3.loc b + ((3:ℕ):ℝ)) = ((3:ℕ):ℝ) := by
      simpa using sub_eq_zero.mp (P3.loc_spec hb).2
    obtain ⟨T⟩ := pencil_exists (p:=3) hb hx (by norm_num) hr hZ
    obtain ⟨l,_⟩ := column T k hk
    obtain ⟨r,_⟩ := column T j hj
    have ht : Tendsto (fun u : ℝ × Plane => (u.2.1,u.1,u.2.2)) (𝓝 0) (𝓝 (0:Real3)) :=
      (continuousAt_fst.tendsto.comp continuousAt_snd.tendsto).prodMk_nhds
        (continuousAt_fst.tendsto.prodMk_nhds (continuousAt_snd.tendsto.comp continuousAt_snd.tendsto))
    filter_upwards [complexEntry_eq hb hZ (hy Z hZ) k j hk l,
      complexEntry_eq hb hZ (hy Z hZ) j k hj r,
      ht.eventually (real_reduced hb hx hZ l r hk hj),
      (realPoint_lim.comp ht).eventually (symmetry hb hx hZ l r hk hj)] with u hl hr hc hs
    dsimp only [entry]
    rw [hl,hr]
    exact ⟨(Complex.conj_eq_iff_re.mp hc).symm,hs⟩
  have h := complexEntry_an ha hY k j hj
  have h' : AnalyticAt ℝ (fun w => (entry Y k j w : ℂ)) ((a,0),0) :=
    (Complex.ofRealCLM.analyticAt _).comp (block_rep ha hY k j hk hj).1
  exact (joint h h' (he.mono fun _ h => h.mono fun _ e => e.1)).and
    (joint h (complexEntry_an ha hY j k hk) (he.mono fun _ h => h.mono fun _ e => e.2))

theorem double_kernel (ha : 0 < a) (hY : WaveFamily a Y) :
    ∀ᶠ w : Params in 𝓝 ((a,0),0),
      entry Y 0 0 w = 0 → entry Y (-3) (-3) w = 0 → entry Y 0 (-3) w = 0 →
        DoubleKernel (pencil Y w) := by
  have hx : 0 < X ((a,0),0) := by simpa [X] using (P3.loc_spec ha).1.1
  filter_upwards [border_unit ha hY,(X_an ha).continuousAt.eventually (lt_mem_nhds hx),
    real_symmetric ha hY 0 0 (.inl rfl) (.inl rfl),
    real_symmetric ha hY (-3) (-3) (.inr rfl) (.inr rfl),
    real_symmetric ha hY 0 (-3) (.inl rfl) (.inr rfl)] with w h hw h0 h3 hB e0 e3 eB
  have hb (k : ℤ) (hk : k = 0 ∨ k = -3) : Basis 3 k (pencil Y w) (col Y k w) := by
    apply basis hk
    let T := border 3 (pencil Y w)
    let f : W × W := (0,lp.single 1 k (wt k:ℂ))
    change (T * Ring.inverse T) f = f
    rw [Ring.mul_inverse_cancel _ h]
    rfl
  have hz (k j : ℤ) (hj : j = 0 ∨ j = -3) (he : complexEntry Y k j w = 0) :
      raw Y k j w = 0 := by
    have hp : 0 < X w - j := by
      rcases hj with rfl|rfl <;> push_cast <;> linarith
    exact (div_eq_zero_iff.mp he).resolve_right
      (div_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne') (Complex.ofReal_ne_zero.mpr (weight_pos j).ne'))
  have hzB : complexEntry Y 0 (-3) w = 0 := by rw [hB.1,eB,Complex.ofReal_zero]
  exact double_of_basis h (hb 0 (.inl rfl)) (hb (-3) (.inr rfl))
    (hz 0 0 (.inl rfl) (by rw [h0.1,e0,Complex.ofReal_zero]))
    (hz 0 (-3) (.inr rfl) hzB)
    (hz (-3) 0 (.inl rfl) (hB.2.symm.trans hzB))
    (hz (-3) (-3) (.inr rfl) (by rw [h3.1,e3,Complex.ofReal_zero]))

end HPTBW.Depth
