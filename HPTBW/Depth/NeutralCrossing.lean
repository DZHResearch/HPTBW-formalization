import HPTBW.Depth.NeutralExpansion
import HPTBW.Depth.NeutralPencil
import HPTBW.MovingZero

/-! Transfer the unperturbed slopes to the joint, recentered determinant.
Only the derivatives at the original collision are taken on a fixed-depth slice. -/
noncomputable section
namespace HPTBW.Depth.Neutral
open Filter Topology Paper AllOp
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
variable {a : ℝ} {Y : Plane → Data.Jet W} {c : ℝ → Params}

def offset (c : ℝ → Params) (p : Plane) := move (c p.1) 0 p.2
def term (Y : Plane → Data.Jet W) (c : ℝ → Params) (k j : ℤ) (u : V) :=
  element Y k j (offset c u.1) u.2
def detAt (Y : Plane → Data.Jet W) (c : ℝ → Params) (u : V) :=
  term Y c 0 0 u * term Y c (-3) (-3) u - term Y c 0 (-3) u * term Y c (-3) 0 u

theorem offset_an (hc : AnalyticAt ℝ c 0) : AnalyticAt ℝ (offset c) 0 := by
  have h : AnalyticAt ℝ (fun p : Plane => c p.1) 0 := hc.comp (f:=Prod.fst) analyticAt_fst
  have hs := analyticAt_snd.comp h
  exact (analyticAt_fst.comp h).prod (((analyticAt_fst.comp hs).add analyticAt_const).prod
    ((analyticAt_snd.comp hs).add analyticAt_snd))

theorem offset_zero (hc0 : c 0 = ((a,0),0)) : offset c 0 = ((a,0),0) := by
  simp [offset,move,hc0]

theorem linearize (ha : 0 < a) (hy : WaveFamily a Y)
    (hc : AnalyticAt ℝ c 0) (hc0 : c 0 = ((a,0),0))
    (k j : ℤ) (hj : j = 0 ∨ j = -3) {f : Field} {b v : ℝ}
    (hf : AnalyticAt ℝ f ((a,0),0))
    (he : ∀ᶠ w in 𝓝 ((a,0),0), complexEntry Y k j w = (f w:ℂ))
    (hz : ∀ᶠ e in 𝓝 (0:ℝ), f (c e) = 0)
    (hd : ∀ t : Plane, fderiv ℝ f ((a,0),0) (0,t) = b * (t.1 - v*t.2)) :
    LinearEntry (term Y c k j) b (-b*v) := by
  have hw := offset_an hc
  have hw0 := offset_zero hc0
  have ht := hw.continuousAt.tendsto
  rw [hw0] at ht
  obtain ⟨L,hl,hl'⟩ := divided ha hy hw hw0 k j hj
  let path := fun u : Plane × ℝ => move (offset c u.1) u.2 0
  have hp : AnalyticAt ℝ path 0 := by
    have h : AnalyticAt ℝ (fun u : Plane × ℝ => offset c u.1) 0 :=
      hw.comp_of_eq (f:=fun u : Plane × ℝ => u.1) analyticAt_fst rfl
    have hs := analyticAt_snd.comp h
    exact (analyticAt_fst.comp h).prod (((analyticAt_fst.comp hs).add analyticAt_snd).prod
      ((analyticAt_snd.comp hs).add analyticAt_const))
  have hp0 : path 0 = ((a,0),0) := by simp [path,hw0,move]
  apply expansion hl (hf.comp_of_eq hp hp0)
  · have ht' : Tendsto (fun u : V => offset c u.1) (𝓝 0) (𝓝 ((a,0),0)) :=
      ht.comp continuousAt_fst.tendsto
    filter_upwards [hl',ht'.eventually he] with u h hu
    simp only [term,h,hu,Function.comp_apply,path,move,add_zero]
  · have hu := hp.continuousAt.tendsto
    rw [hp0] at hu
    filter_upwards [hu.eventually he] with u h
    exact (element_real _ _ _ _ _).trans h
  · simpa [Function.comp_def,path,offset,move] using hz
  · have hi : HasDerivAt (fun x : ℝ => (((a,0),x,0):Params)) (0,1,0) 0 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
    have hh := hf.hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt _ hi
    rw [hd (1,0)] at hh
    simpa [Function.comp_def,path,offset,move,hc0] using! hh
  · have hi : HasDerivAt (fun t : ℝ => (((a,0),0,t):Params)) (0,0,1) 0 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
    have hh := hf.hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt _ hi
    rw [hd (0,1)] at hh
    simpa [Function.comp_def,path,offset,move,hc0] using! hh

attribute [local irreducible] P3.loc pencil entry complexEntry term

theorem two_real (ha : 0 < a) (hy : WaveFamily a Y)
    (hc : AnalyticAt ℝ c 0) (hc0 : c 0 = ((a,0),0))
    (hk : ∀ᶠ e in 𝓝 (0:ℝ), DoubleKernel (pencil Y (c e))) :
    TwoReal (detAt Y c) := by
  have ht := hc.continuousAt.tendsto
  rw [hc0] at ht
  have hz := hk.mp (ht.eventually (kernel_zero ha hy))
  have h := physical_reduction (p:=3) ha (by norm_num)
  dsimp only at h
  rw [third_collision ha] at h
  obtain ⟨_,Z,hZ,l,r,_⟩ := h
  have s := crossing (p:=3) ha (P3.loc_spec ha).1.1 (by norm_num)
    (by simpa using sub_eq_zero.mp (P3.loc_spec ha).2) l r
  have A := block_rep ha hy 0 0 (.inl rfl) (.inl rfl)
  have D := block_rep ha hy (-3) (-3) (.inr rfl) (.inr rfl)
  have B := block_rep ha hy 0 (-3) (.inl rfl) (.inr rfl)
  have da := (diagonal A.1 (A.2.self_of_nhds _ hZ l) s.hA s.A0 s.Az s.Ay).2
  have dd := (diagonal D.1 (D.2.self_of_nhds _ hZ r) s.hD s.D0 s.Dz s.Dy).2
  have db := (diagonal (b:=0) (v:=0) B.1 (B.2.self_of_nhds _ hZ l) s.hC s.C0
    (by simpa using s.Cz) (by rw [Complex.ofReal_zero,mul_zero]; exact s.Cy)).2
  have hB := real_symmetric ha hy 0 (-3) (.inl rfl) (.inr rfl)
  have hb := linearize ha hy hc hc0 0 (-3) (.inr rfl) B.1
    (hB.mono fun _ h => h.1) (hz.mono fun _ h => h.2.2) db
  have hb' := linearize ha hy hc hc0 (-3) 0 (.inl rfl) B.1
    (hB.mono fun _ h => h.2.symm.trans h.1) (hz.mono fun _ h => h.2.2) db
  simp only [neg_zero,zero_mul] at hb hb'
  exact transverse
    (linearize ha hy hc hc0 0 0 (.inl rfl) A.1
      ((real_symmetric ha hy 0 0 (.inl rfl) (.inl rfl)).mono fun _ h => h.1)
      (hz.mono fun _ h => h.1) da)
    (linearize ha hy hc hc0 (-3) (-3) (.inr rfl) D.1
      ((real_symmetric ha hy (-3) (-3) (.inr rfl) (.inr rfl)).mono fun _ h => h.1)
      (hz.mono fun _ h => h.2.1) dd)
    hb hb' s.sign s.split

end HPTBW.Depth.Neutral
