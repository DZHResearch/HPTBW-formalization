import HPTBW.DepthPencil

/-! The inverse of the jointly analytic bordered pencil gives a single
Schur block for all nearby depths. Its germ on each depth slice coincides
with every normalized column from the complex fixed-depth reduction. -/
noncomputable section
namespace HPTBW.Depth
open Filter Topology Paper AllOp
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
variable {a : ℝ} {Y : Plane → Data.Jet W}

private theorem same_pencil {T S : WOp2} {x : ℝ} {Z : Five.YType} {u : RealPt}
    (ht : Eqn a x Z u T) (hs : Eqn a x Z u S) : T = S := by
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext
  · apply unpack_injective
    funext j
    exact (ht v j).1.trans (hs v j).1.symm
  · apply unpack_injective
    funext j
    exact (ht v j).2.trans (hs v j).2.symm

private theorem resonance (ha : 0 < a) :
    wave a (P3.loc a) + wave a (P3.loc a + ((3:ℕ):ℝ)) = ((3:ℕ):ℝ) := by
  simpa using sub_eq_zero.mp (P3.loc_spec ha).2

theorem pencil_unit (ha : 0 < a) (hY : WaveFamily a Y) :
    IsUnit (border 3 (pencil Y ((a,0),0))) := by
  obtain ⟨Z,hZ⟩ := symmetric_germ ha
  obtain ⟨F⟩ := pencil_exists (p:=3) ha (P3.loc_spec ha).1.1 (by norm_num) (resonance ha) hZ
  have h := pencil_eqn (a:=a) (Y:=Y) (Z:=Z) 0 ((hY.2.self_of_nhds Z hZ).self_of_nhds)
  have he := same_pencil h (show Eqn a (P3.loc a) Z (pt 0) (F.T 0) by
    rw [show pt 0 = 0 by simp [pt]]
    simpa only [embed_zero] using F.eqn.self_of_nhds)
  change pencil Y ((a,0),0) = F.T 0 at he
  rw [he]
  exact F.unit

def col (Y : Plane → Data.Jet W) (k : ℤ) (w : Params) :=
  Ring.inverse (border 3 (pencil Y w)) (0,lp.single 1 k (wt k:ℂ))

def raw (Y : Plane → Data.Jet W) (k j : ℤ) (w : Params) :=
  unpack (pencil Y w (col Y k w)).2 j

def complexEntry (Y : Plane → Data.Jet W) (k j : ℤ) (w : Params) :=
  raw Y k j w / (((X w - j:ℝ):ℂ) / (weight j:ℂ))

def entry (Y : Plane → Data.Jet W) (k j : ℤ) (w : Params) :=
  (complexEntry Y k j w).re

theorem complexEntry_an (ha : 0 < a) (hY : WaveFamily a Y)
    (k j : ℤ) (hj : j = 0 ∨ j = -3) : AnalyticAt ℝ (complexEntry Y k j) ((a,0),0) := by
  have hp := pencil_an ha hY
  let o : Params := ((a,0),0)
  let f : W × W := (0,lp.single 1 k (wt k:ℂ))
  let T := fun w => border 3 (pencil Y w)
  have ht : AnalyticAt ℝ T o := border_an hp 3
  have hu : IsUnit (T o) := pencil_unit ha hY
  have hi : AnalyticAt ℝ (fun w => Ring.inverse (T w)) o :=
    (analyticAt_inverse (𝕜:=ℝ) hu.unit).comp (f:=T) ht
  have hv : AnalyticAt ℝ (col Y k) o :=
    ((ContinuousLinearMap.apply ℂ (W × W) f).analyticAt _).restrictScalars.comp hi
  have hr : AnalyticAt ℝ (fun w => (pencil Y w (col Y k w)).2) o :=
    analyticAt_snd.comp (((ContinuousLinearMap.id ℂ WOp2).analyticAt_bilinear _).restrictScalars.comp₂ hp hv)
  let L := lp.evalCLM ℂ (fun _ : ℤ => ℂ) 1 j
  have hraw : AnalyticAt ℝ (raw Y k j) o :=
    ((L.analyticAt _).restrictScalars.comp hr).div_const
  have hq : AnalyticAt ℝ (fun w => (((X w - j:ℝ):ℂ) / (weight j:ℂ))) o :=
    ((Complex.ofRealCLM.analyticAt _).comp ((X_an ha).sub analyticAt_const)).div_const
  have hd : 0 < X o - j := by
    rcases hj with rfl|rfl <;> simp [X,o] <;> linarith [(P3.loc_spec ha).1.1]
  exact hraw.div hq
    (div_ne_zero (Complex.ofReal_ne_zero.mpr hd.ne') (Complex.ofReal_ne_zero.mpr (weight_pos j).ne'))

theorem complexEntry_eq (ha : 0 < a) {Z : Five.YType} (hZ : Germ a Z)
    (hy : ∀ᶠ e in 𝓝 (0:ℝ), Y (a,e) = Z e)
    (k j : ℤ) (hk : k = 0 ∨ k = -3) (c : Col 3 a (P3.loc a) Z k) :
    ∀ᶠ u : ℝ × Plane in 𝓝 0,
      complexEntry Y k j ((a,u.1),u.2) = block c j (u.2.1,u.1,u.2.2) := by
  have hx := (P3.loc_spec ha).1.1
  obtain ⟨F⟩ := pencil_exists (p:=3) ha hx (by norm_num) (resonance ha) hZ
  have hu : ∀ᶠ w : Point in 𝓝 0, IsUnit (border 3 (F.T w)) :=
    (AllOp.border_an F.an 3).continuousAt.eventually (Units.isOpen.eventually_mem F.unit)
  have ht : Tendsto pt (𝓝 0) (𝓝 0) := by
    have h : Continuous pt := by unfold pt; fun_prop
    simpa [pt] using! h.tendsto 0
  have hf : Tendsto Prod.fst (𝓝 (0:ℝ × Plane)) (𝓝 0) := continuousAt_fst
  have hc := unique_column ha hx (by norm_num) (resonance ha) hZ c
  filter_upwards [ht.eventually F.eqn, (embed_lim.comp ht).eventually hu, ht.eventually hc,
    ht.eventually c.eqn, hf.eventually hy] with u he hi hc heq hy
  let w : Params := ((a,u.1),u.2)
  have hp := pencil_eqn (Y:=Y) (Z:=Z) (a:=a) u hy
  have hunit : IsUnit (border 3 (pencil Y w)) := by
    rw [show pencil Y w = F.T (embed (pt u)) from same_pencil hp he]
    exact hi
  have hb : Basis 3 k (pencil Y w) (col Y k w) := by
    apply basis hk
    let T := border 3 (pencil Y w)
    let f : W × W := (0,lp.single 1 k (wt k:ℂ))
    change (T * Ring.inverse T) f = f
    rw [Ring.mul_inverse_cancel _ hunit]
    rfl
  have hv : vector c (embed (pt u)) = col Y k w := by
    apply hc
    intro i
    obtain ⟨h₁,h₂⟩ := hp (col Y k w) i
    change unpack (pencil Y w (col Y k w)).1 i = _ at h₁
    rw [hb.1] at h₁
    refine ⟨h₁.symm.trans (by simp [unpack]),?_⟩
    have h := hb.2 i
    split
    next hm =>
      rw [ite_eq_left hm] at h
      exact h
    next hm =>
      rw [ite_eq_right hm] at h
      exact h₂.symm.trans h
  have hr : raw Y k j w = unpack (c.R (embed (pt u))) j := by
    unfold raw
    rw [← hv]
    exact (hp _ j).2.trans (heq j).2.1.symm
  change raw Y k j w / Q (P3.loc a) (pt u) j = reduced c j (embed (pt u))
  rw [hr,reduced_eq]

theorem block_rep (ha : 0 < a) (hY : WaveFamily a Y)
    (k j : ℤ) (hk : k = 0 ∨ k = -3) (hj : j = 0 ∨ j = -3) :
    BlockFamily a k j (entry Y k j) := by
  refine ⟨(Complex.reCLM.analyticAt _).comp (complexEntry_an ha hY k j hj),?_⟩
  filter_upwards [lt_mem_nhds ha,hY.2] with b hb hy
  intro Z hZ c
  filter_upwards [complexEntry_eq hb hZ (hy Z hZ) k j hk c] with u hu
  exact congrArg Complex.re hu

theorem block_family (ha : 0 < a) (hY : WaveFamily a Y)
    (k j : ℤ) (hk : k = 0 ∨ k = -3) (hj : j = 0 ∨ j = -3) :
    ∃ F, BlockFamily a k j F :=
  ⟨_,block_rep ha hY k j hk hj⟩

theorem border_unit (ha : 0 < a) (hY : WaveFamily a Y) :
    ∀ᶠ w : Params in 𝓝 ((a,0),0), IsUnit (border 3 (pencil Y w)) :=
  (border_an (pencil_an ha hY) 3).continuousAt.eventually
    (Units.isOpen.eventually_mem (pencil_unit ha hY))

end HPTBW.Depth
