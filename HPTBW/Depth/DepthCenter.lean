import HPTBW.Depth.DepthSpec
import HPTBW.QuinticLaw

/-! Simultaneous real analytic inversion of both diagonal equations
with both depth and amplitude free. -/
noncomputable section
namespace HPTBW.Depth
open Filter Topology AllOp Paper
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

theorem invert_pair {u : Plane} {A D : Field}
    (ha : AnalyticAt ℝ A (u,0)) (hd : AnalyticAt ℝ D (u,0))
    (ha0 : A (u,0) = 0) (hd0 : D (u,0) = 0)
    (hker : ∀ t : Plane, fderiv ℝ A (u,0) (0,t) = 0 →
      fderiv ℝ D (u,0) (0,t) = 0 → t = 0) :
    ∃ R : Plane → Plane, AnalyticAt ℝ R u ∧ R u = 0 ∧
      ∀ᶠ v : Params in 𝓝 (u,0), (A v = 0 ∧ D v = 0) ↔ v.2 = R v.1 := by
  let F : Params → Params := fun v => (v.1,A v,D v)
  let L := (ContinuousLinearMap.fst ℝ Plane Plane).prod
    ((fderiv ℝ A (u,0)).prod (fderiv ℝ D (u,0)))
  have hi : Function.Injective L.toLinearMap := by
    intro v w h
    have he : L (v-w) = 0 := by rw [map_sub,sub_eq_zero]; exact h
    have h1 : (v-w).1 = 0 := congrArg Prod.fst he
    have h2 : v-w = (0,(v-w).2) := Prod.ext h1 rfl
    rw [h2] at he
    exact sub_eq_zero.mp (Prod.ext h1 (hker _ (congrArg Prod.fst (congrArg Prod.snd he))
      (congrArg Prod.snd (congrArg Prod.snd he))))
  let B := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have hf : HasStrictFDerivAt F (B : Params →L[ℝ] Params) (u,0) :=
    hasStrictFDerivAt_fst.prodMk (ha.hasStrictFDerivAt.prodMk hd.hasStrictFDerivAt)
  have hf0 : F (u,0) = (u,0) := Prod.ext rfl (Prod.ext ha0 hd0)
  let J := hf.toOpenPartialHomeomorph F
  have hF : AnalyticAt ℝ F (u,0) := analyticAt_fst.prod (ha.prod hd)
  have hinv : AnalyticAt ℝ J.symm (F (u,0)) := by
    obtain ⟨s,hs⟩ := hF
    have hp := hs.hasFDerivAt.unique hf.hasFDerivAt
    apply (J.hasFPowerSeriesAt_symm (i := B) hf.mem_toOpenPartialHomeomorph_source hs _).analyticAt
    exact (continuousMultilinearCurryFin1 ℝ Params Params).eq_symm_apply.mpr hp
  rw [hf0] at hinv
  let R := fun v : Plane => (J.symm (v,0)).2
  have hj : J.symm (u,0) = (u,0) := by
    have hh' : J.symm (F (u,0)) = (u,0) := hf.localInverse_apply_image
    rwa [hf0] at hh'
  have hh : AnalyticAt ℝ (fun v : Plane => J.symm (v,0)) u :=
    hinv.comp (f:=fun v => (v,0)) (analyticAt_id.prod analyticAt_const)
  refine ⟨R,analyticAt_snd.comp hh,congrArg Prod.snd hj,?_⟩
  have hl : ∀ᶠ v in 𝓝 ((u,0):Params), J.symm (F v) = v := hf.eventually_left_inverse
  have hr : ∀ᶠ v in 𝓝 ((u,0):Params), F (J.symm v) = v := hf0 ▸ hf.eventually_right_inverse
  have ht : Tendsto (fun v : Params => (v.1,(0:Plane))) (𝓝 (u,0)) (𝓝 (u,0)) :=
    continuousAt_fst.tendsto.prodMk_nhds tendsto_const_nhds
  filter_upwards [hl,ht.eventually hr] with v hv hw
  constructor
  · rintro ⟨h1,h2⟩
    rw [show F v = (v.1,0) from Prod.ext rfl (Prod.ext h1 h2)] at hv
    exact congrArg Prod.snd hv.symm
  · intro he
    have h1 : (J.symm (v.1,0)).1 = v.1 := by
      have h := congrArg Prod.fst hw
      exact h
    have h2 : J.symm (v.1,0) = v := Prod.ext h1 he.symm
    rw [h2] at hw
    exact ⟨congrArg Prod.fst (congrArg Prod.snd hw),congrArg Prod.snd (congrArg Prod.snd hw)⟩

theorem diagonal {a : ℝ} {A : Field} {f : Center.Entry} {b v : ℝ}
    (ha : AnalyticAt ℝ A ((a,0),0))
    (he : ∀ᶠ u : ℝ × Plane in 𝓝 0,
      A ((a,u.1),u.2) = (f (u.2.1,u.1,u.2.2)).re)
    (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0)
    (hz : Morse.dz f 0 = b) (hy : Center.dy f = -Morse.dz f 0 * v) :
    A ((a,0),0) = 0 ∧ ∀ t : Plane,
      fderiv ℝ A ((a,0),0) (0,t) = b * (t.1 - v*t.2) := by
  refine ⟨?_,?_⟩
  · have hh : A ((a,0),0) = (f (0,0,0)).re := by simpa using he.self_of_nhds
    change A ((a,0),0) = (f 0).re at hh
    simpa [h0] using hh
  let L := fderiv ℝ A ((a,0),0)
  have h₁ : L (0,1,0) = b := by
    have ht : HasDerivAt (fun z : ℝ => (((a,0),(z,0)):Params)) (0,1,0) 0 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
    have hd : HasDerivAt (fun z : ℂ => f (z,0)) (b:ℂ) ((0:ℝ):ℂ) := by
      rw [Complex.ofReal_zero,← hz]
      exact Morse.dz_slice (p:=0) (z:=0) hf
    have hq : Tendsto (fun z : ℝ => ((0,z,0):ℝ × Plane)) (𝓝 0) (𝓝 0) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
    apply (ha.hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt _ ht).unique
    apply (show HasDerivAt (fun z : ℝ => (f (z,0)).re) b 0 from hd.real_of_complex).congr_of_eventuallyEq
    filter_upwards [hq.eventually he] with z h
    simpa [show (0:Morse.P) = (0,0) from rfl] using h
  have h₂ : L (0,0,1) = -b*v := by
    have ht : HasDerivAt (fun z : ℝ => (((a,0),(0,z)):Params)) (0,0,1) 0 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
    have hd : HasDerivAt (fun z : ℂ => f (0,0,z)) ((-b*v:ℝ):ℂ) ((0:ℝ):ℂ) := by
      rw [Complex.ofReal_zero,Complex.ofReal_mul,Complex.ofReal_neg,← hz,← hy]
      exact Center.Joint.slice_y hf
    have hq : Tendsto (fun z : ℝ => ((0,0,z):ℝ × Plane)) (𝓝 0) (𝓝 0) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
    apply (ha.hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt _ ht).unique
    apply (show HasDerivAt (fun z : ℝ => (f (0,0,z)).re) (-b*v) 0 from
      hd.real_of_complex).congr_of_eventuallyEq
    filter_upwards [hq.eventually he] with z h
    simpa using h
  intro t
  change L (0,t) = _
  rw [show ((0,t):Params) = t.1 • ((0,1,0):Params) + t.2 • ((0,0,1):Params) by simp,
    map_add,map_smul,map_smul,h₁,h₂,smul_eq_mul,smul_eq_mul]
  ring

end HPTBW.Depth
