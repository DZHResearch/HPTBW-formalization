import HPTBW.Depth.DepthCenter
import HPTBW.Depth.CriticalDrift

noncomputable section
namespace HPTBW.Depth
open Filter Topology AllOp Paper
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem center_map {a : ℝ} (ha : 0 < a) {A D : Field}
    (hA : BlockFamily a 0 0 A) (hD : BlockFamily a (-3) (-3) D) :
    ∃ R : Plane → Plane, AnalyticAt ℝ R (a,0) ∧ R (a,0) = 0 ∧
      ∀ᶠ v : Params in 𝓝 ((a,0),0), (A v = 0 ∧ D v = 0) ↔ v.2 = R v.1 := by
  have h := physical_reduction (p:=3) ha (by norm_num)
  dsimp only at h
  rw [third_collision ha] at h
  obtain ⟨_,Y,hY,l,r,_⟩ := h
  have s := crossing (p:=3) ha (P3.loc_spec ha).1.1 (by norm_num)
    (by simpa using sub_eq_zero.mp (P3.loc_spec ha).2) l r
  obtain ⟨ha0,h₁⟩ := diagonal hA.1 (hA.2.self_of_nhds _ hY l) s.hA s.A0 s.Az s.Ay
  obtain ⟨hd0,h₂⟩ := diagonal hD.1 (hD.2.self_of_nhds _ hY r) s.hD s.D0 s.Dz s.Dy
  apply invert_pair hA.1 hD.1 ha0 hd0
  intro t ht hu
  rw [h₁] at ht
  rw [h₂] at hu
  obtain ⟨hn,hn'⟩ := mul_ne_zero_iff.mp s.sign.ne
  have hl := sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hn)
  have hr := sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left hn')
  have hy := of_not_not (a:=t.2 = 0) fun hne => s.split (mul_right_cancel₀ hne (hl.symm.trans hr))
  exact Prod.ext (by rw [hl,hy,mul_zero]; rfl) hy

theorem joint_third {A D B : Field}
    (hA : BlockFamily Five.starA 0 0 A) (hD : BlockFamily Five.starA (-3) (-3) D)
    (hB : BlockFamily Five.starA 0 (-3) B) :
    ∃ R : Plane → Plane, AnalyticAt ℝ R (Five.starA,0) ∧ R (Five.starA,0) = 0 ∧
      (∀ᶠ v : Params in 𝓝 ((Five.starA,0),0), (A v = 0 ∧ D v = 0) ↔ v.2 = R v.1) ∧
      JointThird (fun u => B ((u.2,u.1),R (u.2,u.1))) := by
  obtain ⟨R,hR,h0,he⟩ := center_map Five.star_pos hA hD
  refine ⟨R,hR,h0,he,?_⟩
  have hs : AnalyticAt ℝ (fun u : Plane => (u.2,u.1)) (0,Five.starA) :=
    analyticAt_snd.prod analyticAt_fst
  refine ⟨hB.1.comp_of_eq (f:=fun u : Plane => ((u.2,u.1),R (u.2,u.1)))
    (hs.prod (hR.comp (f:=fun u : Plane => (u.2,u.1)) hs)) (by simp [h0]),?_⟩
  have ht : Tendsto (fun u : ℝ × ℝ × Plane => ((u.1,u.2.1),u.2.2))
      (𝓝 (Five.starA,0,0)) (𝓝 ((Five.starA,0),0)) :=
    (continuousAt_fst.tendsto.prodMk_nhds
      (continuousAt_fst.tendsto.comp continuousAt_snd.tendsto)).prodMk_nhds
        (continuousAt_snd.tendsto.comp continuousAt_snd.tendsto)
  have hh := ht.eventually he
  rw [nhds_prod_eq] at hh
  filter_upwards [hh.curry,hA.2,hD.2,hB.2,lt_mem_nhds Five.star_pos] with b h hA' hD' hB' hb
  have hr := physical_reduction (p:=3) hb (by norm_num)
  dsimp only at hr
  rw [third_collision hb] at hr
  obtain ⟨_,Y,hY,l,r,_⟩ := hr
  have hx := (P3.loc_spec hb).1.1
  have s := crossing (p:=3) hb hx (by norm_num)
    (by simpa using sub_eq_zero.mp (P3.loc_spec hb).2) l r
  have hL := block_real hb hx hY l l (.inl rfl) (.inl rfl)
  have hR := block_real hb hx hY r r (.inr rfl) (.inr rfl)
  obtain ⟨z,y,hj,_⟩ := s.recenter hL hR (block_real hb hx hY l r (.inl rfl) (.inr rfl))
  refine ⟨Y,hY,l,r,z,y,hj,?_⟩
  let g := fun e : ℝ => (e,(z e).re,(y e).re)
  have hg : Tendsto g (𝓝 0) (𝓝 0) := by
    have hz := (Arc.real_an hj.az).continuousAt.tendsto
    have hy := (Arc.real_an hj.ay).continuousAt.tendsto
    rw [show Arc.realPart z 0 = 0 by simp [Arc.realPart,hj.z0]] at hz
    rw [show Arc.realPart y 0 = 0 by simp [Arc.realPart,hj.y0]] at hy
    exact tendsto_id.prodMk_nhds (hz.prodMk_nhds hy)
  have hi : Tendsto (fun e : ℝ => (e:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto (0:ℝ)
  filter_upwards [hg.eventually h,hg.eventually (hA' Y hY l),hg.eventually (hD' Y hY r),
    hg.eventually (hB' Y hY l),hj.real hL hR,hi.eventually hj.eqn] with e hu h1 h2 h3 hre hj'
  have hz := Complex.conj_eq_iff_re.mp hre.1
  have hy := Complex.conj_eq_iff_re.mp hre.2
  have hD0 : block r (-3) (z e,e,y e) = 0 := hj'.2
  simp only [g,hz,hy,hj'.1,hD0,Complex.zero_re] at h1 h2 h3
  have hc : ((z e).re,(y e).re) = R (b,e) := hu.mp ⟨h1,h2⟩
  change B ((b,e),R (b,e)) = betaAt l z y e
  rw [← hc,h3]
  simp [betaAt,Center.beta,Center.shift,Center.offset]

end HPTBW.Depth
