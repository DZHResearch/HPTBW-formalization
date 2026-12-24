import HPTBW.Instability.Isola.P2Edges
import HPTBW.Instability.Isola.P2Limits

/-!
# Assembly of the local two-mode spectral island

See `assemble`.
-/
noncomputable section
open Filter Topology Set
namespace HPTBW.Island
open Physical

theorem assemble {ν L D B C α x r : ℝ} {h d : Field2} {S : Physical.Family}
    (s : Shape ν L D B C h d) (hC : Paper.scale α * C = Paper.growth α x) (hr : 0 < r)
    (hs : ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (ν-2*L) (ν+2*L),
      Paper.Zone (-x+t*e^2) ∧ ∀ z : ℂ,
      (Physical.Eigen α (S.c e) (S.η e) (S.u e) (-x+t*e^2) (localPoint α x e z) ∧
       ‖(e:ℂ)^2*z‖ < r) ↔ (z - (h (e,t):ℂ))^2 = -(d (e,t):ℂ)) :
    Isola α x S := by
  obtain ⟨a,b,he⟩ := s.edges
  have hl := s.len
  have hab (e : ℝ) (q : Edges ν L (sectionAt d e) (a e) (b e)) :
      Icc (a e) (b e) ⊆ Icc (ν-2*L) (ν+2*L) :=
    Icc_subset_Icc q.1.le q.2.2.2.1.le
  refine ⟨ν,L,D,B,C,r,a,b,sectionAt h,sectionAt d,hl,s.height,s.width,hC,hr,?_,?_,?_,?_,?_⟩
  · apply s.edge_limit (u := ν-2*L) (v := ν)
    · intro t ht ht'
      exact (s.zeros t ht').resolve_right (by linarith [ht.2])
    filter_upwards [he] with e q
    exact ⟨⟨q.1.le,q.2.1.le⟩,(q.2.2.2.2 _ (hab e q
      (left_mem_Icc.mpr (q.2.1.trans q.2.2.1).le))).2.mpr (.inl rfl)⟩
  · apply s.edge_limit (u := ν) (v := ν+2*L)
    · intro t ht ht'
      exact (s.zeros t ht').resolve_left (by linarith [ht.1])
    filter_upwards [he] with e q
    exact ⟨⟨q.2.2.1.le,q.2.2.2.1.le⟩,(q.2.2.2.2 _ (hab e q
      (right_mem_Icc.mpr (q.2.1.trans q.2.2.1).le))).2.mpr (.inr rfl)⟩
  · intro η hη
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [uniform (a := ν-2*L) (b := ν+2*L) s.ah hη,
      uniform (a := ν-2*L) (b := ν+2*L) s.ad hη] with e u v t ht
    rw [← s.h0,← s.d0]
    exact ⟨u t ht,v t ht⟩
  · have hc := slice_cont (a := ν-2*L) (b := ν+2*L) s.ah
    have hd := slice_cont (a := ν-2*L) (b := ν+2*L) s.ad
    filter_upwards [hs,(he.and (hc.and (hd.and s.order))).filter_mono nhdsWithin_le_nhds]
      with e k q
    obtain ⟨q,c,g,o⟩ := q
    refine ⟨q.1,q.2.1,q.2.2.1,q.2.2.2.1,c,o,g,fun t ht =>
      ⟨(k t ht).1,(q.2.2.2.2 t ht).1,(q.2.2.2.2 t ht).2,(k t ht).2⟩,?_⟩
    exact isCompact_Icc.exists_isMaxOn ⟨ν,q.2.1.le,q.2.2.1.le⟩ (g.mono (hab e q))
  · intro η hη
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [he,s.peak (Paper.scale α) η hη] with e q hp m hm hmax
    rw [← hC]
    exact hp m (hab e q hm) (hmax ν ⟨q.2.1.le,q.2.2.1.le⟩)
end HPTBW.Island
