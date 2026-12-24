import HPTBW.Analyticity.Floquet.A2Geometry
import HPTBW.Analyticity.Floquet.A2Paths

/-!
# A2 · Analytic Floquet paths for the second collision

Track the two endpoints and the point of peak growth separately.
The path family then covers the intervening unstable interval.
Analytic selection of normalized eigenpairs is a separate question (A1).
-/

/-! Analytic Floquet parametrization for the physical p = 2 isola.
Use the same local uniqueness argument as P2 to transfer the spectrum
simultaneously for all Floquet exponents and eigenvalues. -/
noncomputable section
open Filter Topology Set
namespace HPTBW.Physical

private theorem spectrum_transfer {α : ℝ} {Y : ℂ → Data.Jet W} (ha : 0 < α)
    (hy : Paper.Germ α Y) {S : Family} (hs : Stokes α S) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ μ z, Eigen α (S.c e) (S.η e) (S.u e) μ z ↔
      Paper.Eigen α (Paper.stokes α Y) e μ z := by
  obtain ⟨A,hA,hm⟩ := (branch_equivalence ha S).mp hs
  filter_upwards [Paper.local_unique ha hA (hy.branch ha),
    hm.filter_mono nhdsWithin_le_nhds] with e h m μ z
  rw [spectrum_iff ha m]
  have heq : Paper.linearized α A e μ = Paper.linearized α (Paper.stokes α Y) e μ := by
    funext v j
    simp only [Paper.linearized,h.1,h.2.1,h.2.2]
  simp only [Paper.Eigen,heq]

open Island in
/-- Realize (30) on the entire local unstable band, its edges and its peak. -/
theorem a2 : A2 := by
  intro α ha
  obtain ⟨x,hx,hx',hr,_,_,_⟩ := resonance ha
  obtain ⟨y,hy,_,he,_,_,hn,_,hp⟩ := physical_signs ha
  have hxy := resonance_unique ha hx hy hr he
  subst y
  obtain ⟨Y,hY⟩ := symmetric_germ ha
  change Paper.Germ α Y at hY
  obtain ⟨A,a,d,r,H⟩ := Island.reduce ha hx hx' hr hY
  have s := Island.shape ha hx hp H.hol H.base
  let ν := Paper.drift α x a d
  let k := ((-1+deriv (wave α) (x+2))-(-1-deriv (wave α) x))/2
  let L := Real.sqrt (-(physicalN α x * physicalM α x))/k
  have ht := tube (a := ν-2*L) (b := ν+2*L) (P := fun p => p.1 ≠ 0 →
    Paper.Zone (-x+p.2*p.1^2) ∧ ∀ z, EP α x (Paper.stokes α Y) r p z ↔
      (z-(middle A p:ℂ))^2 = -(gap A p:ℂ)) (fun t _ => local_spec H hn t)
  have hA := hY.branch ha
  refine ⟨⟨decode (Paper.stokes α Y),(stokes_iff ha _).mpr (from_fourier ha hA)⟩,
    x,hx,hx',hr,Paper.collision ha hx hx' hr,?_⟩
  obtain ⟨l,u,al,au,l0,u0,hedge⟩ := s.analytic_edges
  obtain ⟨m,am,m0,hmax⟩ := s.analytic_peak
  refine ⟨ν,L,_,_,_,r,middle A,gap A,l,u,m,s,H.rad,al,au,am,l0,u0,m0,
    floquet_family x al au l0 u0,floquet_jet x am m0,?_⟩
  intro S hS
  filter_upwards [spectrum_transfer ha hY hS,ht.filter_mono nhdsWithin_le_nhds,
    hedge.filter_mono nhdsWithin_le_nhds,hmax.filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with e he spec edges peak ne
  have hg := mul_pos (sq_pos_of_ne_zero (show e ≠ 0 from ne)) (Paper.scale_pos ha)
  let I := Icc (ν-2*L) (ν+2*L)
  let h := sectionAt (middle A) e
  let g := sectionAt (gap A) e
  have sub : Icc (l e) (u e) ⊆ I := Icc_subset_Icc edges.1.le edges.2.2.2.1.le
  have eq (t : ℝ) (ht' : t ∈ I) (z : ℂ) :
      (Eigen α (S.c e) (S.η e) (S.u e) (-x+t*e^2) (localPoint α x e z) ∧
       ‖(e:ℂ)^2*z‖ < r) ↔ (z-(h t:ℂ))^2 = -(g t:ℂ) := by
    rw [he]
    exact (spec t ht' ne).2 z
  have pos (t : ℝ) (ht' : t ∈ I) : 0 < g t ↔ t ∈ Ioo (l e) (u e) :=
    (edges.2.2.2.2 t ht').1
  have peakpos : 0 < g (m e) := peak.2.1
  refine ⟨edges,blend_bij (edges.2.1.trans edges.2.2.1),?_,?_,
    (pos _ peak.1).mp peakpos,?_⟩
  · intro t ht'
    exact ⟨(spec t ht' ne).1,eq t ht',(local_growth hg (eq t ht')).trans (pos t ht')⟩
  · intro t ht'
    have nn : 0 ≤ g t := by
      rcases ht'.1.eq_or_lt with leq|lt
      · exact ((edges.2.2.2.2 t (sub ht')).2.mpr (.inl leq.symm)).ge
      rcases ht'.2.eq_or_lt with ueq|gt
      · exact ((edges.2.2.2.2 t (sub ht')).2.mpr (.inr ueq)).ge
      exact ((pos t (sub ht')).mpr ⟨lt,gt⟩).le
    constructor
    · refine ((eq t (sub ht') ((h t:ℂ) + Complex.I * ((1:ℝ):ℂ) * Real.sqrt (g t))).mpr ?_).1
      rw [add_sub_cancel_left,Complex.ofReal_one,mul_one,mul_pow,Complex.I_sq,
        ← Complex.ofReal_pow,Real.sq_sqrt nn]
      simp
    rw [(arc_parts _ _ _ _ _ _ _).1,one_mul,mul_pos_iff_of_pos_left hg,Real.sqrt_pos]
    exact pos t (sub ht')
  intro t ht' nt
  rw [(arc_parts _ _ _ _ _ _ _).1,(arc_parts _ _ _ _ _ _ _).1,one_mul,one_mul]
  exact mul_lt_mul_of_pos_left ((Real.sqrt_lt_sqrt_iff_of_pos peakpos).mpr
    (peak.2.2 t (sub ht') nt)) hg

end HPTBW.Physical
