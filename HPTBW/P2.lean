import HPTBW.Instability.Isola.P2Oval
import HPTBW.Instability.Isola.P2Ellipse
import HPTBW.Instability.Isola.P2Reduction
import HPTBW.Instability.Isola.P2Shape
import HPTBW.Instability.Isola.P2Assemble

/-!
# P2 · The local spectral island

The coordinate measuring detuning varies across the unstable interval.
Read `p2_oval` for closure of the two arcs and `p2_ellipse` for their rescaled limit.
The latter is an asymptotic statement about a family of curves.
-/

/-! Local p=2 spectral isola in the original periodic-function formulation.
The P1 statements, model and proof modules are unchanged. -/
noncomputable section
open Filter Topology Set
namespace HPTBW.Physical

private theorem transfer_all {α : ℝ} {Y : ℂ → Data.Jet W} (ha : 0 < α)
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
theorem p2 : P2 := by
  intro α ha
  obtain ⟨x,hx,hx',hr,hu,hl,hb⟩ := resonance ha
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
  intro S hS
  apply assemble s (Paper.growth_eq ha hx hr hu hl hb).2.symm H.rad
  filter_upwards [transfer_all ha hY hS,ht.filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with e h t hn' u hu'
  obtain ⟨hz,hz'⟩ := t u hu' hn'
  refine ⟨hz,fun z => ?_⟩
  rw [h]
  exact hz' z

/-- The geometric consequence with an explicit simple closed two-arc parametrization. -/
theorem p2_oval {α : ℝ} (ha : 0 < α) :
    ∃ x : ℝ, Paper.Collision α (-x) (Paper.freq α x) ∧
      ∀ S, Stokes α S → ∀ᶠ e in 𝓝[≠] (0:ℝ), Oval α x e S := by
  obtain ⟨_,x,_,_,_,hc,hs⟩ := p2 α ha
  exact ⟨x,hc,fun S h => (hs S h).oval ha⟩

/-- Uniform convergence to both halves of the ellipse on the fixed interval [-1,1]. -/
theorem p2_ellipse {α : ℝ} (ha : 0 < α) :
    ∃ x : ℝ, Paper.Collision α (-x) (Paper.freq α x) ∧
      ∀ S, Stokes α S → Ellipse α x S := by
  obtain ⟨_,x,_,_,_,hc,hs⟩ := p2 α ha
  exact ⟨x,hc,fun S h => (hs S h).ellipse⟩

end HPTBW.Physical
