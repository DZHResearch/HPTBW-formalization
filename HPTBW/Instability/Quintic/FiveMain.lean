import HPTBW.Instability.Quintic.FiveMatch
import HPTBW.Instability.Quintic.FiveDetune
import HPTBW.Instability.Quintic.FiveFinish

/-! Instability of the third collision at one fixed critical depth. -/
noncomputable section
namespace HPTBW.Five
open Paper Filter Topology
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

def cStar : Center := tuned starA

/-- The columns whose jets are controlled exist for the actual Stokes germ.
Their determinant gives physical modes through the full Fourier system. -/
theorem reduction :
    (∃ Y, Germ starA Y) ∧
    (∀ Y, Germ starA Y → Realizes starA Y cStar) ∧
    Both starA cStar ∧ Detuned starA cStar :=
  ⟨symmetric_germ star_pos,fun _ hY => realize star_pos star_half hY cStar,
    centered,detuned centered⟩

/-- The Bloch number varies with amplitude, while starA and all four
coefficients of the centre are fixed before choosing either the amplitude
or a small physical Stokes family. -/
theorem critical_instability :
    starA ∈ Set.Ioo P3.left P3.right ∧ 0 < starA ∧
    P3.Third starA (P3.loc starA) ∧ P3.b3 starA = 0 ∧
    0.0534433 < P3.b5 starA ∧ P3.b5 starA < 0.0534442 ∧
    Detuned starA cStar ∧ 0 < rate starA ∧
    (∃ S, Physical.Stokes starA S) ∧
    ∃ Λ : ℝ → ℂ,
      Tendsto Λ (𝓝 0) (𝓝 (Paper.freq starA (P3.loc starA))) ∧
      Tendsto (fun e => (Λ e).re / |e|^5) (𝓝[≠] 0) (𝓝 (rate starA)) ∧
      ∀ S, Physical.Stokes starA S →
        (∀ᶠ e in 𝓝[≠] (0:ℝ), Zone (mu starA cStar e) ∧ 0 < (Λ e).re ∧
          Physical.MatrixEigen starA (S.c e) (S.η e) (S.u e) (mu starA cStar e) (Λ e) ∧
          Physical.Eigen starA (S.c e) (S.η e) (S.u e) (mu starA cStar e) (Λ e)) ∧
        Asymptotics.IsLittleO (𝓝[≠] (0:ℝ))
          (fun e => Λ e - centerFreq cStar (S.c e) e - (|e|^5:ℝ) * (rate starA:ℂ))
          (fun e => ((|e|^5:ℝ):ℂ)) := by
  obtain ⟨ha,hp,ht,h3,hl,hu⟩ := fixed_depth
  obtain ⟨hex,Λ,hlim,hre,he⟩ := finish cStar reduction.2.2.1
  refine ⟨ha,hp,ht,h3,hl,hu,reduction.2.2.2,rate_pos,hex,Λ,hlim,hre,?_⟩
  intro S hS
  refine ⟨?_,remainder (he S hS).2⟩
  obtain ⟨A,_,hm⟩ := (Physical.branch_equivalence star_pos S).mp hS
  filter_upwards [(he S hS).1,hm.filter_mono nhdsWithin_le_nhds,
    hS.2.2.2.2.filter_mono nhdsWithin_le_nhds] with e h m hw
  refine ⟨h.1,h.2.1,?_,h.2.2⟩
  exact (Physical.matrix_iff star_pos m hw.1 hw.2.2.1 _ _).mpr
    ((Physical.spectrum_iff star_pos m _ _).mp h.2.2)

end HPTBW.Five
