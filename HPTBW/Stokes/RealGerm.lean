import HPTBW.Stokes.CarrierSymm

/-! Local uniqueness of the analytic wave germ implies both symmetries.
The involutions need only be continuous: conjugation is real linear. -/

noncomputable section
open Filter Topology
open scoped ComplexConjugate
namespace HPTBW

private def flipJet (y : Data.Jet W) : Data.Jet W :=
  (y.1, reflectW y.2.1, reflectW y.2.2)

private def conjJet (y : Data.Jet W) : Data.Jet W :=
  (conj y.1, conjW y.2.1, conjW y.2.2)

private theorem flip_G {α : ℝ} (ha : 0 < α) (y : Data.Jet W) :
    flipJet ((profileData α).G y) = (profileData α).G (flipJet y) := by
  simp only [Data.G, Data.speed, Data.g, Data.f, Data.lhs, Data.rhs, profileData, flipJet]
  rw [← avg1_reflectW]
  simp only [map_add reflectW, map_sub reflectW, map_smul reflectW, reflectW_wc, reflectW_Rop ha, reflectW_phi]

private theorem conj_G {α : ℝ} (ha : 0 < α) (y : Data.Jet W) :
    conjJet ((profileData α).G y) = (profileData α).G (conjJet y) := by
  simp only [Data.G, Data.speed, Data.g, Data.f, Data.lhs, Data.rhs, profileData, conjJet]
  rw [← avg1_conjW]
  simp only [map_add conjW, map_sub conjW, conjW_smul, conjW_wc, conjW_Rop ha, conjW_phi,
    map_div₀, map_one, map_ofNat]

private theorem fixed_symmetry {y : ℂ → Data.Jet W} {T : Data W}
    (hy : AnalyticAt ℂ y 0) (h0 : y 0 = 0)
    (he : ∀ᶠ e in 𝓝 (0:ℂ), y e = e • T.G (y e))
    (hu : ∀ᶠ p : ℂ × Data.Jet W in 𝓝 (0,0), p.2 = p.1 • T.G p.2 → p.2 = y p.1)
    (A : Data.Jet W → Data.Jet W) (hc : Continuous A) (hz : A 0 = 0)
    (hs : ∀ (e : ℝ) z, A ((e:ℂ) • T.G z) = (e:ℂ) • T.G (A z)) :
    ∀ᶠ (e : ℝ) in 𝓝 (0:ℝ), A (y e) = y e := by
  have ht : Tendsto (fun e : ℝ => (e:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto (0:ℝ))
  have hy' := hy.continuousAt.tendsto
  rw [h0] at hy'
  have ha := (hc.tendsto 0).comp (hy'.comp ht)
  rw [hz] at ha
  filter_upwards [ht.eventually he, (ht.prodMk_nhds ha).eventually hu] with e hfix huniq
  exact huniq ((congrArg A hfix).trans (hs e _))

theorem symmetric_germ {α : ℝ} (ha : 0 < α) :
    ∃ y : ℂ → Data.Jet W, AnalyticAt ℂ y 0 ∧ y 0 = 0 ∧
      (∀ᶠ e in 𝓝 (0:ℂ), y e = e • (profileData α).G (y e)) ∧
      (∀ᶠ (e : ℝ) in 𝓝 (0:ℝ), SymJet (y e)) := by
  obtain ⟨y,hy,h0,he,hu⟩ := (profileData α).solve
  refine ⟨y,hy,h0,he,?_⟩
  have hr : ∀ᶠ (e : ℝ) in 𝓝 (0:ℝ), flipJet (y e) = y e := by
    refine fixed_symmetry hy h0 he hu flipJet ?_ ?_ ?_
    · unfold flipJet
      fun_prop
    · simp [flipJet]
    · intro e z
      rw [← flip_G ha]
      generalize (profileData α).G z = t
      rcases t with ⟨a,b,c⟩
      simp only [flipJet, Prod.smul_mk, map_smul reflectW]
  have hc : ∀ᶠ (e : ℝ) in 𝓝 (0:ℝ), conjJet (y e) = y e := by
    refine fixed_symmetry hy h0 he hu conjJet ?_ ?_ ?_
    · unfold conjJet
      fun_prop
    · simp [conjJet]
    · intro e z
      rw [← conj_G ha]
      generalize (profileData α).G z = t
      rcases t with ⟨a,b,c⟩
      simp only [conjJet, Prod.smul_mk, conjW_smul, smul_eq_mul, map_mul, Complex.conj_ofReal]
  filter_upwards [hr,hc] with e hr' hc'
  exact ⟨congrArg Prod.fst hc', congrArg (fun p => p.2.1) hr',
    congrArg (fun p => p.2.2) hr', congrArg (fun p => p.2.1) hc',
    congrArg (fun p => p.2.2) hc'⟩

#check symmetric_germ
#print axioms symmetric_germ
end HPTBW
