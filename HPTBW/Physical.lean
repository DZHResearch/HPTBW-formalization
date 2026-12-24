import HPTBW.Instability.Quadratic.Conjecture
import HPTBW.PhysicalSpace.Operator
import HPTBW.PhysicalSpace.PhysicalCollision

/-!
# P1 · Quadratic growth in the periodic problem

Fix the wavenumber and depth before taking the small-amplitude limit.
At the chosen Floquet detuning, `any_wavenumber` gives positive quadratic growth.
The two-branch expansion is `spectral_pair`. The full local curve is treated in P2.
-/

/-!
The periodic-function formulation of the conjecture following equation (49).
The universal quantifier ranges over solutions of the differential equations
with uniform smallness. No Fourier decay or spectral hypothesis is an input.
-/
noncomputable section
namespace HPTBW.Physical
open Filter Topology
open scoped ComplexConjugate

theorem branch_equivalence {α : ℝ} (ha : 0 < α) (S : Family) :
    Stokes α S ↔ ∃ A, Paper.Branch α A ∧ ∀ᶠ e in 𝓝 (0:ℝ), Match S A e := by
  rw [stokes_iff ha]
  constructor
  · intro h
    exact ⟨_,to_fourier ha h,h.2.2.2.2.mono fun _ v => v.matches⟩
  rintro ⟨A,hA,hm⟩
  have h := from_fourier ha hA
  have he : ∀ᶠ e in 𝓝 (0:ℝ), S.c e = (decode A).c e ∧ S.η e = (decode A).η e ∧
      S.u e = (decode A).u e := by
    filter_upwards [hm,hA.2.2.2.2] with e m v
    have hd := matches_decode v
    exact ⟨m.1,cf_inj (funext fun j => (m.2.1 j).trans (hd.2.1 j).symm),
      cf_inj (funext fun j => (m.2.2 j).trans (hd.2.2 j).symm)⟩
  have hc : S.c 0 = (decode A).c 0 := he.self_of_nhds.1
  refine ⟨hc.trans h.1, ?_, h.2.2.1.congr' (he.mono fun _ v => v.2.1.symm),
    h.2.2.2.1.congr' (he.mono fun _ v => v.2.2.symm), ?_⟩
  · rw [ContinuousAt, hc]
    exact h.2.1.tendsto.congr' (he.mono fun _ v => v.1.symm)
  filter_upwards [hm,hA.2.2.2.2] with e m v
  exact (steady_iff ha m).mpr v

/-- No amplitude threshold uniform in depth or branch is required. -/
theorem any_wavenumber (κ h₀ : ℝ) (hk : 0 < κ) (hh : 0 < h₀) :
    let α := κ * h₀
    (∃ S, Stokes α S) ∧
    ∃ (μ₀ ν C : ℝ) (lam₀ : ℂ) (Λ : ℝ → ℂ),
      Paper.Collision α μ₀ lam₀ ∧
      (∃ n m : ℤ, m-n = 2 ∧ Mode α μ₀ lam₀ n ∧ Mode α μ₀ lam₀ m) ∧
      0 < C ∧ Tendsto Λ (𝓝[≠] 0) (𝓝 lam₀) ∧
      Tendsto (fun ε => (Λ ε).re / ε^2) (𝓝[≠] 0) (𝓝 C) ∧
      ∀ S, Stokes α S →
        (S.c 0 = Paper.c₀ α ∧ S.η 0 = 0 ∧ S.u 0 = 0) ∧
        ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
          Paper.Zone (μ₀ + ν*ε^2) ∧ ‖lam₀‖ / 2 < ‖Λ ε‖ ∧
          0 < (Λ ε).re ∧ C / 2 * ε^2 ≤ (Λ ε).re ∧
          MatrixEigen α (S.c ε) (S.η ε) (S.u ε) (μ₀ + ν*ε^2) (Λ ε) ∧
          Eigen α (S.c ε) (S.η ε) (S.u ε) (μ₀ + ν*ε^2) (Λ ε) ∧
          Growing α (S.c ε) (S.η ε) (S.u ε) (μ₀ + ν*ε^2) (Λ ε) := by
  have ha := mul_pos hk hh
  obtain ⟨⟨A,hA⟩,μ₀,ν,C,z,Λ,hZ,hz,hc,hC,hl,hr,he⟩ := Paper.any_wavenumber κ h₀ hk hh
  have hcol : Paper.Collision (κ*h₀) μ₀ z := ⟨hZ,hz,hc⟩
  refine ⟨⟨decode A,(stokes_iff ha _).mpr (from_fourier ha hA)⟩,μ₀,ν,C,z,Λ,
    hcol,collision_modes ha hcol,hC,hl,hr,?_⟩
  intro S hS
  refine ⟨flat hS,?_⟩
  obtain ⟨B,hB,hm⟩ := (branch_equivalence ha S).mp hS
  filter_upwards [he B hB, hm.filter_mono nhdsWithin_le_nhds,
    hB.2.2.2.2.filter_mono nhdsWithin_le_nhds] with e h m hs
  obtain ⟨hz,hsep,hp,hb,hv⟩ := h
  have hg := (spectrum_iff ha m (μ₀ + ν*e^2) (Λ e)).mpr hv
  have hf := (steady_iff ha m).mpr hs
  have hM := (matrix_iff ha m hf.1 hf.2.2.1 (μ₀ + ν*e^2) (Λ e)).mpr hv
  exact ⟨hz,hsep,hp,hb,hM,hg,hg.evolves⟩

theorem spectral_pair {α : ℝ} (ha : 0 < α) :
    ∃ (x ν δ K : ℝ) (Λp Λm : ℝ → ℂ),
      0 < x ∧ x < 1/2 ∧ wave α x + wave α (x+2) = 2 ∧
      Paper.Collision α (-x) (Paper.freq α x) ∧ 0 < Paper.growth α x ∧ 0 < K ∧
      AnalyticAt ℝ Λp 0 ∧ AnalyticAt ℝ Λm 0 ∧
      Λp 0 = Paper.freq α x ∧ Λm 0 = Paper.freq α x ∧
      (∀ e, Λm e = -conj (Λp e)) ∧
      (∀ᶠ (e : ℝ) in 𝓝 0,
        Λp (-e) = Λp e ∧ Λm (-e) = Λm e ∧
        ‖Λp e - (Paper.freq α x + (e:ℂ)^2 * (Paper.shift α δ + Paper.growth α x))‖ ≤ K * |e|^4 ∧
        ‖Λm e - (Paper.freq α x + (e:ℂ)^2 * (Paper.shift α δ - Paper.growth α x))‖ ≤ K * |e|^4) ∧
      ∀ S, Stokes α S → ∀ᶠ (e : ℝ) in 𝓝[≠] 0,
        Paper.Zone (-x+ν*e^2) ∧ 0 < (Λp e).re ∧ (Λm e).re < 0 ∧
        Eigen α (S.c e) (S.η e) (S.u e) (-x+ν*e^2) (Λp e) ∧
        Eigen α (S.c e) (S.η e) (S.u e) (-x+ν*e^2) (Λm e) := by
  obtain ⟨x,ν,δ,K,p,m,a,b,c,d,f,g,h,i,j,k,l,n,u⟩ := Paper.spectral_pair ha
  refine ⟨x,ν,δ,K,p,m,a,b,c,d,f,g,h,i,j,k,l,n,?_⟩
  intro S hS
  obtain ⟨A,hA,hm⟩ := (branch_equivalence ha S).mp hS
  filter_upwards [u A hA,hm.filter_mono nhdsWithin_le_nhds] with e he v
  exact ⟨he.1,he.2.1,he.2.2.1,(spectrum_iff ha v _ _).mpr he.2.2.2.1,
    (spectrum_iff ha v _ _).mpr he.2.2.2.2⟩

end HPTBW.Physical
