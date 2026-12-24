import HPTBW.Physical

/-!
# The local spectral window at mode gap two

Read `Isola` for the local geometry and `P2` for its quantification
over physical Stokes families.
-/

/-! Statement of the local p = 2 isola in Bloch variables.
t = (μ+x)/ε².  The two arcs use time units of equation (8). -/
noncomputable section
open Filter Topology Set
namespace HPTBW.Physical

def localPoint (α x e : ℝ) (z : ℂ) :=
  Paper.freq α x + (e:ℂ)^2 * Paper.shift α z

def Isola (α x : ℝ) (S : Family) : Prop :=
  ∃ (ν L D B C r : ℝ) (a b : ℝ → ℝ) (h d : ℝ → ℝ → ℝ),
    0 < L ∧ B < 0 ∧ 0 < C ∧ Paper.scale α * C = Paper.growth α x ∧ 0 < r ∧
    Tendsto a (𝓝[≠] 0) (𝓝 (ν-L)) ∧ Tendsto b (𝓝[≠] 0) (𝓝 (ν+L)) ∧
    (∀ η : ℝ, 0 < η → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (ν-2*L) (ν+2*L),
       |h e t - (D+B*(t-ν))| < η ∧ |d e t - C^2*(1-((t-ν)/L)^2)| < η) ∧
    (∀ᶠ e in 𝓝[≠] (0:ℝ),
      let I := Icc (ν-2*L) (ν+2*L)
      ν-2*L < a e ∧ a e < ν ∧ ν < b e ∧ b e < ν+2*L ∧
      ContinuousOn (h e) I ∧ StrictAntiOn (h e) I ∧ ContinuousOn (d e) I ∧
      (∀ t ∈ I,
        Paper.Zone (-x+t*e^2) ∧
        (0 < d e t ↔ t ∈ Ioo (a e) (b e)) ∧
        (d e t = 0 ↔ t = a e ∨ t = b e) ∧
        ∀ z : ℂ,
          (Eigen α (S.c e) (S.η e) (S.u e) (-x+t*e^2) (localPoint α x e z) ∧
           ‖(e:ℂ)^2*z‖ < r) ↔ (z - (h e t:ℂ))^2 = -(d e t:ℂ)) ∧
      ∃ m ∈ Icc (a e) (b e), ∀ t ∈ Icc (a e) (b e), d e t ≤ d e m) ∧
    (∀ η : ℝ, 0 < η → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ m ∈ Icc (a e) (b e),
      (∀ t ∈ Icc (a e) (b e), d e t ≤ d e m) →
      |Paper.scale α * Real.sqrt (d e m) - Paper.growth α x| < η ∧ |m-ν| < η)

def P2 : Prop := ∀ α : ℝ, 0 < α →
  (∃ S, Stokes α S) ∧ ∃ x : ℝ, 0 < x ∧ x < 1/2 ∧
    wave α x + wave α (x+2) = 2 ∧ Paper.Collision α (-x) (Paper.freq α x) ∧
    ∀ S, Stokes α S → Isola α x S

end HPTBW.Physical
