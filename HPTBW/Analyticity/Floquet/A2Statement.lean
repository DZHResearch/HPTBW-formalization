import HPTBW.P2
import HPTBW.HigherOrder.Resonance.ResonanceImplicit

/-! Equation (30). Use a fixed affine coordinate on the moving Floquet interval. -/
noncomputable section
open Filter Topology Set
namespace HPTBW.Physical
open Island

def FloquetJet (x c : ℝ) (μ : ℝ → ℝ) : Prop :=
  AnalyticAt ℝ μ 0 ∧ μ 0 = -x ∧ deriv μ 0 = 0 ∧
  ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧ ∀ e, μ e = -x + c*e^2 + e^3*R e

def floquet (x : ℝ) (a b : ℝ → ℝ) (s e : ℝ) := -x + blend a b e s * e^2

/-- One common family for all admissible waves, with a possibly wave-dependent
amplitude threshold. The open interval is exactly where growth occurs in the
P2 window. The maximum refers to the positive arc. -/
def A2 : Prop := ∀ α : ℝ, 0 < α →
  (∃ S, Stokes α S) ∧ ∃ x : ℝ, 0 < x ∧ x < 1/2 ∧
    wave α x + wave α (x+2) = 2 ∧ Paper.Collision α (-x) (Paper.freq α x) ∧
  ∃ (ν L D B C r : ℝ) (h d : Field2) (a b m : ℝ → ℝ),
    Shape ν L D B C h d ∧ 0 < r ∧
    AnalyticAt ℝ a 0 ∧ AnalyticAt ℝ b 0 ∧ AnalyticAt ℝ m 0 ∧
    a 0 = ν-L ∧ b 0 = ν+L ∧ m 0 = ν ∧
    (∀ s : ℝ, FloquetJet x (ν+L*s) (floquet x a b s)) ∧
    FloquetJet x ν (fun e => -x + m e * e^2) ∧
    ∀ S, Stokes α S → ∀ᶠ e in 𝓝[≠] (0:ℝ),
      let I := Icc (ν-2*L) (ν+2*L)
      let f := arc α x e (sectionAt h e) (sectionAt d e) 1
      Edges ν L (sectionAt d e) (a e) (b e) ∧
      BijOn (blend a b e) (Icc (-1:ℝ) 1) (Icc (a e) (b e)) ∧
      (∀ t ∈ I, Paper.Zone (-x+t*e^2) ∧
        (∀ z : ℂ, (Eigen α (S.c e) (S.η e) (S.u e) (-x+t*e^2) (localPoint α x e z) ∧
          ‖(e:ℂ)^2*z‖ < r) ↔ (z - (h (e,t):ℂ))^2 = -(d (e,t):ℂ)) ∧
        ((∃ z : ℂ, Eigen α (S.c e) (S.η e) (S.u e) (-x+t*e^2) (localPoint α x e z) ∧
          ‖(e:ℂ)^2*z‖ < r ∧ 0 < (localPoint α x e z).re) ↔ t ∈ Ioo (a e) (b e))) ∧
      (∀ t ∈ Icc (a e) (b e), Eigen α (S.c e) (S.η e) (S.u e) (-x+t*e^2) (f t) ∧
        (0 < (f t).re ↔ t ∈ Ioo (a e) (b e))) ∧
      m e ∈ Ioo (a e) (b e) ∧
      ∀ t ∈ Icc (a e) (b e), t ≠ m e → (f t).re < (f (m e)).re

end HPTBW.Physical
