import HPTBW.HigherOrder.Operator.SchurSlice

noncomputable section
namespace HPTBW.Depth
open Filter Topology AllOp Paper

abbrev Plane := ℝ × ℝ
abbrev Params := Plane × Plane
abbrev Field := Params → ℝ

def WaveFamily (a : ℝ) (Y : Plane → Data.Jet W) : Prop :=
  AnalyticAt ℝ Y (a,0) ∧ ∀ᶠ b in 𝓝 a, ∀ Z, Germ b Z → ∀ᶠ e in 𝓝 (0:ℝ), Y (b,e) = Z e

/-- Coordinates are ((depth, amplitude), (frequency offset, Bloch offset)). -/
def BlockFamily (a : ℝ) (k j : ℤ) (F : Field) : Prop :=
  AnalyticAt ℝ F ((a,0),0) ∧
  ∀ᶠ b in 𝓝 a, ∀ Z, Germ b Z → ∀ c : Col 3 b (P3.loc b) Z k,
    ∀ᶠ u : ℝ × Plane in 𝓝 0,
      F ((b,u.1),u.2) = (block c j (u.2.1,u.1,u.2.2)).re

end HPTBW.Depth
