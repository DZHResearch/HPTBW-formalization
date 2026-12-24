import HPTBW.Instability.Quintic.FiveFix
import HPTBW.Instability.Quintic.FiveJet

/-!
# Matching conditions for the two columns (p = 3)

See `Match5` and `Both`.
-/
noncomputable section
open Filter Topology
namespace HPTBW.Five
open Paper

def Match5 {a Y c k} (v : Col a Y c k) : Prop :=
  ∀ z : ℂ, ∀ j : ℤ, (j = -1 ∨ j = -4) → ∀ n : ℕ, n ≤ 5 →
    jet n (entry v j) z = (if n=5 then
      (if j=k then (driftA a j:ℂ)*z else (P3.b5 a:ℂ)) else 0)

def Both (a : ℝ) (c : Center) : Prop :=
  ∀ Y : YType, Germ a Y → ∀ l : Col a Y c (-1), ∀ r : Col a Y c (-4), Match5 l ∧ Match5 r

end HPTBW.Five
