import HPTBW.Instability.SixthOrder.SixFix
import HPTBW.Instability.Quintic.FiveJet

/-!
# Matching conditions for the two columns (p = 4)

See `Match6` and `Both`.
-/
noncomputable section
open Filter Topology
namespace HPTBW.Six
open HPTBW.Five
open Paper

def Match6 {a Y c k} (v : Col a Y c k) : Prop :=
  ∀ z : ℂ, ∀ j : ℤ, (j = -1 ∨ j = -5) → ∀ n : ℕ, n ≤ 6 →
    jet n (entry v j) z = (if n=6 then
      (if j=k then (driftA a j:ℂ)*z else (P4.b6 a:ℂ)) else 0)

def Both (a : ℝ) (c : Center) : Prop :=
  ∀ Y : YType, Germ a Y → ∀ l : Col a Y c (-1), ∀ r : Col a Y c (-5), Match6 l ∧ Match6 r

end HPTBW.Six
