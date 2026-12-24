import HPTBW.Instability.SixthOrder.SixOpBorder
import HPTBW.Instability.SixthOrder.SixOpLift

/-!
# Realization by the full spectral operator (p = 4)

See `realize`.
-/

noncomputable section
namespace HPTBW.Six
open Five (YType)

theorem realize {a : ℝ} {Y : YType} (ha : 0 < a) (hx : P4.loc a ∈ Set.Ioo (1:ℝ) (3/2))
    (hY : Paper.Germ a Y) (c : Center) : Realizes a Y c := by
  obtain ⟨l⟩ := columns ha hx hY c (-1) (Or.inl rfl)
  obtain ⟨r⟩ := columns ha hx hY c (-5) (Or.inr rfl)
  exact ⟨l,r,eigen_of_det ha hx hY l r⟩

end HPTBW.Six
