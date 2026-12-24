import HPTBW.Instability.Quintic.FiveOpBorder
import HPTBW.Instability.Quintic.FiveOpLift

/-!
# Realization by the full spectral operator (p = 3)

See `realize`.
-/

noncomputable section
namespace HPTBW.Five

theorem realize {a : ℝ} {Y : YType} (ha : 0 < a) (hx : 1/2 < P3.loc a)
    (hY : Paper.Germ a Y) (c : Center) : Realizes a Y c := by
  obtain ⟨l⟩ := columns ha hx hY c (-1) (Or.inl rfl)
  obtain ⟨r⟩ := columns ha hx hY c (-4) (Or.inr rfl)
  exact ⟨l,r,eigen_of_det ha hY l r⟩

end HPTBW.Five
