import HPTBW.HigherOrder.Operator.SchurSlice
import HPTBW.HigherOrder.Operator.AllOpSix
import HPTBW.Instability.SixthOrder.SixTransfer

/-! Exact sixth coefficient for the off-diagonal at the joint analytic
center, in the normalization used by the full spectral maximum. -/
noncomputable section
namespace HPTBW.AllOp
open Filter Topology
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

private theorem curve_entry {a : ℝ} {Y : Five.YType} {k k' : ℤ} {c : Six.Center}
    (ha : 0 < a) (hx : P4.loc a ∈ Set.Ioo (1:ℝ) (3/2)) (hY : Paper.Germ a Y)
    (A : Col 4 a (P4.loc a) Y k) (B : Six.Col a Y c k') (hk : k' = k-1) (j j' : ℤ) (hj : j' = j-1) :
    (fun e => block A j (Center.along c e) / (e:ℂ)^6) =ᶠ[𝓝[≠] (0:ℝ)]
      (fun e => Six.entry B j' (e,0) / (e:ℂ)^6) := by
  subst k' j'
  filter_upwards [(six_entry ha hx hY A B).filter_mono nhdsWithin_le_nhds] with e he
  exact congrArg (fun x : ℂ => x/(e:ℂ)^6) (he j)

theorem six_beta {Y : Five.YType} {a d v w : ℝ} {z y : ℂ → ℂ}
    (hY : Paper.Germ Six.starA Y)
    (l : Col 4 Six.starA (P4.loc Six.starA) Y 0)
    (r : Col 4 Six.starA (P4.loc Six.starA) Y (-4))
    (s : Center.Crossing (block l 0) (block r (-4)) (block l (-4)) a d v w)
    (h : Center.Joint (block l 0) (block r (-4)) z y) :
    Tendsto (fun e => Center.beta (Center.shift z y (block l (-4))) e / e^6)
      (𝓝[≠] 0) (𝓝 (P4.b6 Six.starA)) := by
  obtain ⟨L,R,_⟩ := Six.reduction.2.1 Y hY
  obtain ⟨hL,hR⟩ := Six.reduction.2.2.1 Y hY L R
  have eqL := curve_entry (c := Six.cStar) Six.star_pos Six.star_half hY l L (by decide)
  have eqR := curve_entry (c := Six.cStar) Six.star_pos Six.star_half hY r R (by decide)
  refine h.beta_transfer (c := Six.cStar) s ?_ ?_ ?_
  · have ht := Six.match_limit hL (-1) (.inl rfl)
    rw [ite_eq_left rfl] at ht
    exact ht.congr' (eqL 0 (-1) (by decide)).symm
  · have ht := Six.match_limit hR (-5) (.inr rfl)
    rw [ite_eq_left rfl] at ht
    exact ht.congr' (eqR (-4) (-5) (by decide)).symm
  · have ht := Six.match_limit hL (-5) (.inr rfl)
    rw [ite_eq_right (by decide : (-5:ℤ) ≠ -1)] at ht
    exact ht.congr' (eqL (-4) (-5) (by decide)).symm

end HPTBW.AllOp
