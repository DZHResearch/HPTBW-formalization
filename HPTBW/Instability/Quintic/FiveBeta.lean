import HPTBW.HigherOrder.Operator.SchurSlice
import HPTBW.Instability.Quintic.AllOpFive
import HPTBW.Instability.Quintic.FiveTransfer

/-! Exact fifth coefficient for the off-diagonal at the joint analytic
center, in the normalization used by the full spectral maximum. -/
noncomputable section
namespace HPTBW.AllOp
open Filter Topology
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

theorem five_curve {a : ℝ} {Y : Five.YType} {k k' : ℤ} {c : Five.Center} {n : ℕ}
    (ha : 0 < a) (hx : P3.loc a ∈ Set.Ioo (0:ℝ) 1) (hY : Paper.Germ a Y)
    (A : Col 3 a (P3.loc a) Y k) (B : Five.Col a Y c k') (hk : k' = k-1) (j j' : ℤ) (hj : j' = j-1) :
    (fun e => block A j (Center.along5 c e) / (e:ℂ)^n) =ᶠ[𝓝[≠] (0:ℝ)]
      (fun e => Five.entry B j' (e,0) / (e:ℂ)^n) := by
  subst k' j'
  filter_upwards [(Third.five_entry ha hx hY A B).filter_mono nhdsWithin_le_nhds] with e he
  exact congrArg (fun x : ℂ => x/(e:ℂ)^n) (he j)

theorem five_beta {Y : Five.YType} {a d v w : ℝ} {z y : ℂ → ℂ}
    (hY : Paper.Germ Five.starA Y)
    (l : Col 3 Five.starA (P3.loc Five.starA) Y 0)
    (r : Col 3 Five.starA (P3.loc Five.starA) Y (-3))
    (s : Center.Crossing (block l 0) (block r (-3)) (block l (-3)) a d v w)
    (h : Center.Joint (block l 0) (block r (-3)) z y) :
    Tendsto (fun e => Center.beta (Center.shift z y (block l (-3))) e / e^5)
      (𝓝[≠] 0) (𝓝 (P3.b5 Five.starA)) := by
  obtain ⟨L,R,_⟩ := Five.reduction.2.1 Y hY
  obtain ⟨hL,hR⟩ := Five.reduction.2.2.1 Y hY L R
  have eqL := five_curve (n := 5) (c := Five.cStar) Five.star_pos (P3.loc_spec Five.star_pos).1 hY l L (by decide)
  have eqR := five_curve (n := 5) (c := Five.cStar) Five.star_pos (P3.loc_spec Five.star_pos).1 hY r R (by decide)
  refine h.beta_transferAlong5 (c := Five.cStar) s ?_ ?_ ?_
  · have ht := Five.match_limit hL (-1) (.inl rfl)
    rw [ite_eq_left rfl] at ht
    exact ht.congr' (eqL 0 (-1) (by decide)).symm
  · have ht := Five.match_limit hR (-4) (.inr rfl)
    rw [ite_eq_left rfl] at ht
    exact ht.congr' (eqR (-3) (-4) (by decide)).symm
  · have ht := Five.match_limit hL (-4) (.inr rfl)
    rw [ite_eq_right (by decide : (-4:ℤ) ≠ -1)] at ht
    exact ht.congr' (eqL (-3) (-4) (by decide)).symm

end HPTBW.AllOp
