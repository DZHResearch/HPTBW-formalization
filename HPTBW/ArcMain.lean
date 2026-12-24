import HPTBW.HigherOrder.Isola.ArcBridge
import HPTBW.Instability.SixthOrder.SixMain

/-!
# P4 · Generic growth and a sixth-order exception

In `general_isola`, fix p ≥ 4 before forming the finite exceptional set of depths.
In `sixth_isola`, p = 4 and the quartic coefficient vanishes at one fixed depth.
Sixth-order growth there is consistent with a fourth-order upper bound.
-/

/-! Local Bloch islands for arbitrary gaps and at the fixed quartic zero.
The two uniform spectral graphs include their neutral continuations. -/
noncomputable section
namespace HPTBW.AllOp
open Filter Topology Paper Set
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
def leading (p : ℕ) (a : ℝ) := General.force (General.Leading.physical p a) p

theorem slope_sum {a x q : ℝ} (ha : 0 < a) (hx : 0 < x) (hq : 1 < q) :
    0 < leftV a x + rightV a (x+q) := by
  have h := (minus_strictMono ha).monotoneOn.derivWithin_nonneg (x := x+q)
  rw [derivWithin_of_mem_nhds (Ioi_mem_nhds (by linarith : 1 < x+q))] at h
  have hd := (differentiableAt_of_deriv_ne_zero
    (wave_deriv_pos ha (by linarith : 0 < x+q)).ne').hasDerivAt
  rw [((hasDerivAt_id' _).fun_sub hd).deriv] at h
  unfold leftV rightV
  linarith [wave_deriv_pos ha hx]

theorem arcs {p : ℕ} {a : ℝ} (hp : 4 ≤ p) (ha : 0 < a) :
    Arc.Isola a (General.loc p a) p (leading p a) := by
  have hp' : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
  obtain ⟨hx,hr⟩ := General.loc_spec hp' ha
  obtain ⟨_,Y,hY,l,r,h⟩ := physical_reduction ha hp'
  exact Arc.of_limit ha hx hY (l:=l) (r:=r) h (crossing ha hx hp' hr l r) (slope_sum ha hx hp')
    (fun _ _ hj => beta_limit ha hp hY l r hj)

theorem six_arcs :
    Arc.Isola Six.starA (P4.loc Six.starA) 6 (P4.b6 Six.starA) := by
  have h := physical_reduction (p:=4) Six.star_pos (by norm_num)
  dsimp only at h
  rw [same_collision] at h
  obtain ⟨_,Y,hY,l,r,he⟩ := h
  have hx := lt_trans zero_lt_one Six.star_half.1
  have hc := crossing (p:=4) Six.star_pos hx (by norm_num)
    (by simpa using Six.fixed_depth.2.2.2.1) l r
  exact Arc.of_limit Six.star_pos hx hY (l:=l) (r:=r) he hc
    (slope_sum Six.star_pos hx (by norm_num))
    (fun _ _ hj => six_beta hY l r hc hj)

theorem general_isola (p : ℕ) (hp : 4 ≤ p) :
    (exceptional p).Finite ∧ ∀ a > 0,
      Resonance p a (General.loc p a) ∧
      (∃ S, Physical.Stokes a S) ∧
      (leading p a ≠ 0 ↔ a ∉ exceptional p) ∧
      Arc.Isola a (General.loc p a) p (leading p a) ∧
      0 ≤ rate p a ∧ (0 < rate p a ↔ a ∉ exceptional p) ∧
      ∀ S, Physical.Stokes a S → GrowthLaw a (General.loc p a) S p (rate p a) := by
  obtain ⟨fin,h⟩ := general_order hp
  refine ⟨fin,fun a ha => ?_⟩
  obtain ⟨hs,hl,hr,hg⟩ := h a ha
  exact ⟨physical_collision (by exact_mod_cast (show 1 < p by omega)) ha,hs,
    by simp [leading,exceptional,ha],arcs hp ha,hl,hr,hg⟩

theorem sixth_isola :
    Six.starA ∈ Ioo P4.left P4.right ∧ 0 < Six.starA ∧
    Resonance 4 Six.starA (P4.loc Six.starA) ∧
    Six.starA ∈ exceptional 4 ∧ rate 4 Six.starA = 0 ∧ P4.b4 Six.starA = 0 ∧
    0.48620062 < P4.b6 Six.starA ∧ P4.b6 Six.starA < 0.48620067 ∧
    Arc.Isola Six.starA (P4.loc Six.starA) 6 (P4.b6 Six.starA) ∧
    0 < sixthRate ∧ sixthRate = Six.rate Six.starA ∧
    (∃ S, Physical.Stokes Six.starA S) ∧
    (∀ S, Physical.Stokes Six.starA S →
      GrowthLaw Six.starA (P4.loc Six.starA) S 6 sixthRate ∧
      ¬ ∃ C, 0 < C ∧ GrowthLaw Six.starA (P4.loc Six.starA) S 4 C) ∧
    ∃ Λ : ℝ → ℂ,
      Tendsto Λ (𝓝 0) (𝓝 (Paper.freq Six.starA (P4.loc Six.starA))) ∧
      Tendsto (fun e => (Λ e).re / |e|^6) (𝓝[≠] 0) (𝓝 sixthRate) ∧
      ∀ S, Physical.Stokes Six.starA S → ∀ᶠ e in 𝓝[≠] (0:ℝ),
        Zone (Six.mu Six.starA Six.cStar e) ∧ 0 < (Λ e).re ∧
        Physical.MatrixEigen Six.starA (S.c e) (S.η e) (S.u e) (Six.mu Six.starA Six.cStar e) (Λ e) ∧
        Physical.Eigen Six.starA (S.c e) (S.η e) (S.u e) (Six.mu Six.starA Six.cStar e) (Λ e) := by
  obtain ⟨ha,hp,_,hz,hl,hu,he,h4,h6,hs,hg⟩ := quartic_counterexample
  have hr := physical_collision (p:=4) (by norm_num) hp
  rw [same_collision] at hr
  obtain ⟨_,_,_,_,_,_,_,_,_,_,Λ,ht,hrate,hΛ⟩ := Six.critical_instability
  rw [← sixthRate_eq] at hrate
  exact ⟨ha,hp,hr,he,h4,hz,hl,hu,six_arcs,h6,sixthRate_eq,hs,
    fun S hS => ⟨hg S hS,no_positive_quartic S hS⟩,Λ,ht,hrate,fun S hS => (hΛ S hS).1⟩
end HPTBW.AllOp
