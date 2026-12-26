import HPTBW.Depth.NeutralWave
import HPTBW.Depth.NeutralPencil

/-! Joint spectral equivalence in the original time units. The residual
and its dual obstruction apply at one point, without a depth-dependent
choice of radius for a fixed-depth germ. -/
noncomputable section
namespace HPTBW.Depth.Neutral
open Filter Topology Paper AllOp
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def point (w : Params) (z : ℂ) : RealPt := (w.1.2,w.2.2,(w.2.1:ℂ) + z)

theorem pencil_point (Y : Plane → Data.Jet W) (w : Params) (z : ℂ) :
    Eqn w.1.1 (P3.loc w.1.1) (sliceJet Y w.1.1) (point w z) (pencil Y w + z • Z) := by
  have he := pencil_eqn (a:=w.1.1) (Y:=Y) (Z:=sliceJet Y w.1.1)
    (w.1.2,w.2) (by simp [sliceJet])
  have hr (v : W) (j : ℤ) : unpack (AllOp.R v) j = (weight j:ℂ)⁻¹ * unpack v j := by
    unfold unpack
    rw [AllOp.R,multiplier_apply,mul_div_assoc]
  intro v j
  obtain ⟨h₁,h₂⟩ := he v j
  simp only [pt,U,AllOp.freq,embed,Q,K,q,ep] at h₁ h₂
  simp only [point,Z,add_apply,smul_apply,tile_apply,zero_apply,zero_add,add_zero,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,un_add,un_sm,hr,U,AllOp.freq,
    embed,Q,K,q,ep]
  constructor
  · rw [h₁]; ring
  · rw [h₂]; ring

def Mode (Y : Plane → Data.Jet W) (a e y : ℝ) (z : ℂ) : Prop :=
  let S := branchAt Y a
  let x := P3.loc a
  Physical.Eigen a (S.c e) (S.η e) (S.u e) (zoneMu (-(x+y))) (frequency a x (S.c e) z)

theorem determinant_iff {Y : Plane → Data.Jet W} {w : Params} {z : ℂ}
    (hw : WaveAt Y w.1) (hi : IsUnit (border 3 (pencil Y w + z • Z)))
    (hx : 0 < X w) (hn : Depth.freq w + z ≠ 0) :
    element Y 0 0 w z * element Y (-3) (-3) w z -
      element Y 0 (-3) w z * element Y (-3) 0 w z = 0 ↔
      Mode Y w.1.1 w.1.2 w.2.2 ((w.2.1:ℂ)+z) := by
  let a := w.1.1
  let x := P3.loc a
  let u := point w z
  let F := sliceJet Y a
  let S := branchAt Y a
  obtain ⟨ha,hp,hy,hs⟩ := hw
  have hc : (S.c u.1:ℂ) = (c₀ a:ℂ) * Five.C F u.1 := speed_eq a u.1 hy
  have hb : speedN a F (embed u) ≠ 0 :=
    by
      change (c₀ a:ℂ) * Five.C F u.1 ≠ 0
      rw [← hc]
      exact Complex.ofReal_ne_zero.mpr hp.ne'
  have hC : Five.C F u.1 ≠ 0 := (mul_ne_zero_iff.mp hb).2
  have hf : AllOp.freq a x (embed u) ≠ 0 := by
    simpa only [AllOp.freq,embed,u,point,x,a,Depth.freq,add_assoc] using hn
  have hne : lam a x F (embed u) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (scale_pos ha).ne')) hC) hf
  have he := identify ha hy hC (pencil_point Y w z)
  have hL := basisAt hi 0 (.inl rfl)
  have hR := basisAt hi (-3) (.inr rfl)
  have hq (j : ℤ) (hj : j = 0 ∨ j = -3) : rowFactor j w ≠ 0 := by
    apply div_ne_zero _ (Complex.ofReal_ne_zero.mpr (weight_pos j).ne')
    apply Complex.ofReal_ne_zero.mpr
    rcases hj with rfl|rfl <;> push_cast <;> linarith
  have hraw : element Y 0 0 w z * element Y (-3) (-3) w z -
      element Y 0 (-3) w z * element Y (-3) 0 w z = 0 ↔
      Paper.Eigen a (stokes a F) u.1 (-(x+u.2.1)) (lam a x F (embed u)) := by
    simp only [element,div_mul_div_comm,mul_comm (rowFactor (-3) w) (rowFactor 0 w),
      ← sub_div,div_eq_zero_iff,mul_ne_zero (hq 0 (.inl rfl)) (hq (-3) (.inr rfl)),or_false]
    constructor
    · intro h
      exact eigen_of_zero hb he (schur_zero (by norm_num) hL hR h)
    · intro h
      by_contra h'
      exact obstruction ha hs hb hne h he (schur_ne hi hL hR h')
  have hlam : lam a x F (embed u) = frequency a x (S.c u.1) u.2.2 := by
    unfold lam frequency AllOp.freq embed scale
    simp only [Complex.ofReal_mul,hc]
    ring
  have hm : Physical.Match S (stokes a F) u.1 := Physical.matches_decode hs
  rw [hlam] at hraw
  exact (hraw.trans (zone_iff _)).trans (Physical.spectrum_iff ha hm _ _).symm

end HPTBW.Depth.Neutral
