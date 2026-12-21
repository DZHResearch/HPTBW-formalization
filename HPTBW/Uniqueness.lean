import HPTBW.Wiener
import HPTBW.Carrier
import Mathlib.Tactic.Module

/-! Local uniqueness in unweighted ℓ¹. No analytic dependence of the
competing branches is assumed. The amplitude condition fixes both carriers
by evenness. In the speed equation we estimate a *product* with the
difference of the speeds, avoiding division by a vanishing amplitude. -/

noncomputable section
open Filter Topology
namespace HPTBW.Paper

private def nonlin (a b : Wiener) := convL a b + (1/2:ℂ) • convL b b
private def firstRes (a b : Wiener) (d : ℂ) := convL a b - d • a
private def bothRes (a b : Wiener) (d : ℂ) := nonlin a b - d • (a+b)

private def System (R : Wiener →L[ℂ] Wiener) (q : Wiener)
    (e : ℂ) (a b : Wiener) (d : ℂ) : Prop :=
  a = e • q + R (bothRes a b d) ∧
  b = a + d • a - convL a b ∧
  (a 1 + b 1)*d = nonlin a b 1 ∧ a 1 = e/2

variable {a b c t : Wiener} {r : ℝ} {d s : ℂ}

private theorem conv_diff (hb : ‖b‖ ≤ r) (hc : ‖c‖ ≤ r) :
    ‖convL a b - convL c t‖ ≤ r*(‖a-c‖+‖b-t‖) := by
  have he : convL a b - convL c t = convL (a-c) b + convL c (b-t) := by
    rw [map_sub, map_sub, ContinuousLinearMap.sub_apply]
    abel
  rw [he, mul_add, mul_comm r ‖a-c‖]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_convL_le _ _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  · exact (norm_convL_le _ _).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))

private theorem nonlin_diff (hb : ‖b‖ ≤ r) (hc : ‖c‖ ≤ r) (ht : ‖t‖ ≤ r) :
    ‖nonlin a b - nonlin c t‖ ≤ 2*r*(‖a-c‖+‖b-t‖) := by
  unfold nonlin
  rw [add_sub_add_comm, ← smul_sub]
  apply (norm_add_le _ _).trans
  rw [norm_smul, show ‖(1/2:ℂ)‖ = 1/2 by norm_num [norm_div]]
  have hr := (norm_nonneg b).trans hb
  linarith only [conv_diff (a:=a) (t:=t) hb hc, conv_diff (a:=b) (t:=t) hb ht,
    mul_nonneg hr (norm_nonneg (a-c))]

private theorem smul_diff (hd : ‖d‖ ≤ r) (a c : Wiener) :
    ‖d • a - s • c‖ ≤ r*‖a-c‖ + ‖d-s‖*‖c‖ := by
  rw [show d • a - s • c = d • (a-c) + (d-s) • c by module]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul]
  exact add_le_add_left (mul_le_mul_of_nonneg_right hd (norm_nonneg _)) _

private theorem residual_diff (hb : ‖b‖ ≤ r) (hc : ‖c‖ ≤ r)
    (ht : ‖t‖ ≤ r) (hd : ‖d‖ ≤ r) (a : Wiener) (s : ℂ) :
    let B := r*(‖a-c‖+‖b-t‖) + ‖d-s‖*(‖c‖+‖t‖)
    ‖firstRes a b d - firstRes c t s‖ ≤ 2*B ∧
    ‖bothRes a b d - bothRes c t s‖ ≤ 3*B := by
  dsimp only
  have hr := (norm_nonneg b).trans hb
  constructor
  · unfold firstRes
    rw [sub_sub_sub_comm]
    apply (norm_sub_le _ _).trans
    linarith only [conv_diff (a:=a) (t:=t) hb hc, smul_diff (s:=s) hd a c,
      mul_nonneg hr (norm_nonneg (b-t)), mul_nonneg (norm_nonneg (d-s)) (norm_nonneg c),
      mul_nonneg (norm_nonneg (d-s)) (norm_nonneg t)]
  · unfold bothRes
    rw [sub_sub_sub_comm]
    apply (norm_sub_le _ _).trans
    have hm := smul_diff (s:=s) hd (a+b) (c+t)
    rw [add_sub_add_comm] at hm
    linarith only [nonlin_diff (a:=a) hb hc ht, hm,
      mul_le_mul_of_nonneg_left (norm_add_le (a-c) (b-t)) hr,
      mul_le_mul_of_nonneg_left (norm_add_le c t) (norm_nonneg (d-s)),
      mul_nonneg (norm_nonneg (d-s)) (norm_nonneg c),
      mul_nonneg (norm_nonneg (d-s)) (norm_nonneg t)]

end HPTBW.Paper
