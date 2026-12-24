import HPTBW.HigherOrder.Operator.AllOpPencil
import HPTBW.Instability.Isola.P2Dual

/-!
# Lifting a vanishing obstruction to an eigenvector

See `obstruction` and `eigen_of_zero`.
-/
noncomputable section
open Filter Topology
namespace HPTBW.AllOp
open Paper Five Paper.Dual
set_option maxHeartbeats 1200000

def lift (c : ℂ) (u : W × W) : Vector :=
  fun j => (unpack u.1 j, c * unpack u.2 j)

theorem lift_H1 (c : ℂ) (u : W × W) : H1 (lift c u) := by
  simpa only [un_sm] using! unpack_H1 u.1 (c • u.2)

theorem lift_ne {c : ℂ} (hc : c ≠ 0) {u : W × W} (hu : u ≠ 0) : lift c u ≠ 0 := by
  intro h
  apply hu
  apply Prod.ext
  · apply unpack_injective
    funext j
    simpa [lift,unpack] using congrArg Prod.fst (congrFun h j)
  · apply unpack_injective
    funext j
    simpa [lift,unpack,hc] using congrArg Prod.snd (congrFun h j)

/-- At a zero output wave number, an eigenfunction or an exact solution of
the homogeneous row vanishes there because the frequency is nonzero. -/
private theorem zero_at {a e μ : ℝ} {S : Stokes} {lam' : ℂ} (hne : lam' ≠ 0)
    {v : Vector} {j : ℤ} (hj : (j:ℝ)+μ = 0)
    (hv : linearized a S e μ v j = lam' • v j) : v j = 0 := by
  have h : lam' • v j = 0 := by rw [← hv]; simp [linearized,hj]
  exact (smul_eq_zero.mp h).resolve_left hne

theorem obstruction {a e μ : ℝ} {S : Stokes} {lam' c : ℂ} (ha : 0 < a)
    (hs : Steady a e S) (hc : c ≠ 0) (hne : lam' ≠ 0) (h : Eigen a S e μ lam')
    {T : WOp2} (he : ∀ (u : W × W) (j : ℤ),
      (linearized a S e μ (lift c u) - lam' • lift c u) j =
      (Complex.I * (a:ℂ) * c * (weight j:ℂ)) • lift c (T u) j) :
    ¬ Function.Surjective T := by
  intro ho
  obtain ⟨v,hv,hn,hv'⟩ := h
  apply hn
  funext j
  have hw := Complex.ofReal_ne_zero.mpr (wt_pos j).ne'
  have test (b d : ℂ) :
      b / (wt j:ℂ) * (v j).2 + c * (d / (wt j:ℂ)) * (v j).1 = 0 := by
    let y : W × W := (lp.single 1 j b,lp.single 1 j d)
    obtain ⟨u,hu⟩ := ho y
    have eq (i : ℤ) := Paper.Dual.identity (w := lift c u) hv' i
    have hz (i : ℤ) (hi : i ≠ j) : diff S e v (lift c u) i = 0 := by
      have hi' := eq i
      rw [he,hu] at hi'
      have h0 : lift c y i = 0 := by simp [lift,y,unpack,hi]
      rw [h0] at hi'
      by_cases hq : (i:ℝ)+μ = 0
      · have hvi := zero_at hne hq (v := v) (S := S) (a := a) (e := e) (congrFun hv' i)
        have hwi : lift c u i = 0 := by
          apply zero_at hne hq (S := S) (a := a) (e := e)
          apply sub_eq_zero.mp
          simpa only [Pi.sub_apply,Pi.smul_apply,hu,h0,smul_zero] using he u i
        simp [diff,Paper.Dual.comm,hvi,hwi]
      · have ha' := Complex.ofReal_ne_zero.mpr ha.ne'
        apply (mul_eq_zero.mp (show Complex.I * (a:ℂ) * ((i+μ:ℝ):ℂ) * diff S e v (lift c u) i = 0
          from hi'.symm.trans (by simp))).resolve_left
        exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero ha') (Complex.ofReal_ne_zero.mpr hq)
    have hd := (diff_sum hs hv (lift_H1 c u)).unique (hasSum_single j hz)
    have he' := eq j
    rw [he,hu,← hd,mul_zero] at he'
    let t := Complex.I * (a:ℂ) * c * (weight j:ℂ)
    have ht : t ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr ha.ne')) hc) (Complex.ofReal_ne_zero.mpr (weight_pos j).ne')
    apply mul_left_cancel₀ ht
    rw [mul_zero,mul_add,← mul_assoc,← mul_assoc t]
    simpa only [t,lift,y,unpack,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      lp.single_apply_self,mul_assoc] using he'
  apply Prod.ext
  · simpa [hc,hw] using test 0 1
  · simpa [hw] using test 1 0

theorem eigen_of_zero {a e μ : ℝ} {S : Stokes} {lam' c : ℂ}
    (hc : c ≠ 0) {T : WOp2} (he : ∀ (u : W × W) (j : ℤ),
      (linearized a S e μ (lift c u) - lam' • lift c u) j =
      (Complex.I * (a:ℂ) * c * (weight j:ℂ)) • lift c (T u) j)
    (h : ∃ u : W × W, u ≠ 0 ∧ T u = 0) : Eigen a S e μ lam' := by
  obtain ⟨u,hu,htu⟩ := h
  refine ⟨lift c u,lift_H1 c u,lift_ne hc hu,sub_eq_zero.mp ?_⟩
  funext j
  rw [he,htu]
  simp [lift,unpack]

end HPTBW.AllOp
