import HPTBW.Instability.Quintic.FiveJet
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Joint analyticity of the iterated removable quotient in the first variable.
The difference of two evaluations of a homogeneous term telescopes over its slots. -/
noncomputable section
open Filter Topology Function
open scoped ENNReal NNReal
namespace HPTBW.Five
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private abbrev X := ℂ × ℂ

private def cut : X →L[ℂ] X :=
  (0 : X →L[ℂ] ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ)

private theorem cut_apply (x : X) : cut x = (0,x.2) := rfl

private def mask {n : ℕ} (i : Fin (n+1)) (j : Fin n) : X →L[ℂ] X :=
  if i.succAbove j < i then ContinuousLinearMap.id ℂ X else cut

private theorem mask_bound {n : ℕ} (i : Fin (n+1)) (j : Fin n) : ‖mask i j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  unfold mask
  split
  · exact le_rfl
  · rw [cut_apply,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    exact norm_snd_le x

private def slot (p : FormalMultilinearSeries ℂ X E) {n : ℕ} (i : Fin (n+1)) :
    X [×n]→L[ℂ] E :=
  ((p (n+1)).curryMid i (1,0)).compContinuousLinearMap (mask i)

private def quotient (p : FormalMultilinearSeries ℂ X E) : FormalMultilinearSeries ℂ X E :=
  fun n => ∑ i : Fin (n+1), slot p i

private theorem slot_bound (p : FormalMultilinearSeries ℂ X E) {n : ℕ} (i : Fin (n+1)) :
    ‖slot p i‖ ≤ ‖p (n+1)‖ := by
  let A := (p (n+1)).curryMid i
  refine ((A (1,0)).norm_compContinuousLinearMap_le (mask i)).trans ?_
  have h : (∏ j, ‖mask i j‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => mask_bound i j)
  apply (mul_le_of_le_one_right (norm_nonneg _) h).trans
  apply (A.le_opNorm (1,0)).trans
  simp [A,Prod.norm_def]

private theorem quotient_bound (p : FormalMultilinearSeries ℂ X E) (n : ℕ) :
    ‖quotient p n‖ ≤ 2^n * ‖p (n+1)‖ := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => slot_bound p i)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact_mod_cast (show n + 1 ≤ 2 ^ n from Nat.lt_two_pow_self)

private theorem quotient_pos (p : FormalMultilinearSeries ℂ X E) (hp : 0 < p.radius) :
    0 < (quotient p).radius := by
  obtain ⟨r,hr,hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  obtain ⟨C,_,hC⟩ := p.norm_mul_pow_le_of_lt_radius hr'
  have hrr : 0 < (r:ℝ) := by exact_mod_cast hr
  have hr2 : 0 < r/2 := half_pos (by exact_mod_cast hrr : 0 < r)
  refine (show (0:ℝ≥0∞) < ↑(r/2) by exact_mod_cast hr2).trans_le
    ((quotient p).le_radius_of_bound (C / r) ?_)
  intro n
  rw [le_div_iff₀ hrr]
  apply le_trans _ (hC (n+1))
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (quotient_bound p n) (by positivity)) hrr.le).trans ?_
  rw [NNReal.coe_div,NNReal.coe_ofNat,div_pow,pow_succ]
  apply le_of_eq
  field_simp

private theorem slot_identity (p : FormalMultilinearSeries ℂ X E) {n : ℕ} (i : Fin (n+1))
    (y : X) :
    y.1 • slot p i (fun _ => y) =
      p (n+1) (fun j => if j < i then y else if i = j then y - cut y else cut y) := by
  have hy : y - cut y = y.1 • ((1,0) : X) := by ext <;> simp [cut_apply]
  let v := fun j : Fin n => mask i j y
  have hd : (fun j => if j < i then y else if i = j then y - cut y else cut y) =
      i.insertNth (α := fun _ => X) (y - cut y) v := by
    funext j
    induction j using i.succAboveCases
    · simp
    · next j =>
      simp only [Fin.insertNth_apply_succAbove,ite_eq_right (Fin.succAbove_ne i j).symm]
      dsimp [v,mask]
      split <;> rfl
  rw [hd,← ContinuousMultilinearMap.curryMid_apply,hy,map_smul]
  rfl

private theorem quotient_identity (p : FormalMultilinearSeries ℂ X E) (n : ℕ) (y : X) :
    y.1 • quotient p n (fun _ => y) =
      p (n+1) (fun _ => y) - p (n+1) (fun _ => cut y) := by
  have h := (p (n+1)).toMultilinearMap.map_sub_map_piecewise
    (fun _ => y) (fun _ => cut y) Finset.univ
  simp only [Finset.piecewise_univ,Finset.mem_univ,true_implies] at h
  rw [quotient,sum_apply,Finset.smul_sum]
  exact (Finset.sum_congr rfl (fun i _ => slot_identity p i y)).trans h.symm

variable [CompleteSpace E]

private theorem local_quotient {z : ℂ} {f : X → E} (hf : AnalyticAt ℂ f (0,z)) :
    ∃ g : X → E, AnalyticAt ℂ g (0,z) ∧
      ∀ᶠ x in 𝓝 ((0,z):X), x.1 • g x = f x - f (0,x.2) := by
  obtain ⟨p,r,hp⟩ := hf
  have hq := ((quotient p).hasFPowerSeriesOnBall (quotient_pos p hp.radius_pos)).comp_sub
    ((0,z):X)
  rw [zero_add] at hq
  refine ⟨_,hq.analyticAt,?_⟩
  have ht : Tendsto (fun x : X => (0,x.2)) (𝓝 ((0,z):X)) (𝓝 ((0,z):X)) :=
    tendsto_const_nhds.prodMk_nhds continuousAt_snd
  filter_upwards [Metric.eball_mem_nhds _ hp.r_pos,Metric.eball_mem_nhds _ hq.r_pos,
    ht (Metric.eball_mem_nhds _ hp.r_pos)] with x hx hxq hx'
  have h1 := (hq.hasSum_sub hxq).const_smul x.1
  have h2 := (hasSum_nat_add_iff' 1).mpr ((hp.hasSum_sub hx).sub (hp.hasSum_sub
    (y := (0,x.2)) hx'))
  have he : (fun _ : Fin 0 => x - ((0,z):X)) = (fun _ => ((0,x.2):X) - (0,z)) :=
    funext fun i => i.elim0
  simp only [Finset.sum_range_one,he,sub_self,sub_zero] at h2
  apply h1.unique
  refine h2.congr_fun fun n => ?_
  have hi := quotient_identity p n (x - (0,z))
  change (x.1 - 0) • _ = _ at hi
  have hc : cut (x - (0,z)) = ((0,x.2):X) - (0,z) := by
    change ((0,x.2-z):X) = (0-0,x.2-z)
    rw [sub_zero]
  rw [sub_zero,hc] at hi
  exact hi

private theorem tail_one_an {z : ℂ} {f : X → E} (hf : AnalyticAt ℂ f (0,z)) :
    AnalyticAt ℂ (tail 1 f) (0,z) := by
  obtain ⟨g,hg,h⟩ := local_quotient hf
  have he : ∀ᶠ x in 𝓝 ((0,z):X), x.1 ≠ 0 → g x = tail 1 f x := by
    filter_upwards [h] with x hx he
    apply smul_right_injective E he
    change x.1 • g x = x.1 • tail 1 f x
    rw [hx]
    have hi := sub_smul_dslope (fun e : ℂ => f (e,x.2)) 0 x.1
    rw [sub_zero] at hi
    exact hi.symm
  apply hg.congr
  filter_upwards [he.eventually_nhds,hf.eventually_analyticAt,
    hg.eventually_analyticAt] with x hx hx' hx''
  by_cases h0 : x.1 = 0
  · obtain ⟨e,w⟩ := x
    change e = 0 at h0
    subst e
    have hi : AnalyticAt ℂ (fun e : ℂ => (e,w)) 0 := analyticAt_id.prod analyticAt_const
    have ha : AnalyticAt ℂ (fun e : ℂ => f (e,w)) 0 := hx'.comp (f := fun e => (e,w)) hi
    have hb : AnalyticAt ℂ (fun e : ℂ => g (e,w)) 0 := hx''.comp (f := fun e => (e,w)) hi
    have hp : (fun e : ℂ => g (e,w)) =ᶠ[𝓝[≠] 0] dslope (fun e : ℂ => f (e,w)) 0 := by
      filter_upwards [(hi.continuousAt.continuousWithinAt (s := {0}ᶜ)).eventually hx,
        eventually_mem_nhdsWithin] with e he' hne
      exact he' hne
    exact tendsto_nhds_unique ((hb.continuousAt.continuousWithinAt (s := {0}ᶜ)).congr' hp)
      ((ha.dslope 0).continuousAt.continuousWithinAt (s := {0}ᶜ))
  · exact hx.self_of_nhds h0

theorem tail_analytic (n : ℕ) {f : ℂ × ℂ → E} {z : ℂ} (hf : AnalyticAt ℂ f (0,z)) :
    AnalyticAt ℂ (tail n f) (0,z) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    have he : tail (n+1) f = tail 1 (tail n f) := by
      funext p
      unfold tail
      rw [iterate_succ_apply']
      rfl
    rw [he]
    exact tail_one_an ih

end HPTBW.Five
