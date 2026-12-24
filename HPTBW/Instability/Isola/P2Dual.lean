import HPTBW.PhysicalSpace.PhysicalEigen
import HPTBW.Reduction.Residual
import HPTBW.Reduction.BaseInverse
import Mathlib.Tactic.LinearCombination
/-! Bilinear transpose test in physical Fourier coordinates. The two components
are exchanged. No exponential decay is assumed of the input eigenvector. -/
noncomputable section
namespace HPTBW.Paper.Dual
abbrev Seq := ℤ → ℂ
def absSum (g : Seq) := Summable (fun j => ‖g j‖)
def comm (a : Profile) (g h : Seq) (j : ℤ) :=
  cross a g j * h j - cross a h j * g j

theorem cancel {a : Profile} (ha : SmoothEven a) {g h : Seq}
    (hg : absSum g) (hh : absSum h) : HasSum (comm a g h) 0 := by
  have hs : Summable (fun j => |a j|) := by simpa using ha.2 0
  let b (j k : ℤ) := (a (j-k):ℂ) * g k * h j
  have hb : Summable (Function.uncurry b) := by
    have hm := (Summable.mul_of_nonneg hh hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
    apply (hm.mul_left (∑' i, |a i|)).of_norm_bounded
    rintro ⟨j,k⟩
    simp only [Function.uncurry,b,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    rw [mul_assoc,mul_comm ‖g k‖]
    exact mul_le_mul_of_nonneg_right (hs.le_tsum (j-k) (fun _ _ => abs_nonneg _)) (by positivity)
  have h1 (j) : cross a g j * h j = ∑' k, b j k := by rw [cross,← tsum_mul_right]
  have h2 (k) : cross a h k * g k = ∑' j, b j k := by
    rw [cross,← tsum_mul_right]
    apply tsum_congr
    intro j
    rw [show k-j = -(j-k) by omega,ha.1]
    unfold b
    ring
  have hc : HasSum (fun j => ∑' k, b j k) (∑' j, ∑' k, b j k) := hb.prod.hasSum
  have hd : HasSum (fun k => ∑' j, b j k) (∑' j, ∑' k, b j k) := by
    rw [← hb.tsum_comm]
    exact hb.prod_symm.prod.hasSum
  unfold comm
  simpa only [h1,h2,sub_self] using hc.sub hd

theorem components {v : Vector} (h : H1 v) :
    absSum (fun j => (v j).1) ∧ absSum (fun j => (v j).2) := by
  simp only [H1,mul_add] at h
  exact ⟨Physical.sob_abs (h.of_nonneg_of_le (fun _ => by positivity)
    (fun _ => le_add_of_nonneg_right (by positivity))),
    Physical.sob_abs (h.of_nonneg_of_le (fun _ => by positivity)
    (fun _ => le_add_of_nonneg_left (by positivity)))⟩

def diff (S : Stokes) (e : ℝ) (v w : Vector) (j : ℤ) :=
  comm (S.u e) (fun k => (v k).1) (fun k => (w k).2) j +
  comm (S.u e) (fun k => (v k).2) (fun k => (w k).1) j +
  comm (S.η e) (fun k => (v k).2) (fun k => (w k).2) j

theorem diff_sum {α e : ℝ} {S : Stokes} {v w : Vector} (h : Steady α e S)
    (hv : H1 v) (hw : H1 w) : HasSum (diff S e v w) 0 := by
  obtain ⟨a,b⟩ := components hv
  obtain ⟨c,d⟩ := components hw
  unfold diff
  simpa only [zero_add] using ((cancel h.2.1 a d).add (cancel h.2.1 b c)).add (cancel h.1 b d)

theorem identity {α e μ : ℝ} {S : Stokes} {v w : Vector} {lam : ℂ}
    (hv : linearized α S e μ v = lam • v) (j : ℤ) :
    let r := (linearized α S e μ w - lam • w) j
    r.1 * (v j).2 + r.2 * (v j).1 =
      Complex.I * (α:ℂ) * ((j+μ:ℝ):ℂ) * diff S e v w j := by
  have h1 := congrArg Prod.fst (congrFun hv j)
  have h2 := congrArg Prod.snd (congrFun hv j)
  simp only [linearized,Pi.smul_apply,Pi.sub_apply,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,diff,comm] at h1 h2 ⊢
  linear_combination (w j).2 * h1 + (w j).1 * h2

theorem obstruction {α e μ : ℝ} {S : Stokes} {lam : ℂ} (ha : 0 < α)
    (hs : Steady α e S) (hμ : ∀ j : ℤ, j + μ ≠ 0) (h : Eigen α S e μ lam)
    {A : WOp2} (he : ∀ (u : W × W) (j : ℤ),
      (linearized α S e μ (emit α u) - lam • emit α u) j =
      (Complex.I * (scale α:ℂ) * ((-(j+μ):ℝ):ℂ)) • emit α (A u) j) :
    ¬ Function.Surjective A := by
  intro ho
  obtain ⟨v,hv,hn,hv'⟩ := h
  apply hn
  funext j
  have hc := Complex.ofReal_ne_zero.mpr (carrier_c₀_pos ha).ne'
  have hw := Complex.ofReal_ne_zero.mpr (wt_pos j).ne'
  have test (a b : ℂ) :
      a / (wt j:ℂ) * (v j).2 + (c₀ α:ℂ) * (b / (wt j:ℂ)) * (v j).1 = 0 := by
    let y : W × W := (lp.single 1 j a,lp.single 1 j b)
    obtain ⟨u,hu⟩ := ho y
    have eq (i : ℤ) := identity (w := emit α u) hv' i
    have hz (i : ℤ) (hi : i ≠ j) : diff S e v (emit α u) i = 0 := by
      have hq := Complex.ofReal_ne_zero.mpr (hμ i)
      have hi' := eq i
      rw [he,hu] at hi'
      have h0 : emit α y i = 0 := by simp [emit,y,unpack,hi]
      rw [h0] at hi'
      have ha' := Complex.ofReal_ne_zero.mpr ha.ne'
      apply (mul_eq_zero.mp (show Complex.I * (α:ℂ) * ((i+μ:ℝ):ℂ) * diff S e v (emit α u) i = 0 from hi'.symm.trans (by simp))).resolve_left
      exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero ha') hq
    have hd := (diff_sum hs hv (emit_H1 ha u)).unique (hasSum_single j hz)
    have he' := eq j
    rw [he,hu,← hd,mul_zero] at he'
    let d := Complex.I * (scale α:ℂ) * ((-(j+μ):ℝ):ℂ)
    have hd' : d ≠ 0 := mul_ne_zero (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (scale_pos ha).ne')) (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (hμ j)))
    apply mul_left_cancel₀ hd'
    rw [mul_zero,mul_add,← mul_assoc,← mul_assoc d]
    simpa only [d,emit,y,unpack,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      lp.single_apply_self,mul_assoc] using he'
  apply Prod.ext
  · simpa [hc,hw] using test 0 1
  · simpa [hw] using test 1 0

end HPTBW.Paper.Dual
