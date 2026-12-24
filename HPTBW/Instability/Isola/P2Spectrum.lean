import HPTBW.Instability.Isola.P2Roots
import HPTBW.Instability.Isola.P2Dual
import HPTBW.Instability.Isola.P2Residual
import HPTBW.Instability.Isola.P2Statement
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Analytic trace and physical spectrum

See `realAnalytic` and `physical_iff`.
-/

noncomputable section
open Filter Topology
open scoped ComplexConjugate
namespace HPTBW.Island
open Paper Physical

theorem reality (h d : ℂ)
    (closed : ∀ z : ℂ, (z-h)^2 = -d → (conj z-h)^2 = -d) :
    (h.re:ℂ) = h ∧ (d.re:ℂ) = d := by
  let u := (-d) ^ ((2:ℂ)⁻¹)
  have hu : u^2 = -d := by unfold u; rw [← Complex.cpow_mul_nat]; norm_num
  have hp := closed (h+u) (by rw [add_sub_cancel_left,hu])
  have hm := closed (h-u) (by rw [show h-u-h = -u by ring, neg_sq,hu])
  rw [map_add] at hp
  rw [map_sub] at hm
  have he : conj h = h := by
    by_cases hz : conj u = 0
    · rw [hz,add_zero] at hp
      have hu' : u = 0 := by simpa using hz
      rw [hu',zero_pow (by decide : 2 ≠ 0)] at hu
      rw [← hu] at hp
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hp)
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ hz
    linear_combination hp/4 - hm/4
  have hd : conj d = d := by
    have hc := congrArg (fun z : ℂ => conj z) hu
    simp only [map_pow,map_neg] at hc
    rw [he,add_sub_cancel_left] at hp
    exact neg_injective (hc.symm.trans hp)
  have rr (z : ℂ) (hz : conj z = z) : (z.re:ℂ) = z := by
    refine Complex.ext rfl ?_
    have hi := congrArg Complex.im hz
    simp only [Complex.conj_im,Complex.ofReal_im] at hi ⊢
    linarith
  exact ⟨rr h he,rr d hd⟩

def loc (α x e : ℝ) (z : ℂ) := Physical.localPoint α x e z
def realPt (p : ℝ × ℝ) : Two := (p.1,p.2)
def EP (α x : ℝ) (S : Paper.Stokes) (r : ℝ) (p : ℝ × ℝ) (z : ℂ) :=
  Paper.Eigen α S p.1 (-x+p.2*p.1^2) (loc α x p.1 z) ∧ ‖(p.1:ℂ)^2*z‖ < r

theorem ep_conj {α x r : ℝ} {S : Paper.Stokes} {p : ℝ × ℝ} {z : ℂ}
    (h : EP α x S r p z) : EP α x S r p (conj z) := by
  have he : loc α x p.1 (conj z) = -conj (loc α x p.1 z) := by
    simp [loc,localPoint,freq,shift]
    ring
  refine ⟨he.symm ▸ h.1.mirror,?_⟩
  simpa only [norm_mul, Complex.norm_conj] using h.2

theorem bound {z h d : ℂ} (hz : (z-h)^2 = -d) : ‖z‖ ≤ ‖h‖ + ‖d‖ + 1 := by
  have he : ‖z-h‖^2 = ‖d‖ := by rw [← norm_pow,hz,norm_neg]
  nlinarith [norm_sub_norm_le z h, sq_nonneg (‖z-h‖-1)]

theorem analyticTrace {A : Two → Mat} {p : Two} (ha : AnalyticAt ℂ A p) :
    AnalyticAt ℂ (fun q => tr (A q)) p ∧ AnalyticAt ℂ (fun q => disc (A q)) p := by
  have h (v : Two) : AnalyticAt ℂ (fun q => A q v) p :=
    ((ContinuousLinearMap.apply ℂ Two v).analyticAt _).comp ha
  let l := ContinuousLinearMap.fst ℂ ℂ ℂ
  let r := ContinuousLinearMap.snd ℂ ℂ ℂ
  have a := (l.analyticAt _).comp (h Blocks.e₁)
  have b := (l.analyticAt _).comp (h Blocks.e₂)
  have c := (r.analyticAt _).comp (h Blocks.e₁)
  have d := (r.analyticAt _).comp (h Blocks.e₂)
  exact ⟨(a.add d).div analyticAt_const (by norm_num : (2:ℂ) ≠ 0),
    ((((a.sub d).div analyticAt_const (by norm_num : (2:ℂ) ≠ 0)).fun_pow 2).neg).sub (b.mul c)⟩

theorem realAnalytic {f : Two → ℂ} {t : ℝ} (ha : AnalyticAt ℂ f (0,t)) :
    AnalyticAt ℝ (fun p => (f (realPt p)).re) (0,t) := by
  have h : AnalyticAt ℝ realPt (0,t) :=
    ((Complex.ofRealCLM.analyticAt _).comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _)).prod
      ((Complex.ofRealCLM.analyticAt _).comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _))
  exact (Complex.reCLM.analyticAt _).comp
    (ha.restrictScalars.comp_of_eq h (by simp [realPt]))

theorem physical_iff {α x e t : ℝ} {S : Paper.Stokes} (ha : 0 < α)
    (hs : Steady α e S) (hq : ∀ j : ℤ, x-j-t*e^2 ≠ 0)
    (f : Island.Family (W × W)) (rs : ∀ v, f.P.R (f.P.S v) = v)
    (y : Col (W × W)) (z : ℂ)
    (hg : y = f.H (Island.Family.atScale (e,t)) ((e:ℂ) • f.step (Island.Family.atScale (e,t)) y))
    (hu : IsUnit (f.test (Island.Family.atScale (e,t)) y ((e:ℂ)^2*z)))
    (he : e ≠ 0)
    (hid : ∀ (u : W × W) (j : ℤ),
      (linearized α S e (-x+t*e^2) (emit α u) - loc α x e z • emit α u) j =
      (Complex.I * (scale α:ℂ) * ((x-j-t*e^2:ℝ):ℂ)) •
        emit α (f.pencil (Island.Family.atScale (e,t)) ((e:ℂ)^2*z) u) j) :
    Paper.Eigen α S e (-x+t*e^2) (loc α x e z) ↔
      ∃ v : Two, v ≠ 0 ∧ f.small (e,t) y v = z • v := by
  rw [← f.scaled_iff rs ((e:ℂ),t) y z (Complex.ofReal_ne_zero.mpr he) hg hu]
  constructor
  · intro hv
    have hh (j : ℤ) : x-j-t*e^2 = -(j+(-x+t*e^2)) := by ring
    have hq' (j : ℤ) : j+(-x+t*e^2) ≠ 0 := by intro h; apply hq j; rw [hh,h,neg_zero]
    rw [f.ker_iff rs _ _ _ hg hu]
    by_contra hn
    exact Dual.obstruction ha hs hq' hv (fun u j => by rw [← hh]; exact hid u j)
      (f.onto _ _ _ hg hu hn)
  rintro ⟨u,hn,hk⟩
  refine ⟨emit α u,emit_H1 ha u,fun h => hn (emit_inj ha (h.trans (emit_zero α).symm)),?_⟩
  apply sub_eq_zero.mp
  funext j
  rw [hid,hk,emit_zero]
  simp

end HPTBW.Island
