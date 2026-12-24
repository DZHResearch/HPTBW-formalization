import HPTBW.Analyticity.ThirdCollision.A3Synthesis
import HPTBW.Analyticity.ThirdCollision.A3Flat
import HPTBW.Analyticity.ThirdCollision.A3Roots

/-! Analytic spectral data with a common choice for every admissible wave. -/
noncomputable section
namespace HPTBW.A3
open Paper Filter Topology AllOp
open scoped ComplexConjugate
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

/-- V stores *both* physical Fourier components with exponential weights.
The fixed integer shift is applied after unpacking. -/
def Solution (a x : ℝ) (μ H : ℝ → ℝ) (q : ℝ) (γ : ℂ) : Prop :=
  γ ≠ 0 ∧ ∃ (Λ : ℂ → ℂ) (V : ℂ → W × W) (w : ℂ → Physical.Fn × Physical.Fn) (ρ : ℝ → ℝ),
    AnalyticAt ℂ Λ 0 ∧ AnalyticAt ℂ V 0 ∧ AnalyticAt ℂ w 0 ∧
    (∀ e, Physical.pair (w e).1 (w e).2 = modes x (V e)) ∧ Λ 0 = Paper.freq a x ∧
    Initial a x (coeffs (V 0)) γ ∧
    AnalyticAt ℝ ρ 0 ∧ ρ 0 = scale a * q ∧
    (∀ᶠ e : ℝ in 𝓝 0, (Λ e).re = H e * ρ e ∧ (modes x (V e) (-3-index x)).1 = 1) ∧
    ∀ S, Physical.Stokes a S → ∀ᶠ e : ℝ in 𝓝 0,
      Mode a x S e (μ e) (Λ e) (w e) ∧
      Physical.Eigen a (S.c e) (S.η e) (S.u e) (zoneMu (μ e)) (Λ e)

def realPart (f : ℂ → ℂ) (e : ℝ) := (f e).re

theorem real_an {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) : AnalyticAt ℝ (realPart f) 0 :=
  (Complex.reCLM.analyticAt _).comp
    (h.restrictScalars.comp_of_eq (Complex.ofRealCLM.analyticAt _) (by simp))

theorem real_tend : Tendsto (fun e : ℝ => (e:ℂ)) (𝓝 0) (𝓝 0) := by
  simpa using Complex.continuous_ofReal.tendsto (0:ℝ)

structure Reduction (a x : ℝ) where
  Y : Five.YType
  hY : Germ a Y
  l : Col 3 a x Y 0
  r : Col 3 a x Y (-3)
  eq : ∀ᶠ u : RealPt in 𝓝 0, ∀ g : ℂ,
    let w := (u.2.2,(u.1:ℂ),(u.2.1:ℂ))
    g * block l 0 w + block l (-3) w = 0 →
    g * block l (-3) w + block r (-3) w = 0 →
    let v := coeffs (packed a Y u.1 (mix l r (embed u) g))
    (v (-3)).1 = 1 ∧ (v 0).1 = g ∧
    linearized a (stokes a Y) u.1 (-(x+u.2.1)) v = lam a x Y (embed u) • v

variable {a x : ℝ} {z y H t g : ℂ → ℂ}
theorem branch (ha : 0 < a) (hx : 0 < x) (hr : wave a x + wave a (x+3) = 3)
    (R : Reduction a x) (az : AnalyticAt ℂ z 0) (ay : AnalyticAt ℂ y 0)
    (ah : AnalyticAt ℂ H 0) (at' : AnalyticAt ℂ t 0) (ag : AnalyticAt ℂ g 0)
    (z0 : z 0 = 0) (y0 : y 0 = 0) (h0 : H 0 = 0) (g0 : g 0 ≠ 0)
    (hreal : ∀ᶠ e : ℝ in 𝓝 0, conj (z e) = z e ∧ conj (y e) = y e ∧ conj (H e) = H e)
    (hk : ∀ᶠ e in 𝓝 (0:ℂ), let w := (H e * t e + z e, e, y e)
      g e * block R.l 0 w + block R.l (-3) w = 0 ∧
      g e * block R.l (-3) w + block R.r (-3) w = 0) :
    Solution a x (floquet x y) (realPart H) (t 0).im (g 0) := by
  let p (e : ℂ) : Point := (e,y e,H e*t e + z e)
  let u (e : ℝ) : RealPt := (e,(y e).re,H e*t e + z e)
  let V (e : ℂ) := packed a R.Y e (mix R.l R.r (p e) (g e))
  let L (e : ℂ) := lam a x R.Y (p e)
  let ρ (e : ℝ) := scale a * (Five.C R.Y e).re * (t e).im
  have hp : AnalyticAt ℂ p 0 := analyticAt_id.prod (ay.prod ((ah.mul at').add az))
  have hp0 : p 0 = 0 := by simp [p,y0,h0,z0]
  obtain ⟨hv,hl⟩ := analytic_mix R.hY R.l R.r hp hp0 ag
  have hu : Tendsto u (𝓝 0) (𝓝 0) := by
    have hy := (real_an ay).continuousAt.tendsto
    rw [show realPart y 0 = 0 by simp [realPart,y0]] at hy
    have hh := ((ah.mul at').add az).continuousAt.tendsto.comp real_tend
    change Tendsto _ _ (𝓝 (H 0 * t 0 + z 0)) at hh
    rw [h0,z0,zero_mul,add_zero] at hh
    exact tendsto_id.prodMk_nhds (hy.prodMk_nhds hh)
  have hL : L 0 = Paper.freq a x := by
    simp [L,hp0,lam,Five.C,AllOp.freq,Paper.freq,mul_assoc]
  have eq : ∀ᶠ e : ℝ in 𝓝 0,
      (coeffs (V e) (-3)).1 = 1 ∧ (coeffs (V e) 0).1 = g e ∧
      linearized a (stokes a R.Y) e (-(x + (y e).re)) (coeffs (V e)) =
        L e • coeffs (V e) := by
    filter_upwards [hu.eventually R.eq,real_tend.eventually hk,hreal] with e h he hy
    have hyy := Complex.conj_eq_iff_re.mp hy.2.1
    specialize h (g e)
    simp only [u,embed,hyy] at h
    exact h he.1 he.2
  have ht : AnalyticAt ℝ (fun e : ℝ => (t e).im) 0 :=
    (Complex.imCLM.analyticAt _).comp
      (at'.restrictScalars.comp_of_eq (Complex.ofRealCLM.analyticAt _) (by simp))
  have hc : AnalyticAt ℂ (Five.C R.Y) 0 :=
    analyticAt_const.add (analyticAt_id.mul (analyticAt_fst.comp R.hY.1))
  refine ⟨g0,L,V,fun e => synthesis x (V e),ρ,hl,hv,
    ((synthesis x).analyticAt _).comp hv,fun _ => synthesis_coeff _ _,hL,?_,(analyticAt_const.mul (real_an hc)).mul ht,
    by simp [ρ,Five.C],?_,?_⟩
  · have h := eq.self_of_nhds
    simp only [Complex.ofReal_zero,y0,Complex.zero_re,add_zero,hL] at h
    exact initial ha hx hr h.2.2 h.1 h.2.1
  · filter_upwards [eq,hreal,R.hY.2.2.2] with e h he hy
    refine ⟨?_,by simpa [modes] using h.1⟩
    have hs : conj (Five.C R.Y e) = Five.C R.Y e := by
      simp [Five.C,hy.1]
    have im {u : ℂ} (hu : conj u = u) : u.im = 0 := by
      have := congrArg Complex.im hu
      simp only [Complex.conj_im] at this
      linarith
    simp [L,ρ,p,lam,AllOp.freq,realPart,Complex.mul_re,Complex.mul_im,
      im hs,im he.1,im he.2.2]
    ring
  · intro S hS
    filter_upwards [eq,germMatches ha R.hY hS] with e h hm
    obtain ⟨hs,hz⟩ := physical (x:=x) ha hm h.1 h.2.2
    exact ⟨same_mode (by simpa [modes] using h.1) hs,hz⟩

end HPTBW.A3
