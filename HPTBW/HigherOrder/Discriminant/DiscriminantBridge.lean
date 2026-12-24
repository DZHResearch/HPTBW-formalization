import HPTBW.HigherOrder.Discriminant.Discriminant
import HPTBW.HigherOrder.Center.CenterCrossing
import HPTBW.HigherOrder.Morse.MorseGrowth

/-! Pass from the holomorphic determinant and its Morse identity to the
real discriminant, preserving the physical normalization and slopes. -/
noncomputable section
namespace HPTBW.Center
open Filter Topology Morse Island
open scoped ComplexConjugate

def beta (f : Entry) (e : ℝ) : ℝ := (f (0,e,0)).re
def emb (x : Discriminant.Three) : X := (x.1,rp x.2)
def restr (f : Entry) (x : Discriminant.Three) : ℝ := (f (emb x)).re
def pair (f : P → ℂ) (x : Y) : ℝ := (f (rp x)).re

private theorem rp_an : AnalyticAt ℝ rp 0 :=
  ((Complex.ofRealCLM.analyticAt _).comp (f := Prod.fst) analyticAt_fst).prod
    ((Complex.ofRealCLM.analyticAt _).comp (f := Prod.snd) analyticAt_snd)

private theorem emb_an : AnalyticAt ℝ emb 0 :=
  ((Complex.ofRealCLM.analyticAt _).comp (f := Prod.fst) analyticAt_fst).prod
    (rp_an.comp_of_eq (f := fun x : Discriminant.Three => x.2) analyticAt_snd rfl)

private theorem emb_lim : Tendsto emb (𝓝 0) (𝓝 0) := by
  have h := emb_an.continuousAt.tendsto
  rwa [show emb 0 = 0 by simp [emb]] at h

theorem restr_an {f : Entry} (ha : AnalyticAt ℂ f 0) : AnalyticAt ℝ (restr f) 0 :=
  (Complex.reCLM.analyticAt _).comp
    (ha.restrictScalars.comp_of_eq emb_an (by simp [emb]))

theorem pair_an {f : P → ℂ} (ha : AnalyticAt ℂ f 0) : AnalyticAt ℝ (pair f) 0 :=
  (Complex.reCLM.analyticAt _).comp (ha.restrictScalars.comp_of_eq rp_an rp_zero)

theorem restr_z {f : Entry} (ha : AnalyticAt ℂ f 0) :
    Discriminant.dz (restr f) Discriminant.O = (dz f 0).re := by
  have h : HasDerivAt (fun z : ℂ => f (z,0)) (dz f 0) ((0:ℝ):ℂ) := by
    rw [Complex.ofReal_zero]; exact dz_slice ha
  simpa [Discriminant.dz,restr,emb] using! h.real_of_complex.deriv

theorem restr_y {f : Entry} (ha : AnalyticAt ℂ f 0) :
    deriv (sectionAt (Discriminant.atZero (restr f)) 0) 0 = (dy f).re := by
  have h : HasDerivAt (fun y : ℂ => f (0,0,y)) (dy f) ((0:ℝ):ℂ) := by
    rw [Complex.ofReal_zero]; exact Joint.slice_y ha
  simpa [sectionAt,Discriminant.atZero,restr,emb,rp] using! h.real_of_complex.deriv

private theorem real_emb {f : Entry} (h : Reflects f) :
    ∀ᶠ x in 𝓝 (0:Discriminant.Three), (restr f x:ℂ) = f (emb x) := by
  have ht : Tendsto (fun x : Discriminant.Three => ((x.1:ℂ),x.2)) (𝓝 0) (𝓝 0) := by
    have hu : Continuous (fun x : Discriminant.Three => ((x.1:ℂ),x.2)) := by fun_prop
    simpa using! hu.continuousAt.tendsto (x := 0)
  filter_upwards [ht.eventually h] with x hx
  apply Complex.conj_eq_iff_re.mp
  simpa [emb] using hx.symm

namespace Centered
variable {A D C : Entry} {a d v w : ℝ} {m : P → ℂ} {H R ψ : Entry}
  (s : Centered A D C a d v w)
include s

theorem reflects : Reflects (det A D C) := by
  filter_upwards [s.realA,s.realD,s.realC] with u h₁ h₂ h₃
  simp only [det,h₁,h₂,h₃,map_sub,map_mul,map_pow]

theorem reduction (h : Normal (det A D C) (-(a*d)) m H R ψ) :
    Discriminant.Reduction (restr A) (restr D) (restr C) (restr H) (pair m)
      (height (det A D C) m) (beta C) v w := by
  have hA : Discriminant.dz (restr A) Discriminant.O = a := by
    rw [restr_z s.hA,s.Az,Complex.ofReal_re]
  have hD : Discriminant.dz (restr D) Discriminant.O = d := by
    rw [restr_z s.hD,s.Dz,Complex.ofReal_re]
  refine ⟨restr_an s.hA,restr_an s.hD,restr_an s.hC,restr_an h.ah,pair_an h.ap,
    ?_,?_,?_,by rw [hA,hD]; exact s.sign,s.split,?_,?_,?_,?_,?_⟩
  · have ht : Tendsto (fun e : ℝ => (e:ℂ)) (𝓝 0) (𝓝 0) := by
      simpa using Complex.continuous_ofReal.continuousAt.tendsto (x := 0)
    filter_upwards [ht.eventually s.eqn] with e he
    simp [Discriminant.atZero,restr,emb,rp,he.1,he.2,beta]
  · change (C (0,((0:ℝ):ℂ),0)).re = 0
    rw [Complex.ofReal_zero,show ((0:ℂ),0,0) = (0:X) from rfl,s.C0]; rfl
  · change (m (rp 0)).re = 0
    rw [rp_zero,h.center]; rfl
  · rw [hA,restr_y s.hA,s.Ay,s.Az]
    simp
  · rw [hD,restr_y s.hD,s.Dy,s.Dz]
    simp
  · rw [restr_y s.hC,s.Cy]; rfl
  · rw [restr_z s.hC,s.Cz]; rfl
  have hp : Tendsto Prod.snd (𝓝 (0:Discriminant.Three)) (𝓝 (0:Y)) := continuousAt_snd
  have hh : ∀ᶠ x in 𝓝 (0:Discriminant.Three),
      restr A x*restr D x - restr C x^2 =
        height (det A D C) m x.2 - restr H x*(x.1-pair m x.2)^2 := by
    filter_upwards [emb_lim.eventually h.fact,real_emb s.realA,real_emb s.realD,
      real_emb s.realC,hp.eventually (h.real_m s.toCrossing.analytic_det s.reflects)]
      with x hf h₁ h₂ h₃ hm
    change A (emb x)*D (emb x)-C (emb x)^2 =
      value (det A D C) m (rp x.2) - ((x.1:ℂ)-m (rp x.2))^2*H (emb x) at hf
    rw [← h₁,← h₂,← h₃,← Complex.conj_eq_iff_re.mp hm,← Complex.ofReal_sub,
      ← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_pow,← Complex.ofReal_sub] at hf
    have h' := congrArg Complex.re hf
    simp only [Complex.ofReal_re,Complex.sub_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero] at h'
    unfold pair height restr at *
    linarith only [h']
  change ∀ᶠ x in 𝓝 ((0:ℝ),(0:Y)), _ at hh
  rw [nhds_prod_eq] at hh
  obtain ⟨S,hS,T,hT,hST⟩ := Filter.mem_prod_iff.mp hh
  filter_upwards [hT] with p hp
  filter_upwards [hS] with z hz
  exact hST (show (z,p) ∈ S ×ˢ T from ⟨hz,hp⟩)

end Centered
end HPTBW.Center
