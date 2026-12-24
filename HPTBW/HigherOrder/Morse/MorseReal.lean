import HPTBW.HigherOrder.Morse.MorseNormal
import Mathlib.Analysis.Complex.RealDeriv

/-! Reflection for the critical point, the normalized coordinate and
the inverse coordinate. Only real parameter pairs are reflected. -/
noncomputable section
namespace HPTBW.Morse
open Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1200000

abbrev Y := ℝ × ℝ
abbrev Z := ℂ × Y
def rp (p : Y) : P := (p.1,p.2)
def lift (u : Z) : X := (u.1,rp u.2)
def mirror (u : Z) : X := (conj u.1,rp u.2)

def Reflects (f : X → ℂ) : Prop :=
  ∀ᶠ u in 𝓝 (0:Z), f (conj u.1,rp u.2) = conj (f (u.1,rp u.2))

@[simp] theorem rp_zero : rp 0 = 0 := by simp [rp]

theorem rp_lim : Tendsto rp (𝓝 0) (𝓝 0) := by
  have h : Continuous rp := by unfold rp; fun_prop
  simpa using h.continuousAt.tendsto (x := 0)

theorem lift_lim : Tendsto lift (𝓝 0) (𝓝 0) := by
  have h : Continuous lift := by unfold lift rp; fun_prop
  simpa [lift] using! h.continuousAt.tendsto (x := 0)

theorem mirror_lim : Tendsto mirror (𝓝 0) (𝓝 0) := by
  have h : Continuous mirror := by unfold mirror rp; fun_prop
  simpa [mirror] using! h.continuousAt.tendsto (x := 0)

private theorem translate {f : X → ℂ} {z : ℂ} {p : P} (ha : AnalyticAt ℂ f (z,p)) :
    HasDerivAt (fun t : ℝ => f (z+(t:ℂ),p)) (dz f (z,p)) 0 := by
  have hi : HasDerivAt (fun t : ℂ => (z+t,p)) (1,0) 0 :=
    ((hasDerivAt_id' (0:ℂ)).const_add z).prodMk (hasDerivAt_const _ _)
  apply HasDerivAt.comp_ofReal (e := fun t : ℂ => f (z+t,p))
  have h : AnalyticAt ℂ f (z+(0:ℂ),p) := by rwa [add_zero]
  simpa only [Function.comp_def,add_zero,dz,Complex.ofReal_zero] using!
    h.hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt 0 hi

theorem Reflects.dz {f : X → ℂ} (hc : Reflects f) (ha : AnalyticAt ℂ f 0) :
    Reflects (Morse.dz f) := by
  unfold Reflects at *
  filter_upwards [hc.eventually_nhds,lift_lim.eventually ha.eventually_analyticAt,
    mirror_lim.eventually ha.eventually_analyticAt] with ⟨z,p⟩ h h₁ h₂
  have hr := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (translate (z := z) (p := rp p) h₁)
  apply (translate (z := conj z) (p := rp p) h₂).unique
  apply hr.congr_of_eventuallyEq
  have ht : Tendsto (fun t : ℝ => (z+(t:ℂ),p)) (𝓝 0) (𝓝 (z,p)) := by
    have he : Continuous (fun t : ℝ => (z+(t:ℂ),p)) := by fun_prop
    simpa using he.continuousAt.tendsto (x := 0)
  filter_upwards [ht.eventually h] with t he
  simpa only [map_add,Complex.conj_ofReal] using! he

namespace Normal
variable {f : X → ℂ} {k : ℝ} {m : P → ℂ} {H R ψ : X → ℂ}
  (s : Normal f k m H R ψ) (ha : AnalyticAt ℂ f 0) (hc : Reflects f)
include s

theorem m_lim : Tendsto (fun p => m (rp p)) (𝓝 0) (𝓝 0) := by
  have h := s.ap.continuousAt.tendsto.comp rp_lim
  rw [s.center] at h
  exact h

include ha hc in
theorem real_m : ∀ᶠ p in 𝓝 (0:Y), conj (m (rp p)) = m (rp p) := by
  have ht : Tendsto (fun p : Y => (m (rp p),p)) (𝓝 0) (𝓝 0) :=
    s.m_lim.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually (hc.dz ha),rp_lim.eventually s.crit,
    (mirror_lim.comp ht).eventually s.unique] with p h₁ h₂ h₃
  apply h₃
  exact h₁.trans (by rw [h₂,map_zero])

include ha hc in
theorem real_value : ∀ᶠ p in 𝓝 (0:Y), conj (value f m (rp p)) = value f m (rp p) := by
  have ht : Tendsto (fun p : Y => (m (rp p),p)) (𝓝 0) (𝓝 0) :=
    s.m_lim.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually hc,s.real_m ha hc] with p h₁ h₂
  exact h₁.symm.trans (congrArg (fun z => f (z,rp p)) h₂)

end Normal
end HPTBW.Morse
