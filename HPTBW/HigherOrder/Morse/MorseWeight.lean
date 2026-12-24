import HPTBW.HigherOrder.Morse.MorseReflect
/-! A continuous real weight for the squared positive growth. -/
noncomputable section
namespace HPTBW.Morse
open Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1200000

def height (f : X → ℂ) (m : P → ℂ) (p : Y) := (value f m (rp p)).re

def branch (a : ℝ) : ℂ := (Real.sqrt a:ℂ) + Complex.I * Real.sqrt (-a)

def target (f : X → ℂ) (m : P → ℂ) (p : Y) : X := (branch (height f m p),rp p)
def upper (f : X → ℂ) (m : P → ℂ) (ψ : X → ℂ) (p : Y) := ψ (target f m p)
def amp (f : X → ℂ) (m : P → ℂ) (R ψ : X → ℂ) (p : Y) :=
  ((R (upper f m ψ p,rp p))⁻¹).re
def weight (f : X → ℂ) (m : P → ℂ) (R ψ : X → ℂ) (p : Y) :=
  amp f m R ψ p ^ 2

@[simp] theorem branch_zero : branch 0 = 0 := by simp [branch]
theorem branch_sq (a : ℝ) : branch a ^ 2 = (a:ℂ) := by
  rcases le_total 0 a with h|h
  · rw [branch,Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr h)]
    simp [← Complex.ofReal_pow,Real.sq_sqrt h]
  · rw [branch,Real.sqrt_eq_zero_of_nonpos h,Complex.ofReal_zero,zero_add,mul_pow,
      Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt (neg_nonneg.mpr h)]
    simp

theorem branch_cont : Continuous branch := by unfold branch; fun_prop

namespace Normal
variable {f : X → ℂ} {k : ℝ} {m : P → ℂ} {H R ψ : X → ℂ}
  (s : Normal f k m H R ψ)
include s

theorem height_zero : height f m 0 = 0 := by simp [height,s.collision]
theorem target_zero : target f m 0 = 0 := by simp [target,s.height_zero]
theorem upper_zero : upper f m ψ 0 = 0 := by simp [upper,s.target_zero,s.inv.zero]
theorem amp_zero : amp f m R ψ 0 = (Real.sqrt k)⁻¹ := by
  unfold amp
  rw [s.upper_zero,rp_zero,show ((0:ℂ),(0:P)) = (0:X) from rfl,s.r0,← Complex.ofReal_inv,
    Complex.ofReal_re]

theorem weight_zero (hk : 0 < k) : weight f m R ψ 0 = 1/k := by
  rw [weight,s.amp_zero,inv_pow,Real.sq_sqrt hk.le,one_div]

theorem height_cont : ∀ᶠ p in 𝓝 (0:Y), ContinuousAt (height f m) p := by
  filter_upwards [rp_lim.eventually s.av.eventually_analyticAt] with p hp
  have ht : ContinuousAt rp p := by unfold rp; fun_prop
  exact Complex.continuous_re.continuousAt.comp (hp.continuousAt.comp ht)

theorem target_cont : ∀ᶠ p in 𝓝 (0:Y), ContinuousAt (target f m) p := by
  filter_upwards [s.height_cont] with p hp
  exact (branch_cont.continuousAt.comp hp).prodMk (show ContinuousAt rp p by unfold rp; fun_prop)

theorem target_lim : Tendsto (target f m) (𝓝 0) (𝓝 0) := by
  have h := s.target_cont.self_of_nhds.tendsto
  rwa [s.target_zero] at h

theorem upper_cont : ∀ᶠ p in 𝓝 (0:Y), ContinuousAt (upper f m ψ) p := by
  filter_upwards [s.target_cont,s.target_lim.eventually s.inv.an.eventually_analyticAt] with p hp hh
  exact hh.continuousAt.comp hp

theorem upper_lim : Tendsto (upper f m ψ) (𝓝 0) (𝓝 0) := by
  have h := s.upper_cont.self_of_nhds.tendsto
  rwa [s.upper_zero] at h

theorem upper_coord_lim :
    Tendsto (fun p => (upper f m ψ p,rp p)) (𝓝 0) (𝓝 0) :=
  s.upper_lim.prodMk_nhds rp_lim

theorem upper_ne (hk : 0 < k) :
    ∀ᶠ p in 𝓝 (0:Y), R (upper f m ψ p,rp p) ≠ 0 := by
  have hn : R 0 ≠ 0 := by rw [s.r0]; exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hk).ne'
  exact s.upper_coord_lim.eventually (s.ar.continuousAt.eventually_ne hn)

theorem amp_cont (hk : 0 < k) : ∀ᶠ p in 𝓝 (0:Y), ContinuousAt (amp f m R ψ) p := by
  filter_upwards [s.upper_coord_lim.eventually s.ar.eventually_analyticAt,
      s.upper_cont,s.upper_ne hk] with p hp hh hn
  have ht : ContinuousAt (fun p => (upper f m ψ p,rp p)) p :=
    hh.prodMk (show ContinuousAt rp p by unfold rp; fun_prop)
  exact Complex.continuous_re.continuousAt.comp ((hp.continuousAt.comp (f := fun p => (upper f m ψ p,rp p)) ht).inv₀ hn)

theorem weight_cont (hk : 0 < k) :
    ∀ᶠ p in 𝓝 (0:Y), ContinuousAt (weight f m R ψ) p :=
  (s.amp_cont hk).mono fun _ hp => hp.pow 2

theorem amp_pos (hk : 0 < k) : ∀ᶠ p in 𝓝 (0:Y), 0 < amp f m R ψ p := by
  have h : 0 < amp f m R ψ 0 := by rw [s.amp_zero]; positivity
  exact (s.amp_cont hk).self_of_nhds.eventually (lt_mem_nhds h)

end Normal
end HPTBW.Morse
