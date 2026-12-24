import HPTBW.Instability.Isola.P2Spectrum
import HPTBW.Instability.Isola.P2Geometry

/-!
# Shape of the reduced unstable region

See `negative_mean` and `shape`.
-/

noncomputable section
open Filter Topology Set
namespace HPTBW.Island
open Paper

theorem negative_mean {α x : ℝ} (ha : 0 < α) (hx : 0 < x) :
    ((-1+deriv (wave α) (x+2)) + (-1-deriv (wave α) x))/2 < 0 := by
  have h := (minus_strictMono ha).monotoneOn.derivWithin_nonneg (x := x+2)
  rw [derivWithin_of_mem_nhds (Ioi_mem_nhds (by linarith : 1 < x+2))] at h
  have hd := (differentiableAt_of_deriv_ne_zero
    (wave_deriv_pos ha (by linarith : 0 < x+2)).ne').hasDerivAt
  rw [((hasDerivAt_id' _).fun_sub hd).deriv] at h
  linarith [wave_deriv_pos ha hx]

theorem shape {α x a d : ℝ} {A : Two → Mat} (ha : 0 < α) (hx : 0 < x)
    (hc : physicalN α x * physicalM α x < 0)
    (hol : ∀ t : ℝ, AnalyticAt ℂ A (0,t))
    (base : ∀ (t : ℝ) (v : Two), A (0,t) v =
      (((a+t*(-1+deriv (wave α) (x+2)):ℝ):ℂ)*v.1 + (physicalN α x:ℂ)*v.2,
        (physicalM α x:ℂ)*v.1 + ((d+t*(-1-deriv (wave α) x):ℝ):ℂ)*v.2)) :
    let k := ((-1+deriv (wave α) (x+2))-(-1-deriv (wave α) x))/2
    let B := ((-1+deriv (wave α) (x+2))+(-1-deriv (wave α) x))/2
    let ν := drift α x a d
    let C := Real.sqrt (-(physicalN α x * physicalM α x))
    Shape ν (C/k) (a+ν*(-1+deriv (wave α) (x+2))) B C
      (fun p => (tr (A (realPt p))).re) (fun p => (disc (A (realPt p))).re) := by
  intro k B ν C
  have hk : 0 < k := half_pos (detuning_pos ha hx)
  have hC : 0 < C := Real.sqrt_pos.mpr (neg_pos.mpr hc)
  have hv := drift_eq ha hx a d
  have he : C^2 = -(physicalN α x * physicalM α x) := Real.sq_sqrt (neg_pos.mpr hc).le
  let l := -1+deriv (wave α) (x+2)
  let r := -1-deriv (wave α) x
  change a + ν*l = d + ν*r at hv
  refine ⟨div_pos hC hk,negative_mean ha hx,hC,
    fun t => realAnalytic (analyticTrace (hol t)).1,
    fun t => realAnalytic (analyticTrace (hol t)).2,?_,?_⟩
  · intro t
    have h : tr (A (realPt (0,t))) = (((a+t*l+d+t*r)/2:ℝ):ℂ) := by
      simp only [realPt,Complex.ofReal_zero,tr,base,Blocks.e₁,Blocks.e₂,mul_one,
        mul_zero,add_zero,zero_add,l,r]
      push_cast
      ring
    rw [h,Complex.ofReal_re]
    change _ = a+ν*l+(l+r)/2*(t-ν)
    linarith only [hv]
  · intro t
    have h : disc (A (realPt (0,t))) =
        ((-((a+t*l-(d+t*r))/2)^2-physicalN α x*physicalM α x:ℝ):ℂ) := by
      simp only [realPt,Complex.ofReal_zero,disc,base,Blocks.e₁,Blocks.e₂,mul_one,
        mul_zero,add_zero,zero_add,l,r]
      push_cast
      ring
    rw [h,Complex.ofReal_re]
    have hu : (a+t*l-(d+t*r))/2 = (t-ν)*k := by
      change _ = (t-ν)*((l-r)/2)
      linarith only [hv]
    rw [hu,show physicalN α x*physicalM α x = -C^2 by linarith only [he]]
    field_simp
    ring
end HPTBW.Island
