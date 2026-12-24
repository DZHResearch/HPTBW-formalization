import HPTBW.Instability.SixthOrder.SixOpGap
import HPTBW.Instability.SixthOrder.SixData
import HPTBW.Instability.Quintic.FiveJet
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-! Complex extensions of the Fourier symbols along a sextic center. -/
noncomputable section
namespace HPTBW.Six
open HPTBW.Five

def deltaC (d D E : ℝ) (p : Two) := (d:ℂ)*p.1^2 + (D:ℂ)*p.1^4 + (E:ℂ)*p.1^6

def uSym (a : ℝ) (c : Center) (j : ℤ) (p : Two) : ℂ :=
  freqN a c p / ((q0 a j:ℂ) + deltaC c.d c.D c.d6 p)

def kk (a q : ℝ) := (dslope (dslope (shiftedK a q) 0) 0 0).re

def kSym (a : ℝ) (c : Center) (j : ℤ) (p : Two) : ℂ :=
  shiftedK a (q0 a j) (deltaC c.d c.D c.d6 p)

theorem uSym_real (a : ℝ) (c : Center) (j : ℤ) (e : ℝ) (z : ℂ) :
    uSym a c j ((e:ℂ),z) = freqN a c ((e:ℂ),z) / ((q0 a j + dx c e:ℝ):ℂ) := by
  simp [uSym,deltaC,dx]

theorem shiftedK_real (a q e : ℝ) : shiftedK a q e = (scaledK a (q+e):ℂ) := by
  simp [shiftedK,scaledK]

theorem kSym_real (a : ℝ) (c : Center) (j : ℤ) (e : ℝ) (z : ℂ) :
    kSym a c j ((e:ℂ),z) = (scaledK a (q0 a j + dx c e):ℂ) := by
  rw [← shiftedK_real]
  simp [kSym,deltaC,dx]

theorem deltaC_an (d D E : ℝ) (z : ℂ) : AnalyticAt ℂ (deltaC d D E) (0,z) := by
  have h : AnalyticAt ℂ Prod.fst ((0,z):Two) := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
  exact ((analyticAt_const.mul (h.pow 2)).add (analyticAt_const.mul (h.pow 4))).add (analyticAt_const.mul (h.pow 6))

theorem freqN_an (a : ℝ) (c : Center) (z : ℂ) : AnalyticAt ℂ (freqN a c) (0,z) := by
  have h : AnalyticAt ℂ Prod.fst ((0,z):Two) := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
  have k : AnalyticAt ℂ Prod.snd ((0,z):Two) := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _
  exact ((analyticAt_const.add ((analyticAt_const.mul (h.pow 2)).add (analyticAt_const.mul (h.pow 4)))).add (analyticAt_const.mul (h.pow 6))).add ((h.pow 6).mul k)

theorem uSym_an {a : ℝ} (ha : 0 < a) (hx : P4.loc a ∈ Set.Ioo (1:ℝ) (3/2)) (c : Center) (j : ℤ) (z : ℂ) :
    AnalyticAt ℂ (uSym a c j) (0,z) := by
  exact (freqN_an a c z).div (analyticAt_const.add (deltaC_an c.d c.D c.d6 z))
    (by simp [deltaC,q_ne ha hx j])

theorem shiftedK_an {a q : ℝ} (ha : 0 < a) (hq : q ≠ 0) :
    AnalyticAt ℂ (shiftedK a q) 0 := by
  have h : AnalyticAt ℂ (fun x : ℂ => (q:ℂ)+x) 0 := analyticAt_const.add analyticAt_id
  have g : AnalyticAt ℂ (fun x : ℂ => (a:ℂ)*((q:ℂ)+x)) 0 := analyticAt_const.mul h
  have hc : Complex.cosh ((a:ℂ)*((q:ℂ)+0)) ≠ 0 := by
    rw [add_zero,← Complex.ofReal_mul,← Complex.ofReal_cosh]
    exact_mod_cast (Real.cosh_pos (a*q)).ne'
  unfold shiftedK
  simp only [Complex.tanh_eq_sinh_div_cosh]
  have hs : AnalyticAt ℂ (fun x : ℂ => Complex.sinh ((a:ℂ)*((q:ℂ)+x))) 0 :=
    (g.cexp.sub g.neg.cexp).div analyticAt_const (by norm_num)
  have ht : AnalyticAt ℂ (fun x : ℂ => Complex.cosh ((a:ℂ)*((q:ℂ)+x))) 0 :=
    (g.cexp.add g.neg.cexp).div analyticAt_const (by norm_num)
  exact (hs.div ht hc).div
    (analyticAt_const.mul h) (by simp [hq,(tanh_pos ha).ne',-Complex.ofReal_tanh])

theorem kSym_an {a : ℝ} (ha : 0 < a) (hx : P4.loc a ∈ Set.Ioo (1:ℝ) (3/2)) (c : Center) (j : ℤ) (z : ℂ) :
    AnalyticAt ℂ (kSym a c j) (0,z) := by
  have h : AnalyticAt ℂ (shiftedK a (q0 a j)) (deltaC c.d c.D c.d6 (0,z)) := by
    simpa [deltaC] using shiftedK_an ha (q_ne ha hx j)
  exact h.comp (deltaC_an c.d c.D c.d6 z)

end HPTBW.Six
