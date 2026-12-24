import HPTBW.Instability.Quintic.FiveJet
import HPTBW.Instability.SixthOrder.SixFix
import HPTBW.Instability.Quadratic.Drift

/-!
# Wave and multiplier coefficients (p = 4)

See `kj` and `kp_deriv`.
-/
noncomputable section
namespace HPTBW.Six
open HPTBW.Five

def u0 (a : ℝ) (j : ℤ) := s0 a / q0 a j
def u2 (a : ℝ) (c : Center) (j : ℤ) := (c.f-u0 a j*c.d)/q0 a j
def u4 (a : ℝ) (c : Center) (j : ℤ) := (c.F-u0 a j*c.D-u2 a c j*c.d)/q0 a j
def u6 (a : ℝ) (c : Center) (j : ℤ) :=
  (c.f6-u0 a j*c.d6-u2 a c j*c.D-u4 a c j*c.d)/q0 a j
def uj (a : ℝ) (c : Center) (j : ℤ) (z : ℂ) (n : ℕ) : ℂ :=
  if n=0 then u0 a j else if n=2 then u2 a c j else if n=4 then u4 a c j
  else if n=6 then (u6 a c j:ℂ) + z/(q0 a j:ℂ) else 0
def shiftedK (a q : ℝ) (x : ℂ) :=
  Complex.tanh ((a:ℂ)*((q:ℂ)+x)) / ((Real.tanh a:ℂ)*((q:ℂ)+x))
def k3 (a q : ℝ) := (dslope (dslope (dslope (shiftedK a q) 0) 0) 0 0).re
def kj (a : ℝ) (c : Center) (j : ℤ) (k2 : ℝ) (n : ℕ) : ℝ :=
  if n=0 then scaledK a (q0 a j) else if n=2 then kp a (q0 a j)*c.d
  else if n=4 then kp a (q0 a j)*c.D + k2*c.d^2
  else if n=6 then kp a (q0 a j)*c.d6 + 2*k2*c.d*c.D + k3 a (q0 a j)*c.d^3 else 0

theorem kp_deriv {a q : ℝ} (ha : 0 < a) (hq : q ≠ 0) : deriv (scaledK a) q = kp a q := by
  have h := ((hasDerivAt_tanh (a*q)).comp q ((hasDerivAt_id' q).const_mul a)).div
    ((hasDerivAt_id' q).const_mul (Real.tanh a)) (mul_ne_zero (tanh_pos ha).ne' hq)
  have ht := tanh_pos ha
  change HasDerivAt (scaledK a) _ q at h
  rw [h.deriv]
  simp only [Function.comp_def,kp,scaledK]
  field_simp
end HPTBW.Six
