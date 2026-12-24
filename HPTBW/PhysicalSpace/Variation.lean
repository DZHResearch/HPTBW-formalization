import HPTBW.Fourier.CircleBase

/-!
# First variations and the Bloch rule

See `variations` and `bloch_rule`.
-/
noncomputable section
namespace HPTBW.Physical

def flux₁ (c : ℝ) (η u : Fn) := (c:ℂ) • η - u - η*u
def flux₂ (c : ℝ) (u : Fn) := (c:ℂ) • u - (2:ℂ)⁻¹ • (u*u)
def var₁ (c : ℝ) (η u h r : Fn) := (c:ℂ) • h - r - u*h - η*r
def var₂ (c : ℝ) (u r : Fn) := (c:ℂ) • r - u*r

theorem variations (c : ℝ) (η u h r : Fn) :
    HasDerivAt (fun t : ℂ => flux₁ c (η+t • h) (u+t • r)) (var₁ c η u h r) 0 ∧
    HasDerivAt (fun t : ℂ => flux₂ c (u+t • r)) (var₂ c u r) 0 := by
  have line (a b : Fn) : HasDerivAt (fun t : ℂ => a+t • b) b 0 := by
    simpa using (((hasDerivAt_id' (0:ℂ)).smul_const b).const_add a)
  constructor
  · convert ((((line η h).const_smul (c:ℂ)).sub (line u r)).sub
      ((line η h).mul (line u r))) using 1 <;> try rfl
    simp only [var₁, zero_smul, add_zero]
    ring
  · convert (((line u r).const_smul (c:ℂ)).sub
      (((line u r).mul (line u r)).const_smul (2:ℂ)⁻¹)) using 1 <;> try rfl
    ext x
    simp [var₂]
    ring

theorem bloch_rule {f g : Fn} (hd : D f g) (μ x : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * μ * t) * f (t : Circle))
      (Complex.exp (Complex.I * μ * x) * (g (x : Circle) +
        Complex.I * μ * f (x : Circle))) x := by
  have h := ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * μ)).cexp
  convert h.mul (hd x) using 1 <;> try rfl
  simp
  ring
end HPTBW.Physical
