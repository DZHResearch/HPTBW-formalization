import HPTBW.Instability.Quintic.FiveBase
import HPTBW.Certificates.Quartic.P4Location

/-!
# Matrix entries and the reduced determinant (p = 4)

See `determinant` and `Realizes`.
-/
noncomputable section
open Filter Topology
namespace HPTBW.Six
open Paper Five
def s0 (a : ℝ) := P4.loc a + wave a (P4.loc a)
def q0 (a : ℝ) (j : ℤ) := P4.loc a - 1 - (j:ℝ)

structure Center where
  d : ℝ
  D : ℝ
  f : ℝ
  F : ℝ
  d6 : ℝ
  f6 : ℝ

def dx (c : Center) (e : ℝ) := c.d * e^2 + c.D * e^4 + c.d6 * e^6
def dw (c : Center) (e : ℝ) := c.f * e^2 + c.F * e^4 + c.f6 * e^6
def mu (a : ℝ) (c : Center) (e : ℝ) := 1 - P4.loc a - dx c e
def freqN (a : ℝ) (c : Center) (p : Two) : ℂ :=
  (s0 a:ℂ) + ((c.f:ℂ)*p.1^2 + (c.F:ℂ)*p.1^4) + (c.f6:ℂ)*p.1^6 + p.1^6*p.2
def lam (a : ℝ) (Y : YType) (c : Center) (p : Two) : ℂ :=
  -Complex.I * (scale a:ℂ) * C Y p.1 * freqN a c p

/-- h and r are surface and velocity divided by c. The output is the residual
of the second row, including at both retained modes. -/
structure Col (a : ℝ) (Y : YType) (c : Center) (k : ℤ) where
  h : Two → W
  r : Two → W
  R : Two → W
  ah : ∀ z, AnalyticAt ℂ h (0,z)
  ar : ∀ z, AnalyticAt ℂ r (0,z)
  aR : ∀ z, AnalyticAt ℂ R (0,z)
  eqn : ∀ z₀ : ℂ, ∀ᶠ p : ℝ × ℂ in 𝓝 ((0:ℝ),z₀), ∀ j : ℤ,
    let u : Two := (p.1,p.2)
    let q := q0 a j + dx c p.1
    let b := 1 - freqN a c u / (q:ℂ)
    (unpack (r u) j + unpack (wc (eta Y u) (r u)) j =
      b * unpack (h u) j - unpack (wc (velN Y u) (h u)) j) ∧
    (unpack (R u) j = tau Y u * (scaledK a q:ℂ) * unpack (h u) j -
      b * unpack (r u) j + unpack (wc (velN Y u) (r u)) j) ∧
    (if j = -1 ∨ j = -5 then unpack (h u) j = if j = k then 1 else 0
      else unpack (R u) j = 0)

def entry {a Y c k} (v : Col a Y c k) (j : ℤ) (p : Two) := unpack (v.R p) j
def determinant {a Y c} (l : Col a Y c (-1)) (r : Col a Y c (-5)) (p : Two) :=
  entry l (-1) p * entry r (-5) p - entry l (-5) p * entry r (-1) p

def Realizes (a : ℝ) (Y : YType) (c : Center) : Prop :=
  ∃ l : Col a Y c (-1), ∃ r : Col a Y c (-5),
    ∀ z₀ : ℂ, ∀ᶠ p : ℝ × ℂ in 𝓝 ((0:ℝ),z₀),
      determinant l r (p.1,p.2) = 0 →
      Eigen a (stokes a Y) p.1 (mu a c p.1) (lam a Y c (p.1,p.2))
end HPTBW.Six
