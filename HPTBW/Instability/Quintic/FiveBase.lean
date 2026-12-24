import HPTBW.Stokes.Existence
import HPTBW.Certificates.Cubic.P3Modes
import HPTBW.Reduction.Schur

/-!
# Matrix entries and the reduced determinant (p = 3)

See `determinant` and `Realizes`.
-/

noncomputable section
open Filter Topology
namespace HPTBW.Five
open Paper
abbrev YType := ℂ → Data.Jet W
def C (Y : YType) (e : ℂ) : ℂ := 1 + e*(Y e).1
def eta (Y : YType) (p : Two) : W := p.1 • (phi + (Y p.1).2.1)
def velN (Y : YType) (p : Two) : W := (C Y p.1)⁻¹ • (p.1 • (phi + (Y p.1).2.2))
def tau (Y : YType) (p : Two) : ℂ := ((C Y p.1)^2)⁻¹
def stat (a : ℝ) (j : ℤ) : ℝ := symbol a j / (c₀ a)^2
def s0 (a : ℝ) := P3.loc a + wave a (P3.loc a)
def q0 (a : ℝ) (j : ℤ) := P3.loc a - 1 - (j:ℝ)

structure Center where
  d : ℝ
  D : ℝ
  f : ℝ
  F : ℝ

def dx (c : Center) (e : ℝ) := c.d * e^2 + c.D * e^4
def dw (c : Center) (e : ℝ) := c.f * e^2 + c.F * e^4
def mu (a : ℝ) (c : Center) (e : ℝ) := 1 - P3.loc a - dx c e
def freqN (a : ℝ) (c : Center) (p : Two) : ℂ :=
  (s0 a:ℂ) + ((c.f:ℂ)*p.1^2 + (c.F:ℂ)*p.1^4) + p.1^5*p.2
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
    (if j = -1 ∨ j = -4 then unpack (h u) j = if j = k then 1 else 0
      else unpack (R u) j = 0)

def entry {a Y c k} (v : Col a Y c k) (j : ℤ) (p : Two) := unpack (v.R p) j
def determinant {a Y c} (l : Col a Y c (-1)) (r : Col a Y c (-4)) (p : Two) :=
  entry l (-1) p * entry r (-4) p - entry l (-4) p * entry r (-1) p

def Realizes (a : ℝ) (Y : YType) (c : Center) : Prop :=
  ∃ l : Col a Y c (-1), ∃ r : Col a Y c (-4),
    ∀ z₀ : ℂ, ∀ᶠ p : ℝ × ℂ in 𝓝 ((0:ℝ),z₀),
      determinant l r (p.1,p.2) = 0 →
      Eigen a (stokes a Y) p.1 (mu a c p.1) (lam a Y c (p.1,p.2))
end HPTBW.Five
