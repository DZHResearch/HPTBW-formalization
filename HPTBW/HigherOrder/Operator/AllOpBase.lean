import HPTBW.HigherOrder.Operator.AllOpGap
import HPTBW.Instability.Quintic.FiveWaveAn

/-! Three complex variables: amplitude, Bloch detuning, frequency detuning.
The equations are evaluated at a real Bloch parameter and a complex
frequency. Velocity is scaled by the actual wave speed. -/
noncomputable section
open Filter Topology
namespace HPTBW.AllOp
open Paper Five

abbrev Point := ℂ × ℂ × ℂ
abbrev RealPt := ℝ × ℝ × ℂ
def embed (u : RealPt) : Point := (u.1,u.2.1,u.2.2)
def ep (u : Point) : Two := (u.1,0)
def q (x : ℝ) (u : RealPt) (j : ℤ) : ℝ := x+u.2.1-j
def freq (a x : ℝ) (u : Point) : ℂ := ((x+wave a x:ℝ):ℂ) + u.2.2
def Q (x : ℝ) (u : RealPt) (j : ℤ) : ℂ := (q x u j:ℂ)/(weight j:ℂ)
def U (a x : ℝ) (u : RealPt) (j : ℤ) : ℂ :=
  (freq a x (embed u) - (q x u j:ℂ))/(weight j:ℂ)
def K (a x : ℝ) (Y : YType) (u : RealPt) (j : ℤ) : ℂ :=
  tau Y (ep (embed u)) * (Real.tanh (a*q x u j):ℂ) / (Real.tanh a:ℂ) / (weight j:ℂ)

structure Col (p : ℕ) (a x : ℝ) (Y : YType) (k : ℤ) where
  h : Point → W
  r : Point → W
  R : Point → W
  ah : AnalyticAt ℂ h 0
  ar : AnalyticAt ℂ r 0
  aR : AnalyticAt ℂ R 0
  eqn : ∀ᶠ u : RealPt in 𝓝 0, ∀ j : ℤ,
    let v := embed u
    let V := velN Y (ep v)
    let H := eta Y (ep v)
    (U a x u j * unpack (h v) j + Q x u j *
      (unpack (r v) j + unpack (wc V (h v)) j + unpack (wc H (r v)) j) = 0) ∧
    (unpack (R v) j = K a x Y u j * unpack (h v) j +
      U a x u j * unpack (r v) j + Q x u j * unpack (wc V (r v)) j) ∧
    (if j = 0 ∨ j = -(p:ℤ) then unpack (h v) j = if j = k then 1 else 0
      else unpack (R v) j = 0)

def entry {p a x Y k} (v : Col p a x Y k) (j : ℤ) (u : Point) := unpack (v.R u) j
def determinant {p a x Y} (l : Col p a x Y 0) (r : Col p a x Y (-(p:ℤ))) (u : Point) :=
  entry l 0 u * entry r (-(p:ℤ)) u - entry l (-(p:ℤ)) u * entry r 0 u

def lam (a x : ℝ) (Y : YType) (u : Point) : ℂ :=
  -Complex.I * (scale a:ℂ) * C Y u.1 * freq a x u
end HPTBW.AllOp
