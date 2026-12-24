import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Basic

/-!
Creedon, Deconinck & Trichtchenko, Fluids 6 (2021), 136, §§2–4.
Fourier normalization exp(i j θ). No truncation. The target below has no
spectral reduction, sign certificate or perturbation regularity hypotheses.
-/
noncomputable section
open Filter Topology
namespace HPTBW.Paper

abbrev Profile := ℤ → ℝ
abbrev Vector := ℤ → ℂ × ℂ

def conv (f g : Profile) (j : ℤ) := ∑' k : ℤ, f (j-k) * g k
def cross (f : Profile) (g : ℤ → ℂ) (j : ℤ) := ∑' k : ℤ, (f (j-k) : ℂ) * g k

def symbol (α : ℝ) (j : ℤ) : ℝ :=
  if j = 0 then 1 else Real.tanh (α * j) / (α * j)

def c₀ (α : ℝ) := Real.sqrt (Real.tanh α / α)
def ω (α q : ℝ) := (if q < 0 then -1 else 1) * Real.sqrt (α*q*Real.tanh (α*q))
def Ω (α σ q : ℝ) := -α*c₀ α*q + σ * ω α q

structure Stokes where
  η : ℝ → Profile
  u : ℝ → Profile
  c : ℝ → ℝ

/-- Smooth real even profiles, as Fourier coefficients. -/
def SmoothEven (f : Profile) : Prop :=
  (∀ j, f (-j) = f j) ∧ ∀ n : ℕ, Summable (fun j : ℤ => (1 + |(j : ℝ)|)^n * |f j|)

/-- Equations (11)–(12), I₁ = I₂ = 0. -/
def Steady (α e : ℝ) (S : Stokes) : Prop :=
  SmoothEven (S.η e) ∧ SmoothEven (S.u e) ∧ 2 * S.η e 1 = e ∧
  ∀ j, S.c e * S.η e j = S.u e j + conv (S.η e) (S.u e) j ∧
    S.c e * S.u e j = symbol α j * S.η e j + conv (S.u e) (S.u e) j / 2

def small (f : ℝ → Profile) : Prop :=
  Tendsto (fun e => ∑' j : ℤ, |f e j|) (𝓝 0) (𝓝 0)

/-- Small branch at the positive speed. The fundamental Fourier amplitude
is exact. There is no formal expansion or analyticity assumption on the spectrum. -/
def Branch (α : ℝ) (S : Stokes) : Prop :=
  S.c 0 = c₀ α ∧ ContinuousAt S.c 0 ∧ small S.η ∧ small S.u ∧
    ∀ᶠ e in 𝓝 (0:ℝ), Steady α e S

def H1 (v : Vector) : Prop :=
  Summable (fun j : ℤ => (1 + (j : ℝ)^2) * (‖(v j).1‖^2 + ‖(v j).2‖^2))

/-- Equation (20), with derivative on the OUTPUT index in both products. -/
def linearized (α : ℝ) (S : Stokes) (e μ : ℝ) (v : Vector) : Vector := fun j =>
  let q : ℝ := j + μ
  let h := fun k => (v k).1
  let r := fun k => (v k).2
  let a := Complex.I * (α:ℂ) * (q:ℂ)
  (a * (S.c e * h j - r j - cross (S.u e) h j - cross (S.η e) r j),
   a * (S.c e * r j - cross (S.u e) r j) - Complex.I * Real.tanh (α*q) * h j)

def Eigen (α : ℝ) (S : Stokes) (e μ : ℝ) (lam' : ℂ) : Prop :=
  ∃ v : Vector, H1 v ∧ v ≠ 0 ∧ linearized α S e μ v = lam' • v

def Zone (μ : ℝ) : Prop := -(1/2) ≤ μ ∧ μ < 1/2

def Collision (α μ₀ : ℝ) (lam₀ : ℂ) : Prop :=
  Zone μ₀ ∧ lam₀ ≠ 0 ∧ ∃ n m : ℤ, m - n = 2 ∧
    lam₀ = -Complex.I * Ω α 1 (n + μ₀) ∧ lam₀ = -Complex.I * Ω α (-1) (m + μ₀)

/-- Order two, both signs of the amplitude. Normalized limits encode little-o. -/
def Instability (α : ℝ) (S : Stokes) : Prop :=
  ∃ (μ₀ μ₂ : ℝ) (lam₀ lam₂ : ℂ) (μ : ℝ → ℝ) (Λ : ℝ → ℂ),
    Collision α μ₀ lam₀ ∧ 0 < lam₂.re ∧
    Tendsto (fun e => (μ e - μ₀)/e^2) (𝓝[≠] 0) (𝓝 μ₂) ∧
    Tendsto (fun e => (Λ e - lam₀)/(e:ℂ)^2) (𝓝[≠] 0) (𝓝 lam₂) ∧
    Tendsto (fun e => (Λ e).re/e^2) (𝓝[≠] 0) (𝓝 lam₂.re) ∧
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < |e| → |e| < e₀ →
      Zone (μ e) ∧ 0 < (Λ e).re ∧ Eigen α S e (μ e) (Λ e)

/-- The statement includes non-vacuity separately. -/
def P1 : Prop := ∀ α : ℝ, 0 < α →
  (∃ S, Branch α S) ∧ ∀ S, Branch α S → Instability α S
end HPTBW.Paper
