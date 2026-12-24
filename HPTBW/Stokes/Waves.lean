import HPTBW.Analysis.Fixed
import Mathlib.Analysis.Analytic.Constructions

/-!
# Analytic solution of the wave equations

See `analytic_G` and `solve`.
-/

noncomputable section
open Filter Topology
namespace HPTBW
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Normalized Stokes profile data. In application μ extracts the average
of modes ±1, R inverts 1-K off those modes and B is weighted convolution. -/
structure Data (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  φ : E
  R : E →L[ℂ] E
  B : E →L[ℂ] E →L[ℂ] E
  μ : E →L[ℂ] ℂ

namespace Data
abbrev Jet (E : Type*) := ℂ × E × E
variable (T : Data E)

def lhs (y : Jet E) := T.B (T.φ + y.2.1) (T.φ + y.2.2) - y.1 • (T.φ + y.2.1)
def rhs (y : Jet E) := (1/2:ℂ) • T.B (T.φ + y.2.2) (T.φ + y.2.2) - y.1 • (T.φ + y.2.2)
def f (y : Jet E) := T.R (T.lhs y + T.rhs y)
def g (y : Jet E) := T.f y - T.lhs y

/-- The first component enforces solvability at the fundamental.
At a fixed point y=e•(l,f,g), d=1+e²l, η=eφ+e²f, U=eφ+e²g. -/
def speed (y : Jet E) : ℂ :=
  let u := T.φ + y.2.2
  T.μ (T.B (T.f y) u + T.B T.φ (T.g y) +
    (1/2:ℂ) • (T.B (T.g y) u + T.B T.φ (T.g y)) -
    y.1 • (T.f y + T.g y))

def G (y : Jet E) : Jet E := (T.speed y,T.f y,T.g y)

theorem analytic_G (p : Jet E) : AnalyticAt ℂ T.G p := by
  have ha : AnalyticAt ℂ (fun y : Jet E => y.1) p :=
    (ContinuousLinearMap.fst ℂ ℂ (E × E)).analyticAt _
  have hb : AnalyticAt ℂ (fun y : Jet E => y.2) p :=
    (ContinuousLinearMap.snd ℂ ℂ (E × E)).analyticAt _
  have hc : AnalyticAt ℂ (fun y : Jet E => T.φ) p := analyticAt_const
  have hu := hc.add (((ContinuousLinearMap.fst ℂ E E).analyticAt _).comp hb)
  have hv := hc.add (((ContinuousLinearMap.snd ℂ E E).analyticAt _).comp hb)
  have half : AnalyticAt ℂ (fun _ : Jet E => (1/2:ℂ)) p := analyticAt_const
  have prod {F H : Jet E → E} (hF : AnalyticAt ℂ F p) (hH : AnalyticAt ℂ H p) :
      AnalyticAt ℂ (fun y => T.B (F y) (H y)) p :=
    (T.B.analyticAt_bilinear _).comp₂ hF hH
  have hl : AnalyticAt ℂ T.lhs p := (prod hu hv).sub (ha.smul hu)
  have hr : AnalyticAt ℂ T.rhs p := (half.smul (prod hv hv)).sub (ha.smul hv)
  have hf : AnalyticAt ℂ T.f p := (T.R.analyticAt _).comp (hl.add hr)
  have hg : AnalyticAt ℂ T.g p := hf.sub hl
  have hs : AnalyticAt ℂ T.speed p := (T.μ.analyticAt _).comp
    ((((prod hf hv).add (prod hc hg)).add
      (half.smul ((prod hg hv).add (prod hc hg)))).sub (ha.smul (hf.add hg)))
  exact hs.prod (hf.prod hg)

theorem solve [CompleteSpace E] :
    ∃ y : ℂ → Jet E, AnalyticAt ℂ y 0 ∧ y 0 = 0 ∧
    (∀ᶠ e in 𝓝 (0:ℂ), y e = e • T.G (y e)) ∧
    ∀ᶠ p : ℂ × Jet E in 𝓝 (0,0), p.2 = p.1 • T.G p.2 → p.2 = y p.1 := by
  have hp : AnalyticAt ℂ (fun p : ℂ × Jet E => p.2) (0,0) :=
    (ContinuousLinearMap.snd ℂ ℂ (Jet E)).analyticAt _
  exact fixed_germ (fun p => T.G p.2) ((T.analytic_G _).comp hp)
end Data
end HPTBW
