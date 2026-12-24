import HPTBW.Stokes.Waves
import Mathlib.Tactic.Module

/-!
# Linear and quadratic terms in the wave equations

See `linear_part` and `second`.
-/

noncomputable section
namespace HPTBW.Data
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (T : Data E)
variable {e : ℂ} {y : Jet E}

def surface (e : ℂ) (y : Jet E) := e • (T.φ + y.2.1)
def flow (e : ℂ) (y : Jet E) := e • (T.φ + y.2.2)

theorem balance (hφ : T.μ T.φ = 1/2) (hφ₂ : T.μ (T.B T.φ T.φ) = 0)
    (hy : y = e • T.G y) : T.μ (T.lhs y + T.rhs y) = 0 := by
  have hd : y.1 = e * T.speed y := congrArg Prod.fst hy
  have hf : y.2.1 = e • T.f y := congrArg (fun t : Jet E => t.2.1) hy
  have hg : y.2.2 = e • T.g y := congrArg (fun t : Jet E => t.2.2) hy
  have hh : T.lhs y + T.rhs y =
      T.B T.φ T.φ + (1/2:ℂ) • T.B T.φ T.φ - y.1 • (T.φ + T.φ) +
      e • (T.B (T.f y) (T.φ+y.2.2) + T.B T.φ (T.g y) +
      (1/2:ℂ) • (T.B (T.g y) (T.φ+y.2.2) + T.B T.φ (T.g y)) -
      y.1 • (T.f y + T.g y)) := by
    unfold lhs rhs
    rw [hf,hg]
    simp only [map_add, map_smul, add_apply,
      smul_apply]
    module
  rw [hh, map_add, map_smul]
  change _ + e * T.speed y = 0
  rw [← hd]
  simp only [map_sub, map_add, map_smul, hφ, hφ₂, smul_eq_mul]
  ring

theorem first (hy : y = e • T.G y) :
    (1 + e*y.1) • T.surface e y =
     T.flow e y + T.B (T.surface e y) (T.flow e y) := by
  have hf : y.2.1 = e • T.f y := congrArg (fun t : Jet E => t.2.1) hy
  have hg : y.2.2 = e • T.g y := congrArg (fun t : Jet E => t.2.2) hy
  unfold surface flow
  rw [map_smul,map_smul,smul_apply]
  have heq : y.2.2 = y.2.1 - e • T.lhs y := by
    rw [hg,g,smul_sub,← hf]
  have h : e • y.2.2 = e • (y.2.1 - e • T.lhs y) := congrArg (e • ·) heq
  unfold lhs at h
  rw [smul_add e T.φ y.2.2,h]
  module

theorem linear_part (hy : y = e • T.G y) :
    T.flow e y = T.surface e y - e^2 • T.lhs y := by
  have hf : y.2.1 = e • T.f y := congrArg (fun t : Jet E => t.2.1) hy
  have hg : y.2.2 = e • T.g y := congrArg (fun t : Jet E => t.2.2) hy
  unfold surface flow
  rw [hf,hg,g]
  module

theorem second (hy : y = e • T.G y) :
    (1 + e*y.1) • T.flow e y =
      T.surface e y - e^2 • (T.lhs y + T.rhs y) +
      (1/2:ℂ) • T.B (T.flow e y) (T.flow e y) := by
  have h := T.linear_part hy
  unfold flow at h ⊢
  unfold rhs
  rw [map_smul,map_smul,smul_apply]
  rw [add_smul,one_smul]
  conv_lhs => lhs; rw [h]
  module
end HPTBW.Data
