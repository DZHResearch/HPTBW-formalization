import HPTBW.Instability.Quadratic.Sign
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp

/-! Section 4. All coefficients are evaluated on the collision domain (3).
The entries of W include both the direct harmonic and the intermediate mode.
The projection is evaluated before simplification to the polynomial quotient F. -/

noncomputable section
namespace HPTBW

def auxH (x u : ℝ) := 2*x + 3*u^2 - u^3
def auxJ (x u : ℝ) := x*(u^2 - 2*u + 2) + u^2
def Kz (x u : ℝ) := (1-u)*auxH x u / ((x+1)*auxJ x u)
def midD (x u : ℝ) := (1-u)/(x+1)
def Dz (x u : ℝ) := 2*(1-u)*(x+u)^2 / ((x+1)^2*auxJ x u)
def E2 (x u : ℝ) := 3*(u^2*(2-u)^2 + x*(x+2)) / (8*(x+u)^2)

def slopeA (x u : ℝ) := (2-u)/(x+2)
def slopeB (x u : ℝ) := -u/x

def W11 (x u : ℝ) := -(E2 x u - 1/4) + (midD x u + Kz x u)/(4*Dz x u)
def W12 (x u : ℝ) := -E2 x u + (1 + 2*midD x u + Kz x u)/(4*Dz x u)
def W21 (x u : ℝ) := Kz x u/(4*Dz x u)

def commonFactor (x u : ℝ) :=
  (slopeA x u + slopeB x u)*W11 x u + slopeA x u*slopeB x u*W12 x u + W21 x u

/-- Row (1,1/ρ)/2 applied to q W (1,σ)ᵀ, with W₂₂ = W₁₁. -/
def projection (q ρ σ w₁₁ w₁₂ w₂₁ : ℝ) :=
  (q*(w₁₁ + w₁₂*σ) + (1/ρ)*q*(w₂₁ + w₁₁*σ))/2

def Bnm (x u : ℝ) :=
  projection (x+2) (slopeA x u) (slopeB x u) (W11 x u) (W12 x u) (W21 x u)
def Bmn (x u : ℝ) :=
  projection x (slopeB x u) (slopeA x u) (W11 x u) (W12 x u) (W21 x u)

variable {x u : ℝ}

theorem auxJ_pos (hx : 0 < x) (u : ℝ) : 0 < auxJ x u := by
  unfold auxJ
  rw [show u^2 - 2*u + 2 = (u-1)^2 + 1 by ring]
  positivity

theorem gap_eq (hx : 0 < x) (u : ℝ) :
    Kz x u - (midD x u)^2 = Dz x u := by
  have hj := auxJ_pos hx u
  unfold Kz midD Dz
  field_simp
  unfold auxH auxJ
  ring

theorem gap_pos (hx : 0 < x) (hu : 0 < u) (hl : u^2 < x) (hr : x < bound u) :
    0 < Dz x u := by
  have hj := auxJ_pos hx u
  have he : 0 < 1-u := by unfold bound at hr; linarith
  unfold Dz
  positivity

set_option maxHeartbeats 2000000 in
theorem commonFactor_eq_F (hx : 0 < x) (hu : 0 < u) (hl : u^2 < x) (hr : x < bound u) :
    commonFactor x u = F x u := by
  have hj := auxJ_pos hx u
  have he : 0 < 1-u := by unfold bound at hr; linarith
  unfold commonFactor W11 W12 W21 slopeA slopeB Kz midD Dz E2 F
  rw [add_comm u x]
  field_simp
  unfold auxH auxJ N b
  ring

theorem projection_eq {q ρ σ w₁₁ w₁₂ w₂₁ : ℝ} (hρ : ρ ≠ 0) :
    projection q ρ σ w₁₁ w₁₂ w₂₁ =
      q*((ρ+σ)*w₁₁ + ρ*σ*w₁₂ + w₂₁)/(2*ρ) := by
  unfold projection
  field_simp
  ring

theorem projection_formulas (hx : 0 < x) (hu : 0 < u) (hl : u^2 < x) (hr : x < bound u) :
    Bnm x u = (x+2)*F x u/(2*slopeA x u) ∧
    Bmn x u = x*F x u/(2*slopeB x u) := by
  have ht : 0 < 2-u := by unfold bound at hr; linarith
  have ha : 0 < slopeA x u := by unfold slopeA; positivity
  have hb : slopeB x u < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hu) hx
  rw [← commonFactor_eq_F hx hu hl hr]
  unfold Bnm Bmn commonFactor
  rw [projection_eq ha.ne', projection_eq hb.ne, add_comm (slopeB x u) (slopeA x u),
      mul_comm (slopeB x u) (slopeA x u)]
  exact ⟨rfl, rfl⟩

theorem projection_signs (hx : 0 < x) (hu : 0 < u) (hl : u^2 < x) (hr : x < bound u) :
    0 < Bnm x u ∧ Bmn x u < 0 := by
  have he : 0 < 1-u := by unfold bound at hr; linarith
  have ht : 0 < 2-u := by linarith
  have hn := numerator_pos hx hu hl hr
  have hf : 0 < F x u := by unfold F; positivity
  have hb : slopeB x u < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hu) hx
  obtain ⟨en, em⟩ := projection_formulas hx hu hl hr
  rw [en, em]
  constructor
  · unfold slopeA
    positivity
  · exact div_neg_of_pos_of_neg (mul_pos hx hf) (mul_neg_of_pos_of_neg (by norm_num) hb)

theorem projection_normalization {g : ℝ} (hx : 0 < x) (hu : 0 < u)
    (hl : u^2 < x) (hr : x < bound u) :
    2*g*Bnm x u = Sn x u g ∧ 2*g*Bmn x u = Sm x u g := by
  have ht : 0 < 2-u := by unfold bound at hr; linarith
  obtain ⟨en, em⟩ := projection_formulas hx hu hl hr
  rw [en, em]
  unfold slopeA slopeB Sn Sm
  constructor <;> field_simp

theorem projection_product (hx : 0 < x) (hu : 0 < u) (hl : u^2 < x) (hr : x < bound u) :
    Bnm x u * Bmn x u < 0 := by
  obtain ⟨hp, hn⟩ := projection_signs hx hu hl hr
  exact mul_neg_of_pos_of_neg hp hn

theorem auxH_pos (hx : 0 < x) (hu : 0 < u) (hl : u^2 < x) (hr : x < bound u) :
    0 < auxH x u := by
  have he : 0 < 3-u := by unfold bound at hr; linarith
  rw [show auxH x u = 2*x + (3-u)*u^2 by unfold auxH; ring]
  positivity

/-- The two-step addition law fixes T = tanh² α and the two coefficients
needed for the middle mode and the second harmonic. -/
theorem eliminate {T : ℝ} (hx : 0 < x) (hu : 0 < u) (hl : u^2 < x) (hr : x < bound u)
    (hT : 0 < T)
    (hadd : (2-u)^2/(x+2) = (2+(1+T)*(u^2/x))/(1+T+2*T*(u^2/x))) :
    T = (x+u)^2/((1-u)*auxH x u) ∧
    (1+u^2/x)/((x+1)*(1+T*(u^2/x))) = Kz x u ∧
    3*(1+T)/(8*T) = E2 x u := by
  have he : 0 < 1-u := by unfold bound at hr; linarith
  have hh := auxH_pos hx hu hl hr
  have hj := auxJ_pos hx u
  have hden : 0 < 1+T+2*T*(u^2/x) := by positivity
  have hc := (eq_div_iff hden.ne').mp hadd
  have hpoly : 2*(T*((1-u)*auxH x u) - (x+u)^2) =
      x*(x+2)*((2-u)^2/(x+2)*(1+T+2*T*(u^2/x)) - (2+(1+T)*(u^2/x))) := by
    unfold auxH
    field_simp
    ring
  rw [hc, sub_self, mul_zero] at hpoly
  have ht : T = (x+u)^2/((1-u)*auxH x u) := by
    apply (eq_div_iff (mul_pos he hh).ne').mpr
    linarith only [hpoly]
  refine ⟨ht, ?_, ?_⟩
  · rw [ht]
    unfold Kz
    field_simp
    unfold auxH auxJ
    ring
  · rw [ht]
    unfold E2
    field_simp
    unfold auxH
    ring

theorem scaled_projection_product {g : ℝ} (hx : 0 < x) (hu : 0 < u)
    (hl : u^2 < x) (hr : x < bound u) :
    (2*g*Bnm x u)*(2*g*Bmn x u) = -(g^2*x^2*(x+2)^2*(F x u)^2/(u*(2-u))) := by
  obtain ⟨en, em⟩ := projection_normalization (g := g) hx hu hl hr
  rw [en, em]
  have ht : 0 < 2-u := by unfold bound at hr; linarith
  unfold Sn Sm
  field_simp

end HPTBW
