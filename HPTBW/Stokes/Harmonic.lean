import HPTBW.Instability.Quadratic.Coupling
import HPTBW.Foundations.Resonance

/-! From the physical symbol and second harmonic to the projected couplings. -/

noncomputable section
namespace HPTBW

def scaledK (α q : ℝ) := Real.tanh (α*q)/(Real.tanh α*q)
def harmonicE (α : ℝ) := 3*(1+(Real.tanh α)^2)/(8*(Real.tanh α)^2)

variable {α x : ℝ}

private theorem tanh_add_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.tanh (a+b) = (Real.tanh a + Real.tanh b)/(1+Real.tanh a * Real.tanh b) := by
  have h : 0 < 1 + Real.tanh a * Real.tanh b := by
    have := tanh_pos ha
    have := tanh_pos hb
    positivity
  apply (eq_div_iff h.ne').mpr
  simp only [Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos a).ne', (Real.cosh_pos b).ne', (Real.cosh_pos (a+b)).ne']
  rw [Real.cosh_add, Real.sinh_add]
  ring

private theorem tanh_step (hα : 0 < α) (hx : 0 < x) :
    Real.tanh (α*(x+1))/Real.tanh α =
      (1+Real.tanh (α*x)/Real.tanh α)/(1+(Real.tanh α)^2*(Real.tanh (α*x)/Real.tanh α)) := by
  have ht := tanh_pos hα
  have hr := tanh_pos (mul_pos hα hx)
  rw [mul_add, mul_one, tanh_add_pos (mul_pos hα hx) hα]
  field_simp
  ring

theorem scaledK_two (hα : 0 < α) : scaledK α 2 = 1/(1+(Real.tanh α)^2) := by
  have ht := tanh_pos hα
  unfold scaledK
  rw [mul_two, tanh_add_pos hα hα]
  field_simp
  ring

/-- Solve both order-two steady-state coefficient equations (4). -/
theorem harmonic_iff (hα : 0 < α) (E V : ℝ) :
    (V = E - 1/4 ∧ V = scaledK α 2*E + 1/8) ↔
      (E = harmonicE α ∧ V = harmonicE α - 1/4) := by
  have ht := tanh_pos hα
  rw [scaledK_two hα]
  unfold harmonicE
  constructor
  · rintro ⟨rfl, hv⟩
    field_simp at hv
    have he : E = 3*(1+(Real.tanh α)^2)/(8*(Real.tanh α)^2) := by
      field_simp
      linarith only [hv]
    exact ⟨he, by rw [he]⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    field_simp
    ring

theorem eliminate_at_collision (hα : 0 < α) (hx : 0 < x)
    (he : wave α x + wave α (x+2) = 2)
    (hl : (wave α x)^2 < x) (hr : x < bound (wave α x)) :
    scaledK α (x+1) = Kz x (wave α x) ∧ harmonicE α = E2 x (wave α x) := by
  have ht := tanh_pos hα
  have hu := wave_pos hα hx
  have hy : 0 < x+2 := by positivity
  have hz : 0 < x+1 := by positivity
  have er : (wave α x)^2/x = Real.tanh (α*x)/Real.tanh α := by
    rw [wave_sq hα hx]
    field_simp
  have el : (2-wave α x)^2/(x+2) = Real.tanh (α*(x+2))/Real.tanh α := by
    rw [show 2-wave α x = wave α (x+2) by linarith, wave_sq hα hy]
    field_simp
  have hadd : (2-wave α x)^2/(x+2) =
      (2+(1+(Real.tanh α)^2)*((wave α x)^2/x))/(1+(Real.tanh α)^2+
        2*(Real.tanh α)^2*((wave α x)^2/x)) := by
    rw [el, show x+2 = x+1+1 by ring, tanh_step hα hz, tanh_step hα hx, ← er]
    field_simp
    ring
  obtain ⟨_, hk, hE⟩ := eliminate hx hu hl hr (pow_pos ht 2) hadd
  refine ⟨?_, hE⟩
  unfold scaledK
  rw [div_mul_eq_div_div, tanh_step hα hx, ← er, div_div, mul_comm _ (x+1)]
  exact hk

/-- Action of sI - H₀ at the intermediate mode z = x+1. -/
def middleOperator (x u K : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  ((x+u)*v.1 - (x+1)*(v.1-v.2), (x+u)*v.2 - (x+1)*(-K*v.1+v.2))

def middleGreen (x u K : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  let den := (x+1)*(K-(midD x u)^2)
  ((midD x u*v.1+v.2)/den, (K*v.1+midD x u*v.2)/den)

theorem middle_inverse {u K : ℝ} (hx : 0 < x) (hd : 0 < K-(midD x u)^2)
    (v : ℝ × ℝ) :
    middleOperator x u K (middleGreen x u K v) = v ∧
    middleGreen x u K (middleOperator x u K v) = v := by
  constructor <;> apply Prod.ext <;> simp only [middleOperator, middleGreen] <;>
    field_simp <;> unfold midD <;> field_simp <;> ring

/-- The multiplier q on each block is the *output* wave number. -/
def firstMode (q : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (-q*(v.1+v.2)/2, -q*v.2/2)

def secondMode (q E V : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (-q*(V*v.1+E*v.2), -q*V*v.2)

/-- Project the sum H₂ rσ + H₁ G H₁ rσ by the row (1,1/ρ)/2. -/
def modeCoupling (x u K E V q ρ σ : ℝ) :=
  let direct := secondMode q E V (1,σ)
  let via := firstMode q (middleGreen x u K (firstMode (x+1) (1,σ)))
  ((direct.1+via.1) + (1/ρ)*(direct.2+via.2))/2

theorem modeCoupling_eq {u : ℝ} (hx : 0 < x) (hu : 0 < u)
    (hl : u^2 < x) (hr : x < bound u) (q ρ σ : ℝ) :
    modeCoupling x u (Kz x u) (E2 x u) (E2 x u-1/4) q ρ σ =
    projection q ρ σ (W11 x u) (W12 x u) (W21 x u) := by
  have hd := gap_pos hx hu hl hr
  simp only [modeCoupling, firstMode, secondMode, middleGreen, gap_eq hx, projection,
    W11, W12, W21]
  field_simp
  ring

def physicalN (α x : ℝ) :=
  let u := wave α x
  modeCoupling x u (scaledK α (x+1)) (harmonicE α) (harmonicE α-1/4)
    (x+2) (slopeA x u) (slopeB x u)

def physicalM (α x : ℝ) :=
  let u := wave α x
  modeCoupling x u (scaledK α (x+1)) (harmonicE α) (harmonicE α-1/4)
    x (slopeB x u) (slopeA x u)

theorem physical_projections (hα : 0 < α) (hx : 0 < x)
    (he : wave α x + wave α (x+2) = 2)
    (hl : (wave α x)^2 < x) (hr : x < bound (wave α x)) :
    physicalN α x = Bnm x (wave α x) ∧ physicalM α x = Bmn x (wave α x) := by
  obtain ⟨hk, hE⟩ := eliminate_at_collision hα hx he hl hr
  simp only [physicalN, physicalM, hk, hE, modeCoupling_eq hx (wave_pos hα hx) hl hr,
    Bnm, Bmn, and_self]

/-- For each depth, the collision, the order-two coefficient equations, both
inverse identities on the whole intermediate block, and the projected signs
hold at the same x. This is a statement about the finite coupling calculation. -/
theorem physical_signs (hα : 0 < α) :
    ∃ x : ℝ, 0 < x ∧ x < 1/2 ∧ wave α x + wave α (x+2) = 2 ∧
      harmonicE α - 1/4 = scaledK α 2 * harmonicE α + 1/8 ∧
      (∀ v : ℝ × ℝ, let L := middleOperator x (wave α x) (scaledK α (x+1))
                    let G := middleGreen x (wave α x) (scaledK α (x+1))
                    L (G v) = v ∧ G (L v) = v) ∧
      0 < physicalN α x ∧ physicalM α x < 0 ∧
      physicalN α x * physicalM α x < 0 := by
  obtain ⟨x, hx, hx', he, hu, hl, hr⟩ := resonance hα
  have hv := ((harmonic_iff hα (harmonicE α) (harmonicE α-1/4)).mpr ⟨rfl, rfl⟩).2
  refine ⟨x, hx, hx', he, hv, ?_, ?_⟩
  · have hk := (eliminate_at_collision hα hx he hl hr).1
    intro v
    apply middle_inverse hx
    rw [hk, gap_eq hx]
    exact gap_pos hx hu hl hr
  · obtain ⟨en, em⟩ := physical_projections hα hx he hl hr
    rw [en, em]
    obtain ⟨hn, hm⟩ := projection_signs hx hu hl hr
    exact ⟨hn, hm, mul_neg_of_pos_of_neg hn hm⟩

end HPTBW
