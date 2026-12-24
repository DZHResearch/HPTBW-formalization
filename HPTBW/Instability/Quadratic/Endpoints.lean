import HPTBW.Stokes.Harmonic

/-! The two resonant blocks of sI - H₀. The complement is the kernel
of the left eigenvector (ρ,1), with no orthogonality assumption. -/

noncomputable section
namespace HPTBW

def pencil (α x : ℝ) (j : ℤ) (v : ℂ × ℂ) : ℂ × ℂ :=
  let q := x-(j:ℝ)
  let d := x+wave α x-q
  ((d:ℂ)*v.1+(q:ℂ)*v.2, ((Real.tanh (α*q)/Real.tanh α : ℝ):ℂ)*v.1+(d:ℂ)*v.2)

def Endpoint (α x : ℝ) (j : ℤ) (ρ : ℝ) : Prop :=
  ρ ≠ 0 ∧ pencil α x j (1, (ρ:ℂ)) = 0 ∧
  (∀ v, pencil α x j v = 0 ↔ v.2 = (ρ:ℂ)*v.1) ∧
  (∀ v, (ρ:ℂ)*(pencil α x j v).1 + (pencil α x j v).2 = 0) ∧
  (∀ f : ℂ × ℂ, (ρ:ℂ)*f.1 + f.2 = 0 →
    ∃! v : ℂ × ℂ, pencil α x j v = f ∧ (ρ:ℂ)*v.1 + v.2 = 0)

variable {α x ρ q : ℝ} {j : ℤ}

private theorem endpoint_of_factor (hq : 0 < q) (hρ : ρ ≠ 0)
    (h : ∀ v, pencil α x j v =
      ((q:ℂ)*(v.2-(ρ:ℂ)*v.1), -(ρ:ℂ)*((q:ℂ)*(v.2-(ρ:ℂ)*v.1)))) :
    Endpoint α x j ρ := by
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hρ' : (ρ:ℂ) ≠ 0 := by exact_mod_cast hρ
  have hk : ∀ v, pencil α x j v = 0 ↔ v.2 = (ρ:ℂ)*v.1 := by
    intro v
    rw [h]
    constructor
    · intro e
      have e₁ : (q:ℂ)*(v.2-(ρ:ℂ)*v.1) = 0 := congrArg Prod.fst e
      exact sub_eq_zero.mp ((mul_eq_zero.mp e₁).resolve_left hq')
    · intro e
      simp [e]
  refine ⟨hρ, (hk _).mpr (by simp), hk, ?_, ?_⟩
  · intro v
    rw [h]
    dsimp
    ring
  intro f hf
  have hf₂ : f.2 = -(ρ:ℂ)*f.1 := by rw [neg_mul]; exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hf)
  let a := -f.1/(2*(q:ℂ)*(ρ:ℂ))
  have ha : (q:ℂ)*(-(ρ:ℂ)*a-(ρ:ℂ)*a) = f.1 := by
    unfold a
    field_simp
    ring
  refine ⟨(a,-(ρ:ℂ)*a), ⟨?_, ?_⟩, ?_⟩
  · rw [h]
    dsimp
    rw [ha, ← hf₂]
  · dsimp
    ring
  · rintro v ⟨e, hv⟩
    have hv₂ : v.2 = -(ρ:ℂ)*v.1 := by rw [neg_mul]; exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hv)
    rw [h] at e
    have e₁ : (q:ℂ)*(v.2-(ρ:ℂ)*v.1) = f.1 := congrArg Prod.fst e
    rw [hv₂] at e₁
    have hv₁ : v.1 = a := by
      apply (eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hq') hρ')).mpr
      rw [← e₁]
      ring
    exact Prod.ext hv₁ (by dsimp; rw [hv₂, hv₁])

private theorem endpoint_of_dispersion (hα : 0 < α) (hq : 0 < q)
    (hj : x-(j:ℝ) = q) (hρ : ρ ≠ 0)
    (hd : x+wave α x-q = -(q*ρ)) (hw : (q*ρ)^2 = (wave α q)^2) :
    Endpoint α x j ρ := by
  have hc : Real.tanh (α*q)/Real.tanh α = q*ρ^2 := by
    apply mul_left_cancel₀ hq.ne'
    rw [← mul_div_assoc, ← wave_sq hα hq, ← hw]
    ring
  apply endpoint_of_factor hq hρ
  intro v
  unfold pencil
  rw [hj]
  dsimp only
  rw [hd, hc]
  push_cast
  apply Prod.ext <;> dsimp <;> ring

theorem endpoints (hα : 0 < α) (hx : 0 < x) (he : wave α x + wave α (x+2) = 2) :
    Endpoint α x (-2) (slopeA x (wave α x)) ∧
    Endpoint α x 0 (slopeB x (wave α x)) := by
  have hy : 0 < x+2 := by positivity
  have hu := wave_pos hα hx
  have hv := wave_pos hα hy
  have ha : (x+2)*slopeA x (wave α x) = wave α (x+2) := by
    unfold slopeA
    rw [mul_div_cancel₀ _ hy.ne']
    linarith
  have hb : x*slopeB x (wave α x) = -wave α x := by
    unfold slopeB
    rw [mul_div_cancel₀ _ hx.ne']
  constructor
  · apply endpoint_of_dispersion hα hy (by norm_num)
    · intro hz
      rw [hz, mul_zero] at ha
      exact hv.ne ha
    · rw [ha]
      linarith
    · rw [ha]
  · apply endpoint_of_dispersion hα hx (by simp)
    · intro hz
      rw [hz, mul_zero] at hb
      linarith
    · rw [hb]
      ring
    · rw [hb, neg_sq]

end HPTBW
