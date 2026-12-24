import HPTBW.PhysicalSpace.Shifted

/-!
# Linearization and the periodic spectral problem

See `tangent_eigen_iff` and `spectrum_iff`.
-/
noncomputable section
namespace HPTBW.Physical
open MeasureTheory

/-- Stationary (8) in divergence form, with both constants of integration
fixed by the mean fluxes. This is a weak differential equation. -/
def Rest (α : ℝ) (F : Fn) : Prop := Bloch α 0 F 0 ∧ cf F 0 = 0

theorem rest_iff {α : ℝ} (ha : 0 < α) (F : Fn) : Rest α F ↔ F = 0 := by
  rw [Rest,bloch_iff ha]
  constructor
  · rintro ⟨hd,hm⟩
    apply cf_inj
    funext j
    have hz : cf 0 j = 0 := by simp [cf_eq]
    rw [hz]
    by_cases hj : j = 0
    · exact hj.symm ▸ hm
    have h := hd j
    rw [map_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (by simp [hj,ha.ne'])
  rintro rfl
  have hz (j : ℤ) : cf 0 j = 0 := by simp [cf_eq]
  simp [hz]

def Stationary (α e : ℝ) (S : Family) : Prop :=
  Smooth (S.η e) ∧ RealEven (S.η e) ∧ Smooth (S.u e) ∧ RealEven (S.u e) ∧
  2 * cf (S.η e) 1 = (e:ℂ) ∧ Rest α (flux₁ (S.c e) (S.η e) (S.u e)) ∧
  Rest α (flux₂ (S.c e) (S.u e) - K α (S.η e))

theorem stationary_iff {α : ℝ} (ha : 0 < α) (e : ℝ) (S : Family) :
    Stationary α e S ↔ Steady α e S := by
  simp only [Stationary,Steady,rest_iff ha,sub_eq_zero]

/-- First variations of the two physical fluxes in (8) at a Bloch perturbation.
The linear multiplier acts on the base and on the perturbation separately. -/
def Tangent (α c : ℝ) (η u : Fn) (μ : ℝ) (h r P Q : Fn) : Prop :=
  ∀ x : ℝ,
    let y : Circle := x
    let H := fun t : ℂ => η y + t * liftWave μ h x
    let U := fun t : ℂ => u y + t * liftWave μ r x
    HasDerivAt (fun t => (c:ℂ)*H t - U t - H t*U t) (liftWave μ P x) 0 ∧
    HasDerivAt (fun t => (c:ℂ)*U t - (2:ℂ)⁻¹*(U t*U t) -
      (K α η y + t * liftWave μ (shiftedK α μ h) x)) (liftWave μ Q x) 0

theorem tangent_flux (α c : ℝ) (η u : Fn) (μ : ℝ) (h r : Fn) :
    Tangent α c η u μ h r (var₁ c η u h r) (var₂ c u r - shiftedK α μ h) := by
  intro x
  let y : Circle := x
  have line (a b : ℂ) : HasDerivAt (fun t : ℂ => a + t * b) b 0 := by
    simpa using (((hasDerivAt_id' (0:ℂ)).mul_const b).const_add a)
  have H := line (η y) (liftWave μ h x)
  have U := line (u y) (liftWave μ r x)
  constructor
  · convert (((H.const_mul (c:ℂ)).fun_sub U).fun_sub (H.fun_mul U)) using 1
    simp [liftWave,var₁,y]
    ring
  · convert (((U.const_mul (c:ℂ)).fun_sub ((U.fun_mul U).const_mul (2:ℂ)⁻¹)).fun_sub
      (line (K α η y) (liftWave μ (shiftedK α μ h) x))) using 1
    simp [liftWave,var₂,y]
    ring

theorem tangent_iff (α c : ℝ) (η u : Fn) (μ : ℝ) (h r P Q : Fn) :
    Tangent α c η u μ h r P Q ↔ P = var₁ c η u h r ∧ Q = var₂ c u r - shiftedK α μ h := by
  have ht := tangent_flux α c η u μ h r
  constructor
  · intro hp
    have inj (a b : Fn) (he : ∀ x, liftWave μ a x = liftWave μ b x) : a = b := by
      ext y
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective y
      exact mul_left_cancel₀ (Complex.exp_ne_zero _) (he x)
    exact ⟨inj _ _ fun x => (hp x).1.unique (ht x).1,
      inj _ _ fun x => (hp x).2.unique (ht x).2⟩
  rintro ⟨rfl,rfl⟩
  exact ht

theorem bloch_sub_iff {α μ : ℝ} (ha : 0 < α) (F G : Fn) (B R : L)
    (hg : Bloch α μ G B) : Bloch α μ (F-G) R ↔ Bloch α μ F (R+B) := by
  rw [bloch_iff ha, bloch_iff ha]
  apply forall_congr'
  intro j
  rw [cf_sub, mul_sub, (bloch_iff ha μ G B).mp hg, sub_eq_iff_eq_add, map_add]

def Eigen (α c : ℝ) (η u : Fn) (μ : ℝ) (z : ℂ) : Prop :=
  ∃ h r P Q : Fn, Domain h ∧ Domain r ∧ (h ≠ 0 ∨ r ≠ 0) ∧
    Tangent α c η u μ h r P Q ∧
    Bloch α μ P (z • emb h) ∧ Bloch α μ Q (z • emb r)

theorem tangent_eigen_iff {α : ℝ} (ha : 0 < α) (c : ℝ) (η u : Fn) (μ : ℝ) (z : ℂ) :
    Eigen α c η u μ z ↔ PhysEigen α c η u μ z := by
  constructor
  · rintro ⟨h,r,P,Q,hh,hr,hn,ht,hp,hq⟩
    obtain ⟨rfl,rfl⟩ := (tangent_iff _ _ _ _ _ _ _ _ _).mp ht
    exact ⟨h,r,hh,hr,hn,hp,(bloch_sub_iff ha _ _ _ _ (shifted_deriv ha μ hh)).mp hq⟩
  rintro ⟨h,r,hh,hr,hn,hp,hq⟩
  exact ⟨h,r,_,_,hh,hr,hn,tangent_flux α c η u μ h r,hp,
    (bloch_sub_iff ha _ _ _ _ (shifted_deriv ha μ hh)).mpr hq⟩

theorem spectrum_iff {α e : ℝ} (ha : 0 < α) {S : Family} {A : Paper.Stokes}
    (hm : Match S A e) (μ : ℝ) (z : ℂ) :
    Eigen α (S.c e) (S.η e) (S.u e) μ z ↔ Paper.Eigen α A e μ z := by
  rw [tangent_eigen_iff ha, hm.1]
  exact eigen_iff α ha A e μ z _ _ hm.2.1 hm.2.2

end HPTBW.Physical
