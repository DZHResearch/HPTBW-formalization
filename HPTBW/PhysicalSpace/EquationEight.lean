import HPTBW.PhysicalSpace.PhysicalPDE

/-!
# Periodic Stokes waves and equation (8)

The amplitude is twice the first Fourier coefficient of the real even
surface profile. Use `stokes_iff` to pass to the steady branch formulation.
-/
noncomputable section
namespace HPTBW.Physical
open MeasureTheory Filter Topology

theorem Smooth.derivative {f : Fn} (h : Smooth f) : ∃ g, D f g ∧ Smooth g := by
  obtain ⟨u,rfl,hd⟩ := h
  exact ⟨u 1,hd 0, fun n => u (n+1),rfl,fun n => hd (n+1)⟩

theorem Smooth.domain {f : Fn} (h : Smooth f) : Domain f := by
  obtain ⟨g,hg,_⟩ := h.derivative
  exact ⟨_,hg.toWeak⟩

theorem K_deriv {α : ℝ} (ha : 0 < α) {f g : Fn} (hf : Smooth f) (hg : Smooth g)
    (hd : D f g) : D (K α f) (K α g) := by
  rw [← shifted_zero ha, ← shifted_zero ha]
  apply D_syn (shifted_abs _ _ hf.domain) (shifted_abs _ _ hg.domain)
  intro j
  rw [hd.cf_eq, mul_left_comm]

/-- The time-independent differential equations (8), before integration.
The last two scalar equations prescribe I₁ = I₂ = 0 via mean fluxes. -/
def Equation8 (α c : ℝ) (η u : Fn) : Prop :=
  (∃ p q : Fn, D η p ∧ D u q ∧
    (∀ x : Circle, (c:ℂ)*p x - q x - (p x*u x + η x*q x) = 0) ∧
    (∀ x : Circle, (c:ℂ)*q x - K α p x - u x*q x = 0)) ∧
  cf (flux₁ c η u) 0 = 0 ∧ cf (flux₂ c u - K α η) 0 = 0

private theorem physical_diff {α c : ℝ} {η u p q : Fn} (hp : D η p) (hq : D u q)
    (hk : D (K α η) (K α p)) :
    D (flux₁ c η u) ((c:ℂ) • p - q - (p*u + η*q)) ∧
    D (flux₂ c u - K α η) ((c:ℂ) • q - K α p - u*q) := by
  constructor <;> intro x
  · exact (((hp x).const_mul (c:ℂ)).fun_sub (hq x)).fun_sub ((hp x).fun_mul (hq x))
  · convert ((((hq x).const_mul (c:ℂ)).fun_sub
      (((hq x).fun_mul (hq x)).const_mul (2:ℂ)⁻¹)).fun_sub (hk x)) using 1 <;> try rfl
    simp
    ring

private theorem zero_deriv_iff {α : ℝ} (ha : 0 < α) {f g : Fn} (h : D f g) :
    (∀ x, g x = 0) ∧ cf f 0 = 0 ↔ f = 0 := by
  constructor
  · rintro ⟨hv,hm⟩
    have he : g = 0 := ContinuousMap.ext hv
    subst g
    apply (rest_iff ha f).mp
    exact ⟨⟨_,h.toWeak,by simp⟩,hm⟩
  rintro rfl
  have hz (j : ℤ) : cf 0 j = 0 := by simp [cf_eq]
  have he : g = 0 := cf_inj (funext fun j => by rw [h.cf_eq,hz,mul_zero])
  exact ⟨by simp [he],hz 0⟩

theorem equation8_iff {α : ℝ} (ha : 0 < α) (c : ℝ) {η u : Fn}
    (hη : Smooth η) (hu : Smooth u) :
    Equation8 α c η u ↔ flux₁ c η u = 0 ∧ flux₂ c u = K α η := by
  obtain ⟨p,hp,hsp⟩ := hη.derivative
  obtain ⟨q,hq,_⟩ := hu.derivative
  obtain ⟨h₁,h₂⟩ := physical_diff (c := c) hp hq (K_deriv ha hη hsp hp)
  have hdem {f a b : Fn} (h : D f a) (k : D f b) : a = b := by
    apply cf_inj
    funext j
    rw [h.cf_eq,k.cf_eq]
  rw [← sub_eq_zero (a := flux₂ c u), ← zero_deriv_iff ha h₁, ← zero_deriv_iff ha h₂]
  constructor
  · rintro ⟨⟨a,b,h,k,m,n⟩,i,j⟩
    obtain rfl := hdem hp h
    obtain rfl := hdem hq k
    exact ⟨⟨m,i⟩,n,j⟩
  rintro ⟨⟨m,i⟩,n,j⟩
  exact ⟨⟨p,q,hp,hq,m,n⟩,i,j⟩

/-- Original small right-going family, before taking Fourier coefficients. -/
def Stokes (α : ℝ) (S : Family) : Prop :=
  S.c 0 = Paper.c₀ α ∧ ContinuousAt S.c 0 ∧
  Tendsto S.η (𝓝 0) (𝓝 0) ∧ Tendsto S.u (𝓝 0) (𝓝 0) ∧
  ∀ᶠ e in 𝓝 (0:ℝ), Smooth (S.η e) ∧ RealEven (S.η e) ∧
    Smooth (S.u e) ∧ RealEven (S.u e) ∧ 2 * cf (S.η e) 1 = (e:ℂ) ∧
    Equation8 α (S.c e) (S.η e) (S.u e)

theorem stokes_iff {α : ℝ} (ha : 0 < α) (S : Family) : Stokes α S ↔ Branch α S := by
  unfold Stokes Branch
  apply and_congr_right'
  apply and_congr_right'
  apply and_congr_right'
  apply and_congr_right'
  constructor
  · intro h
    filter_upwards [h] with e he
    obtain ⟨p,q,r,s,t,v⟩ := he
    exact ⟨p,q,r,s,t,(equation8_iff ha _ p r).mp v⟩
  intro h
  filter_upwards [h] with e he
  obtain ⟨p,q,r,s,t,v⟩ := he
  exact ⟨p,q,r,s,t,(equation8_iff ha _ p r).mpr v⟩
end HPTBW.Physical
