import HPTBW.PhysicalSpace.PhysicalPDE

/-!
# Time evolution of a growing eigenmode

See `Growing` and `Eigen.evolves`.
-/
noncomputable section
namespace HPTBW.Physical
open MeasureTheory

def amp (z : ℂ) (t : ℝ) := Complex.exp (z * t)

theorem amp_deriv (z : ℂ) (t : ℝ) : HasDerivAt (amp z) (amp z t * z) t := by
  unfold amp
  convert ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z).cexp using 1 <;> simp

theorem amp_norm (z : ℂ) (t : ℝ) : ‖amp z t‖ = Real.exp (z.re * t) := by
  simp [amp, Complex.norm_exp]

theorem Bloch.scale {α μ : ℝ} {P : Fn} {R : L} (h : Bloch α μ P R) (a : ℂ) :
    Bloch α μ (a • P) (a • R) := by
  obtain ⟨d,h,rfl⟩ := h
  refine ⟨a • d,?_,?_⟩
  · intro φ ψ ht
    rw [map_smul, inner_smul_right, inner_smul_right, h φ ψ ht]
    ring
  rw [map_smul, smul_comm (Complex.I * μ : ℂ) a, ← smul_add, smul_comm]

theorem Domain.scale {f : Fn} (h : Domain f) (a : ℂ) : Domain (a • f) := by
  obtain ⟨d,h⟩ := h
  refine ⟨a • d,?_⟩
  intro φ ψ ht
  rw [map_smul, inner_smul_right, inner_smul_right, h φ ψ ht]
  ring

theorem scaled_flux {α c μ : ℝ} {η u h r P Q : Fn} (hh : Domain h)
    (ht : Tangent α c η u μ h r P Q) (a : ℂ) :
    Tangent α c η u μ (a • h) (a • r) (a • P) (a • Q) := by
  obtain ⟨rfl,rfl⟩ := (tangent_iff _ _ _ _ _ _ _ _ _).mp ht
  have he : shiftedK α μ (a • h) = a • shiftedK α μ h := by
    apply cf_inj
    funext j
    rw [shifted_cf _ _ (hh.scale a),cf_smul,cf_smul,shifted_cf _ _ hh,mul_left_comm]
  rw [tangent_iff,he]
  constructor <;> ext x <;> simp [var₁,var₂] <;> ring

/-- The time-dependent, linearized system on a Bloch fibre. -/
def Evolves (α c : ℝ) (η u : Fn) (μ : ℝ) (H R : ℝ → Fn) : Prop :=
  ∀ t : ℝ, Domain (H t) ∧ Domain (R t) ∧
    ∃ (P Q : Fn) (A B : L), Tangent α c η u μ (H t) (R t) P Q ∧
      HasDerivAt (fun s => emb (H s)) A t ∧ HasDerivAt (fun s => emb (R s)) B t ∧
      Bloch α μ P A ∧ Bloch α μ Q B

def Growing (α c : ℝ) (η u : Fn) (μ : ℝ) (z : ℂ) : Prop :=
  ∃ h r : Fn, 0 < ‖h‖ + ‖r‖ ∧
    Evolves α c η u μ (fun t => amp z t • h) (fun t => amp z t • r) ∧
    ∀ t : ℝ, ‖amp z t • h‖ + ‖amp z t • r‖ = Real.exp (z.re*t) * (‖h‖ + ‖r‖)

theorem Eigen.evolves {α c μ : ℝ} {η u : Fn} {z : ℂ} (hE : Eigen α c η u μ z) :
    Growing α c η u μ z := by
  obtain ⟨h,r,P,Q,hh,hr,hn,ht,hp,hq⟩ := hE
  refine ⟨h,r,?_,?_,fun t => by rw [norm_smul,norm_smul,amp_norm,mul_add]⟩
  · rcases hn with hn|hn
    · exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hn) (norm_nonneg _)
    exact add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr hn)
  intro t
  have aux (v : Fn) :
      HasDerivAt (fun s => emb (amp z s • v)) (amp z t • z • emb v) t := by
    simp only [map_smul,smul_smul]
    exact (amp_deriv z t).smul_const (emb v)
  exact ⟨hh.scale _,hr.scale _,_,_,_,_,scaled_flux hh ht _,aux h,aux r,hp.scale _,hq.scale _⟩

end HPTBW.Physical
