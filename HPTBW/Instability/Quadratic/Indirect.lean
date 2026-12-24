import HPTBW.Instability.Quadratic.Via
import HPTBW.Reduction.Realize

/-!
# Indirect coupling through intermediate modes

See `indirect` and `indirect_rows`.
-/

noncomputable section
namespace HPTBW.Paper.FullPencil

def indirect (q ρ : ℝ) (w : ℝ × ℝ) : ℝ :=
  let r := firstMode q w
  (r.1 + (1/ρ)*r.2)/2

/- The two outer sidebands affect only the diagonal. The same two real
diagonal shifts work for every detuning and every spectral parameter. -/
set_option maxHeartbeats 1200000 in
theorem indirect_rows {α x : ℝ} (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2)
    (hr : wave α x + wave α (x+2) = 2) :
    ∃ A D : ℝ, ∀ (v : Two) (u : W × W),
    (∀ j : ℤ, ((x-j:ℝ):ℂ)⁻¹ • pencil α x j (pairAt u j) = pairAt (fullN (V α x v)) j) →
    let ρ := slopeA x (wave α x)
    let σ := slopeB x (wave α x)
    rows x (J α x (fullN u)) =
      (-((A:ℂ)*v.1 + (indirect (x+2) ρ (midResponse α x σ):ℂ)*v.2),
       -((indirect x σ (midResponse α x ρ):ℂ)*v.1 + (D:ℂ)*v.2)) := by
  obtain ⟨a,b,h⟩ := via_modes ha hx hx' hr
  let ρ := slopeA x (wave α x)
  let σ := slopeB x (wave α x)
  refine ⟨indirect (x+2) ρ (midResponse α x ρ - a),
    indirect x σ (midResponse α x σ - b), ?_⟩
  intro v u hu
  obtain ⟨e₁,e₂,m₁,m₂,f₁,f₂⟩ := h v u hu
  rw [rows_apply, J_apply, fullN_apply]
  apply Prod.ext <;>
    norm_num [un_add, unpack_wc_phi, e₁,e₂,m₁,m₂,f₁,f₂, indirect, firstMode, ρ, σ,
      div_eq_mul_inv] <;> ring

end HPTBW.Paper.FullPencil
