import HPTBW.Reduction.FullPencil
import HPTBW.Reduction.Projections
import HPTBW.Reduction.Factory

/-!
# Construction of the reduced spectral chart

See `chart` and `correction`.
-/

noncomputable section
open Filter Topology
namespace HPTBW.Paper.FullPencil

def rows (x : ℝ) : Two →L[ℂ] Two :=
  ((-((x+2:ℝ):ℂ)) • ContinuousLinearMap.fst ℂ ℂ ℂ).prod
    ((-(x:ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ)

theorem rows_apply (x : ℝ) (v : Two) :
    rows x v = (-((x+2:ℝ):ℂ)*v.1, -(x:ℂ)*v.2) := rfl

variable {α x ν : ℝ} {Y : ℂ → Data.Jet W} (F : FullPencil α x ν Y)

def data (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2)
    (hr : wave α x + wave α (x+2) = 2) : PencilData (W × W) where
  V := V α x
  J := J α x
  T := F.T
  N := fullN
  M := F.M
  R := rows x
  S := ((-((x+2:ℝ):ℂ))⁻¹ • ContinuousLinearMap.fst ℂ ℂ ℂ).prod
    ((-(x:ℂ))⁻¹ • ContinuousLinearMap.snd ℂ ℂ ℂ)
  jv := JV ha hx hr
  tv := T0V ha hx hr F.base
  jt := JT0 ha hx hr F.base
  jnv := JN1V α x fullN_apply
  sr := by
    intro v
    have h₁ := Complex.ofReal_ne_zero.mpr (show x+2 ≠ 0 by positivity)
    have h₂ := Complex.ofReal_ne_zero.mpr hx.ne'
    exact Prod.ext (inv_mul_cancel_left₀ (neg_ne_zero.mpr h₁) v.1)
      (inv_mul_cancel_left₀ (neg_ne_zero.mpr h₂) v.2)
  unit := by
    apply stabil_isUnit ha hx hx' hr
    intro u j
    change pairAt (F.T u) j + pairAt (V α x (J α x u)) j = _
    rw [F.base, VJ]; rfl
  reg := F.reg

/-- Recover the original undivided Fourier residual, including its moving
output frequency. No assumption on a candidate eigenvector is needed. -/
def chart (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2)
    (hr : wave α x + wave α (x+2) = 2) :
    Chart α x ν (stokes α Y) (W × W) (F.data ha hx hx' hr).blocks where
  synth v w := emit α ((F.data ha hx hx' hr).input v w)
  out p r j := (Complex.I * (scale α:ℂ) * ((x-j-ν*p.1^2:ℝ):ℂ)) •
    emit α ((F.data ha hx hx' hr).output r) j
  out_zero := by
    intro p
    funext j
    simp [PencilData.output]
  domain _ _ := emit_H1 ha _
  recover := by
    intro v w h
    rw [← emit_zero α] at h
    have he := (F.data ha hx hx' hr).recover v w
    rw [emit_inj ha h, map_zero] at he
    exact he.symm
  factor := by
    intro z
    filter_upwards [F.factor z] with p hp
    intro v w
    funext j
    rw [hp, ← PencilData.factor]
    rfl

/-- The complementary correction satisfies T u = N V v on all modes.
The stabilization term vanishes by the left-kernel relations. -/
theorem correction (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2)
    (hr : wave α x + wave α (x+2) = 2) (v : Two) :
    ∃ u : W × W,
      (∀ j : ℤ, ((x-j:ℝ):ℂ)⁻¹ • pencil α x j (pairAt u j) = pairAt (fullN (V α x v)) j) ∧
      ∀ z, (F.data ha hx hx' hr).blocks.reduced (0,z) v =
        rows x (J α x (F.M (0,z) (V α x v) - fullN u)) := by
  let P := F.data ha hx hx' hr
  let B := P.T + P.V.comp P.J
  let w := Ring.inverse B (P.N (P.V v))
  have h : P.T w + P.V (P.J w) = P.N (P.V v) := by
    change (B * Ring.inverse B) (P.N (P.V v)) = _
    rw [Ring.mul_inverse_cancel _ P.unit]
    rfl
  have hj := congrArg P.J h
  rw [map_add, P.jt, P.jv, P.jnv, zero_add] at hj
  rw [hj, map_zero, add_zero] at h
  have hq : P.Q w = w := by rw [P.Q_apply, hj, map_zero, sub_zero]
  refine ⟨w, ?_, ?_⟩
  · intro j
    rw [← F.base]
    exact congrArg (fun y => pairAt y j) h
  · intro z
    rw [P.base_column]
    change P.R (P.J (P.M (0,z) (P.V v) - P.N (P.Q w))) = _
    rw [hq]
    rfl

end HPTBW.Paper.FullPencil
