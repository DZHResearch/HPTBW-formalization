import HPTBW.Stokes.Steady
import HPTBW.Instability.Quadratic.Transfer
import HPTBW.Stokes.Harmonic

/-! Return from weighted dimensionless variables to the physical Fourier operator. -/

noncomputable section
namespace HPTBW.Paper

/-- Undo the exponential weight and restore the physical velocity scale. -/
def emit (α : ℝ) (u : W × W) : Vector :=
  fun j => (unpack u.1 j, (c₀ α : ℂ) * unpack u.2 j)

variable {α : ℝ}

theorem emit_H1 (_ha : 0 < α) (u : W × W) : H1 (emit α u) := by
  unfold emit
  simpa only [un_sm] using unpack_H1 u.1 ((c₀ α : ℂ) • u.2)

theorem emit_inj (ha : 0 < α) : Function.Injective (emit α) := by
  have hc := Complex.ofReal_ne_zero.mpr (carrier_c₀_pos ha).ne'
  intro u v h
  apply Prod.ext
  · apply unpack_injective
    funext j
    exact congrArg Prod.fst (congrFun h j)
  · apply unpack_injective
    funext j
    exact mul_left_cancel₀ hc (congrArg Prod.snd (congrFun h j))

@[simp] theorem emit_zero (α : ℝ) : emit α 0 = 0 := by
  funext j
  simp [emit, unpack]

/-- The dispersive coefficient before division by the output frequency. -/
private theorem scaledK_restore (ha : 0 < α) {q : ℝ} (hq : q ≠ 0) :
    Real.tanh (α*q) = α * c₀ α ^ 2 * q * scaledK α q := by
  rw [carrier_c₀_sq ha, scaledK]
  have ht := tanh_pos ha
  field_simp

private theorem cross_emit {a : W} (ha : conjW a = a) (b : W) (j : ℤ) :
    cross (fun k => (unpack a k).re) (fun k => (c₀ α : ℂ) * unpack b k) j =
      (c₀ α : ℂ) * unpack (wc a b) j := by
  have h := unpack_cross ha ((c₀ α : ℂ) • b) j
  rw [map_smul, un_sm] at h
  simpa only [show unpack ((c₀ α : ℂ) • b) = (fun k => (c₀ α : ℂ) * unpack b k)
    from funext (un_sm _ _)] using h.symm

private theorem cross_vel {e : ℝ} {y : Data.Jet W} (hy : SymJet y) (b : W) (j : ℤ) :
    cross (fun k => (unpack (vel α e y) k).re) (unpack b) j =
      (c₀ α : ℂ) * unpack (wc ((profileData α).flow e y) b) j := by
  rw [← unpack_cross (fixed_profiles α e hy).2.2.2, vel, map_smul, smul_apply, un_sm]

/-- Exact residual on every mode with nonzero output wavenumber. The
spectral parameter and the background profile need not solve any equation. -/
theorem residual (ha : 0 < α) (Y : ℂ → Data.Jet W) (e : ℝ) (hy : SymJet (Y e))
    (x ν : ℝ) (z : ℂ) (u : W × W) (j : ℤ) (hq : x - j - ν*e^2 ≠ 0) :
    let q : ℝ := x - j - ν*e^2
    let ξ : ℂ := ((x + wave α x : ℝ) : ℂ) + (e:ℂ)^2 * z
    let U := (profileData α).flow e (Y e)
    let η := pr α e (Y e)
    let F₁ := (ξ/(q:ℂ)-1)*unpack u.1 j + unpack u.2 j +
      unpack (wc U u.1) j + unpack (wc η u.2) j - (e:ℂ)*(Y e).1*unpack u.1 j
    let F₂ := (ξ/(q:ℂ)-1)*unpack u.2 j + (scaledK α q:ℂ)*unpack u.1 j +
      unpack (wc U u.2) j - (e:ℂ)*(Y e).1*unpack u.2 j
    (linearized α (stokes α Y) e (-x+ν*e^2) (emit α u) -
      (freq α x + (e:ℂ)^2*shift α z) • emit α u) j =
      (Complex.I * (scale α:ℂ) * (q:ℂ)) • (F₁, (c₀ α:ℂ)*F₂) := by
  intro q ξ U η
  have hj : (j:ℝ) + (-x+ν*e^2) = -q := by unfold q; ring
  have hv : freq α x + (e:ℂ)^2 * shift α z = -Complex.I * (scale α:ℂ) * ξ := by
    rw [freq, shift, Complex.ofReal_mul]
    unfold ξ
    ring
  have hqc : (q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
  have ht : Real.tanh (α * (-q)) = -(α * c₀ α ^ 2 * q * scaledK α q) := by
    rw [mul_neg, Real.tanh_neg, scaledK_restore ha (show q ≠ 0 from hq)]
  obtain ⟨_, _, ca, cb⟩ := fixed_profiles α e hy
  dsimp only
  rw [hv, Pi.sub_apply, Pi.smul_apply]
  dsimp only [linearized, stokes, emit]
  rw [hj, speed_eq α e hy, cross_vel (e := e) hy u.1 j, cross_emit ca u.2 j,
    cross_emit cb u.2 j, vel, map_smul, smul_apply, un_sm, ht]
  apply Prod.ext <;>
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      scale, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow, U, η] <;>
    field_simp <;> ring

end HPTBW.Paper
