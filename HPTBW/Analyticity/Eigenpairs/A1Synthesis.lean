import HPTBW.Physical

/-! Continuous Fourier synthesis in the sup norm and extraction of the
surface coefficient used for normalization. -/
noncomputable section
namespace HPTBW.Physical
open AddCircle

private theorem unpack_abs_sum (u : W) : Summable (fun j => ‖unpack u j‖) := by
  simpa using unpack_summable u 0

private theorem cf_syn_unpack (u : W) (j : ℤ) :
    cf (syn (unpack u)) j = unpack u j :=
  cf_syn (unpack_abs_sum u) j

private def synthScalar : W →L[ℂ] Fn := by
  let S : W →ₗ[ℂ] Fn := {
    toFun := fun u => syn (unpack u)
    map_add' := by
      intro u v
      apply cf_inj
      funext j
      have h (f g : Fn) : cf (f + g) j = cf f j + cf g j := by
        simp only [cf_eq, map_add]
      rw [h, cf_syn_unpack, cf_syn_unpack, cf_syn_unpack, Paper.un_add]
    map_smul' := by
      intro z u
      apply cf_inj
      funext j
      rw [cf_smul, cf_syn_unpack, cf_syn_unpack, Paper.un_sm, RingHom.id_apply] }
  apply S.mkContinuous 1
  intro u
  rw [one_mul]
  refine (syn_sum (unpack_abs_sum u)).norm_le_of_bounded (wiener_hasSum_norm u) ?_
  intro j
  rw [norm_smul, fourier_norm, mul_one, unpack_norm]
  exact div_le_self (norm_nonneg _) (wt_ge_one j)

/-- Synthesize the two periodic components, restoring the velocity scale. -/
def synthW (α : ℝ) : (W × W) →L[ℂ] (Fn × Fn) :=
  (synthScalar.comp (ContinuousLinearMap.fst ℂ W W)).prod
    ((Paper.c₀ α : ℂ) • synthScalar.comp (ContinuousLinearMap.snd ℂ W W))

theorem pair_synthW (α : ℝ) (w : W × W) :
    pair (synthW α w).1 (synthW α w).2 = Paper.emit α w := by
  funext j
  change (cf (syn (unpack w.1)) j, cf ((Paper.c₀ α : ℂ) • syn (unpack w.2)) j) = _
  rw [cf_smul, cf_syn_unpack, cf_syn_unpack]
  rfl

/-- The surface Fourier coefficient at the resonant mode −2. -/
def readN : (W × W) →L[ℂ] ℂ :=
  (wt (-2) : ℂ)⁻¹ •
    (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 1 (-2)).comp (ContinuousLinearMap.fst ℂ W W)

theorem readN_apply (w : W × W) : readN w = unpack w.1 (-2) := by
  change (wt (-2) : ℂ)⁻¹ * w.1 (-2) = w.1 (-2) / (wt (-2) : ℂ)
  rw [div_eq_mul_inv, mul_comm]

end HPTBW.Physical
