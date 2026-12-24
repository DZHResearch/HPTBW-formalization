import HPTBW.Analyticity.ThirdCollision.A3Physical

/-! Fourier synthesis for a fixed Floquet chart, in the uniform norm. -/
noncomputable section
namespace HPTBW.A3
open Physical AddCircle
set_option maxHeartbeats 700000

def shifted (k : ℤ) (v : W) (j : ℤ) := unpack v (j+k)

private theorem summable (k : ℤ) (v : W) : Summable (fun j => ‖shifted k v j‖) :=
  (Equiv.addRight k).summable_iff.mpr (show Summable (fun j => ‖unpack v j‖) by
    simpa using unpack_summable v 0)

private theorem read_syn (k : ℤ) (v : W) (j : ℤ) :
    cf (syn (shifted k v)) j = unpack v (j+k) := cf_syn (summable k v) j

private def scalar (k : ℤ) : W →L[ℂ] Fn := by
  let S : W →ₗ[ℂ] Fn := {
    toFun := fun v => syn (shifted k v)
    map_add' := by
      intro u v
      apply cf_inj
      funext j
      have h (f g : Fn) : cf (f + g) j = cf f j + cf g j := by
        simp only [cf_eq,map_add]
      rw [h,read_syn,read_syn,read_syn,Paper.un_add]
    map_smul' := by
      intro z v
      apply cf_inj
      funext j
      rw [cf_smul,read_syn,read_syn,Paper.un_sm,RingHom.id_apply] }
  apply S.mkContinuous 1
  intro v
  rw [one_mul]
  have ht : HasSum (fun j => ‖v (j+k)‖) ‖v‖ :=
    (Equiv.addRight k).hasSum_iff.mpr (wiener_hasSum_norm v)
  refine (syn_sum (summable k v)).norm_le_of_bounded ht ?_
  intro j
  rw [norm_smul,fourier_norm,mul_one,shifted,unpack_norm]
  exact div_le_self (norm_nonneg _) (wt_ge_one _)

def synthesis (x : ℝ) : (W × W) →L[ℂ] (Fn × Fn) :=
  ((scalar (index x)).comp (ContinuousLinearMap.fst ℂ W W)).prod
    ((scalar (index x)).comp (ContinuousLinearMap.snd ℂ W W))

theorem synthesis_coeff (x : ℝ) (v : W × W) :
    pair (synthesis x v).1 (synthesis x v).2 = modes x v := by
  funext j
  change (cf (syn (shifted (index x) v.1)) j, cf (syn (shifted (index x) v.2)) j) = _
  rw [read_syn,read_syn]
  rfl

def Mode (a x : ℝ) (S : Physical.Family) (e μ : ℝ) (z : ℂ) (w : Fn × Fn) : Prop :=
  cf w.1 (-3 - index x) = 1 ∧
  Domain w.1 ∧ Domain w.2 ∧ ∃ P Q : Fn,
    Tangent a (S.c e) (S.η e) (S.u e) μ w.1 w.2 P Q ∧
    Bloch a μ P (z • emb w.1) ∧ Bloch a μ Q (z • emb w.2)

theorem same_mode {a x e μ : ℝ} {S : Physical.Family} {z : ℂ} {v : W × W}
    (hn : (modes x v (-3-index x)).1 = 1)
    (hs : Solves a S e μ z (modes x v)) :
    Mode a x S e μ z (synthesis x v) := by
  obtain ⟨h,r,P,Q,he,hh,hr,_,ht,hp,hq⟩ := hs
  have heq := he.trans (synthesis_coeff _ _).symm
  have h1 := cf_inj (congrArg (fun f : Paper.Vector => fun j => (f j).1) heq)
  have h2 := cf_inj (congrArg (fun f : Paper.Vector => fun j => (f j).2) heq)
  subst h r
  rw [← synthesis_coeff] at hn
  exact ⟨hn,hh,hr,P,Q,ht,hp,hq⟩

end HPTBW.A3
