import HPTBW.Reduction.Gap
import HPTBW.Instability.Quadratic.Endpoints
import HPTBW.Fourier.Multipliers
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Invertibility after stabilization of the resonant pair

See `stabil_bijective` and `stabil_isUnit`.
-/

noncomputable section
namespace HPTBW

abbrev WOp2 := (WSeq × WSeq) →L[ℂ] (WSeq × WSeq)

def pairAt (u : WSeq × WSeq) (j : ℤ) : ℂ × ℂ := (u.1 j, u.2 j)

def modeProj (ρ : ℝ) (v : ℂ × ℂ) : ℂ × ℂ :=
  let r := (v.1 + v.2 / (ρ : ℂ)) / 2
  (r, (ρ : ℂ) * r)

def baseProj (α x : ℝ) (j : ℤ) (v : ℂ × ℂ) : ℂ × ℂ :=
  if j = 0 then modeProj (slopeB x (wave α x)) v
  else if j = -2 then modeProj (slopeA x (wave α x)) v else 0

/-- Zero-amplitude pencil divided by the signed wavenumber, stabilized on
both resonant lines by their spectral projections. -/
def stabil (α x : ℝ) (j : ℤ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (((x - j : ℝ) : ℂ)⁻¹) • pencil α x j v + baseProj α x j v

theorem pairAt_ext {u v : WSeq × WSeq} (h : ∀ j, pairAt u j = pairAt v j) : u = v :=
  Prod.ext (lp.ext (funext fun j => congrArg Prod.fst (h j)))
    (lp.ext (funext fun j => congrArg Prod.snd (h j)))

private theorem q_ne {x : ℝ} (hx : 0 < x) (hx' : x < 1/2) (j : ℤ) :
    ((x - j : ℝ) : ℂ) ≠ 0 := by
  have h : (j : ℂ) - x ≠ 0 := norm_pos_iff.mp (hx.trans_le (shift_bound hx hx' j))
  push_cast
  exact sub_ne_zero.mpr (sub_ne_zero.mp h).symm

/-- On the resonant line the stabilized block is the identity, and on
the complementary line it is multiplication by −2ρ. -/
private def endBlock (ρ : ℝ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (v.2 - (ρ : ℂ)*v.1, -(ρ : ℂ)*(v.2 - (ρ : ℂ)*v.1)) + modeProj ρ v

private def endInv (ρ : ℝ) (v : ℂ × ℂ) : ℂ × ℂ :=
  modeProj ρ v + (-2 * (ρ : ℂ))⁻¹ • (v - modeProj ρ v)

private theorem endBlock_bijective {ρ : ℝ} (hr : ρ ≠ 0) :
    Function.Bijective (endBlock ρ) := by
  have hn : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have h : Function.LeftInverse (endInv ρ) (endBlock ρ) ∧
      Function.RightInverse (endInv ρ) (endBlock ρ) := by
    constructor <;> intro v <;> apply Prod.ext <;>
      simp only [endBlock, endInv, modeProj, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
        Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp <;> ring
  exact ⟨h.1.injective, h.2.surjective⟩

private theorem stabil_end {α x ρ : ℝ} {j : ℤ} (he : Endpoint α x j ρ)
    (hq : ((x - j : ℝ) : ℂ) ≠ 0) (hp : baseProj α x j = modeProj ρ) :
    Function.Bijective (stabil α x j) := by
  let q := ((x - j : ℝ) : ℂ)
  let d := ((x + wave α x - (x - j) : ℝ) : ℂ)
  let b := ((Real.tanh (α * (x - j)) / Real.tanh α : ℝ) : ℂ)
  have hd : d * 1 + q * ρ = 0 := congrArg Prod.fst he.2.1
  have hb : b * 1 + d * ρ = 0 := congrArg Prod.snd he.2.1
  rw [mul_one] at hd hb
  have hd' := eq_neg_of_add_eq_zero_left hd
  have hb' := eq_neg_of_add_eq_zero_left hb
  have hq' : q ≠ 0 := hq
  have h : stabil α x j = endBlock ρ := by
    funext v
    rw [stabil, hp, endBlock]
    apply congrArg (· + modeProj ρ v)
    change q⁻¹ • (d * v.1 + q * v.2, b * v.1 + d * v.2) = _
    rw [hb', hd']
    apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp <;> ring
  rw [h]
  exact endBlock_bijective he.1

private theorem stabil_off {α x : ℝ} (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2)
    (hr : wave α x + wave α (x+2) = 2) {j : ℤ} (hj : j ≠ 0) (hk : j ≠ -2)
    (v : ℂ × ℂ) :
    blockInv α x j (((x - j : ℝ) : ℂ) • stabil α x j v) = v ∧
    stabil α x j (blockInv α x j (((x - j : ℝ) : ℂ) • v)) = v := by
  have hp : ∀ u, stabil α x j u = ((x - j : ℝ) : ℂ)⁻¹ • shiftedBlock α x j u := by
    intro u
    simp only [stabil, baseProj, ite_eq_right hj, ite_eq_right hk, add_zero]
    rfl
  rw [hp, hp, smul_inv_smul₀ (q_ne hx hx' j), blockInv_shiftedBlock ha hx hx' hr j hj hk,
    shiftedBlock_blockInv ha hx hx' hr j hj hk, inv_smul_smul₀ (q_ne hx hx' j)]
  exact ⟨rfl, rfl⟩

theorem stabil_bijective {α x : ℝ} (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2)
    (hr : wave α x + wave α (x+2) = 2) (j : ℤ) :
    Function.Bijective (stabil α x j) := by
  obtain ⟨hn, hm⟩ := endpoints ha hx hr
  by_cases hj : j = 0
  · subst j
    exact stabil_end hm (q_ne hx hx' 0) (by funext v; simp [baseProj])
  by_cases hk : j = -2
  · subst j
    exact stabil_end hn (q_ne hx hx' (-2)) (by funext v; simp [baseProj])
  let I := fun v : ℂ × ℂ => blockInv α x j (((x - j : ℝ) : ℂ) • v)
  have hl : Function.LeftInverse I (stabil α x j) := fun v => (stabil_off ha hx hx' hr hj hk v).1
  have hr' : Function.RightInverse I (stabil α x j) := fun v => (stabil_off ha hx hx' hr hj hk v).2
  exact ⟨hl.injective, hr'.surjective⟩

private theorem stabil_summable {α x : ℝ} (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2)
    (hr : wave α x + wave α (x+2) = 2) (f : WSeq × WSeq) (u : ℤ → ℂ × ℂ)
    (hu : ∀ j, stabil α x j (u j) = pairAt f j) :
    Summable (fun j => ‖(u j).1‖ + ‖(u j).2‖) := by
  obtain ⟨C, hC, hb⟩ := blockInv_bound ha hx hx' hr
  have hsum : Summable (fun j => C * (‖f.1 j‖ + ‖f.2 j‖)) :=
    ((wseq_hasSum f.1).summable.add (wseq_hasSum f.2).summable).mul_left C
  apply Summable.of_norm_bounded_eventually hsum
  filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ), Filter.eventually_cofinite_ne (-2 : ℤ)]
    with j hj hk
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hq : ‖((x - j : ℝ) : ℂ)‖ ≤ 1 + |(j : ℝ)| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [abs_sub x (j : ℝ), abs_of_pos hx]
  have he : blockInv α x j (((x - j : ℝ) : ℂ) • pairAt f j) = u j := by
    rw [← hu]
    exact (stabil_off ha hx hx' hr hj hk (u j)).1
  have h := hb j hj hk (((x - j : ℝ) : ℂ) • pairAt f j)
  rw [he] at h
  simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, pairAt, ← mul_add] at h
  apply le_of_mul_le_mul_left _ (show 0 < 1 + |(j : ℝ)| by positivity)
  exact h.trans (by
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_right hq (by positivity))

/-- The two exceptional modes are a finite modification. On the other
modes multiplication by q cancels the one-derivative inverse gain. Hence
every ℓ¹ right side has an ℓ¹ preimage, and the Banach inverse theorem
gives invertibility in the algebra of bounded operators. -/
theorem stabil_isUnit {α x : ℝ} (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2)
    (hr : wave α x + wave α (x+2) = 2) {D : WOp2}
    (hD : ∀ u j, pairAt (D u) j = stabil α x j (pairAt u j)) : IsUnit D := by
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  constructor
  · intro u v h
    apply pairAt_ext
    intro j
    apply (stabil_bijective ha hx hx' hr j).1
    rw [← hD, ← hD, h]
  intro f
  choose u hu using fun j => (stabil_bijective ha hx hx' hr j).2 (pairAt f j)
  have hs := stabil_summable ha hx hx' hr f u hu
  let v : WSeq := ⟨fun j => (u j).1, by
    apply memℓp_gen
    simpa using (Summable.of_nonneg_of_le (fun j => norm_nonneg (u j).1)
      (fun j => le_add_of_nonneg_right (norm_nonneg _)) hs)⟩
  let w : WSeq := ⟨fun j => (u j).2, by
    apply memℓp_gen
    simpa using (Summable.of_nonneg_of_le (fun j => norm_nonneg (u j).2)
      (fun j => le_add_of_nonneg_left (norm_nonneg _)) hs)⟩
  refine ⟨(v, w), pairAt_ext ?_⟩
  intro j
  rw [hD]
  exact hu j

#check stabil_isUnit
#print axioms stabil_bijective
#print axioms stabil_isUnit
end HPTBW
