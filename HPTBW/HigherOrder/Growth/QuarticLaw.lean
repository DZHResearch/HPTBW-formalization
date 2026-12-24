import HPTBW.HigherOrder.Growth.HighOrder
import HPTBW.Instability.SixthOrder.SixBeta

/-! The critical gap-four collision. The maximum in the entire local
point spectrum has positive sixth-order coefficient at one fixed depth. -/
noncomputable section
namespace HPTBW.AllOp
open Filter Topology Set Paper
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

theorem same_collision : General.loc (4:ℕ) Six.starA = P4.loc Six.starA := by
  symm
  apply (General.loc_iff (by norm_num : 1 < ((4:ℕ):ℝ)) Six.star_pos
    (lt_trans zero_lt_one Six.star_half.1)).mpr
  simpa [General.sumWave] using Six.fixed_depth.2.2.2.1

def sixthRate := scale Six.starA * (|P4.b6 Six.starA| * coefficient 4 Six.starA (P4.loc Six.starA))

theorem quartic_counterexample :
    Six.starA ∈ Ioo P4.left P4.right ∧ 0 < Six.starA ∧
    wave Six.starA (P4.loc Six.starA) + wave Six.starA (P4.loc Six.starA + 4) = 4 ∧
    P4.b4 Six.starA = 0 ∧ 0.48620062 < P4.b6 Six.starA ∧ P4.b6 Six.starA < 0.48620067 ∧
    Six.starA ∈ exceptional 4 ∧ rate 4 Six.starA = 0 ∧ 0 < sixthRate ∧
    (∃ S, Physical.Stokes Six.starA S) ∧
    ∀ S, Physical.Stokes Six.starA S → GrowthLaw Six.starA (P4.loc Six.starA) S 6 sixthRate := by
  have hi := island (p:=4) Six.star_pos (by decide)
  dsimp only at hi
  rw [same_collision] at hi
  obtain ⟨hs,hc,Y,hY,l,r,z,y,G,hj,hG,hM,he⟩ := hi
  have hres := Six.fixed_depth.2.2.2.1
  have s := crossing (p:=4) Six.star_pos (lt_trans zero_lt_one Six.star_half.1)
    (by norm_num) (by simpa using hres) l r
  have h6 : Tendsto (fun e => betaAt l z y e / e^6) (𝓝[≠] 0) (𝓝 (P4.b6 Six.starA)) :=
    six_beta hY l r s hj
  have h4 := beta_limit (p:=4) Six.star_pos (by decide) hY
  rw [same_collision] at h4
  have hlow : Tendsto (fun e => betaAt l z y e / e^4) (𝓝[≠] 0) (𝓝 (0:ℝ)) := by
    have ht : Tendsto (fun e : ℝ => e^2) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((show Tendsto (fun e : ℝ => e) (𝓝[≠] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).pow 2)
    have h := h6.mul ht
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_mem_nhdsWithin] with e hn
    have hne : e ≠ 0 := hn
    field_simp
  have hz := tendsto_nhds_unique (h4 l r hj) hlow
  exact ⟨Six.fixed_depth.1,Six.star_pos,hres,Six.star_zero,Six.fixed_depth.2.2.2.2.2.1,
    Six.fixed_depth.2.2.2.2.2.2,⟨Six.star_pos,hz⟩,by simp [rate,hz],
    mul_pos (scale_pos Six.star_pos) (mul_pos (abs_pos.mpr Six.star_sixth.ne') hc),
    hs,law_of_limit Six.star_pos hY hG hM he h6⟩

/-- The constructed complex eigenvalue realizes the same leading
coefficient as the maximum over all local spectral points. -/
theorem sixthRate_eq : sixthRate = Six.rate Six.starA := by
  rw [sixthRate,abs_of_pos Six.star_sixth,coefficient,one_div,Real.sqrt_inv,
    Six.rate,P4.amplitude,div_eq_mul_inv (P4.b6 Six.starA)]
  norm_num [P4.product,P4.slope,slope]

theorem GrowthLaw.unique {a x C D : ℝ} {p : ℕ} {S : Physical.Family}
    (h : GrowthLaw a x S p C) (k : GrowthLaw a x S p D) : C = D := by
  obtain ⟨δ,hd,kd⟩ := (h.and k).exists
  obtain ⟨r,hr,kr⟩ := (hd.and kd).exists
  exact tendsto_nhds_unique hr.2.1 kr.2.1

theorem no_positive_quartic (S : Physical.Family) (hS : Physical.Stokes Six.starA S) :
    ¬ ∃ C, 0 < C ∧ GrowthLaw Six.starA (P4.loc Six.starA) S 4 C := by
  rintro ⟨C,hC,h⟩
  have hl := (all_depths (p:=4) (by decide) Six.star_pos).2.2.2 S hS
  rw [same_collision,quartic_counterexample.2.2.2.2.2.2.2.1] at hl
  exact hC.ne (hl.unique h)

end HPTBW.AllOp
