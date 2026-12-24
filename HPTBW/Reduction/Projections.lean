import HPTBW.Reduction.BaseInverse
import HPTBW.Reduction.Schur
import HPTBW.Stokes.CarrierSquares

/-!
# Coordinates of the resonant subspace

See `JT0` and `JN1V`.
-/

noncomputable section
namespace HPTBW

/-- A physical Fourier amplitude enters the weighted space with the factor wt j. -/
private def insertLine (j : ℤ) (ρ : ℝ) : ℂ →L[ℂ] W × W :=
  let L := (wt j : ℂ) • lp.singleContinuousLinearMap ℂ (fun _ : ℤ => ℂ) 1 j
  L.prod ((ρ : ℂ) • L)

private def readLine (j : ℤ) (ρ : ℝ) : (W × W) →L[ℂ] ℂ :=
  let E := (wt j : ℂ)⁻¹ • lp.evalCLM ℂ (fun _ : ℤ => ℂ) 1 j
  (2 : ℂ)⁻¹ • (E.comp (ContinuousLinearMap.fst ℂ W W) +
    (ρ : ℂ)⁻¹ • E.comp (ContinuousLinearMap.snd ℂ W W))

/-- Injection in the order n = −2, m = 0, normalized in physical coefficients. -/
def V (α x : ℝ) : Two →L[ℂ] W × W :=
  (insertLine (-2) (slopeA x (wave α x))).comp (ContinuousLinearMap.fst ℂ ℂ ℂ) +
    (insertLine 0 (slopeB x (wave α x))).comp (ContinuousLinearMap.snd ℂ ℂ ℂ)

/-- Dual coordinates on the two resonant modes. -/
def J (α x : ℝ) : (W × W) →L[ℂ] Two :=
  (readLine (-2) (slopeA x (wave α x))).prod (readLine 0 (slopeB x (wave α x)))

private theorem readLine_apply (j : ℤ) (ρ : ℝ) (u : W × W) :
    readLine j ρ u = (unpack u.1 j + unpack u.2 j / (ρ : ℂ)) / 2 := by
  change (2 : ℂ)⁻¹ * ((wt j : ℂ)⁻¹ * u.1 j + (ρ : ℂ)⁻¹ * ((wt j : ℂ)⁻¹ * u.2 j)) = _
  simp only [unpack, div_eq_mul_inv]
  ring

theorem J_apply (α x : ℝ) (u : W × W) :
    J α x u = ((unpack u.1 (-2) + unpack u.2 (-2)/(slopeA x (wave α x):ℂ))/2,
      (unpack u.1 0 + unpack u.2 0/(slopeB x (wave α x):ℂ))/2) :=
  Prod.ext (readLine_apply _ _ _) (readLine_apply _ _ _)

private theorem insertLine_apply (k : ℤ) (ρ : ℝ) (v : ℂ) (j : ℤ) :
    pairAt (insertLine k ρ v) j =
      if j = k then ((wt j : ℂ)*v, (ρ : ℂ)*((wt j : ℂ)*v)) else 0 := by
  change ((wt k : ℂ)*(lp.single (E := fun _ : ℤ => ℂ) 1 k v j),
    (ρ : ℂ)*((wt k : ℂ)*lp.single (E := fun _ : ℤ => ℂ) 1 k v j)) = _
  by_cases h : j = k
  · subst j
    simp
  · rw [ite_eq_right h, lp.single_apply_ne _ _ _ h]
    simp

theorem pairAt_V (α x : ℝ) (v : Two) (j : ℤ) :
    pairAt (V α x v) j =
      if j = -2 then ((wt j : ℂ)*v.1, (slopeA x (wave α x):ℂ)*((wt j : ℂ)*v.1))
      else if j = 0 then ((wt j : ℂ)*v.2, (slopeB x (wave α x):ℂ)*((wt j : ℂ)*v.2))
      else 0 := by
  change pairAt (insertLine (-2) (slopeA x (wave α x)) v.1) j +
    pairAt (insertLine 0 (slopeB x (wave α x)) v.2) j = _
  rw [insertLine_apply, insertLine_apply]
  by_cases h : j = -2
  · subst j
    norm_num
  · simp [h]

theorem unpack_V (α x : ℝ) (v : Two) (j : ℤ) :
    (unpack (V α x v).1 j, unpack (V α x v).2 j) =
      if j = -2 then (v.1, (slopeA x (wave α x):ℂ)*v.1)
      else if j = 0 then (v.2, (slopeB x (wave α x):ℂ)*v.2) else 0 := by
  have hw := Complex.ofReal_ne_zero.mpr (wt_pos j).ne'
  change (((pairAt (V α x v) j).1 / (wt j : ℂ)), ((pairAt (V α x v) j).2 / (wt j : ℂ))) = _
  rw [pairAt_V]
  split_ifs <;> apply Prod.ext <;> dsimp <;> field_simp <;> simp

theorem JV {α x : ℝ} (ha : 0 < α) (hx : 0 < x) (hr : wave α x + wave α (x+2) = 2)
    (v : Two) : J α x (V α x v) = v := by
  obtain ⟨hn, hm⟩ := endpoints ha hx hr
  have hn' := Complex.ofReal_ne_zero.mpr hn.1
  have hm' := Complex.ofReal_ne_zero.mpr hm.1
  have en := unpack_V α x v (-2)
  have em := unpack_V α x v 0
  norm_num at en em
  rw [J_apply]
  rw [en.1, en.2, em.1, em.2]
  apply Prod.ext <;> dsimp <;> field_simp <;> ring

theorem VJ (α x : ℝ) (u : W × W) (j : ℤ) :
    pairAt (V α x (J α x u)) j = baseProj α x j (pairAt u j) := by
  rw [pairAt_V, J_apply]
  by_cases hn : j = -2
  · subst j
    norm_num [baseProj, pairAt, modeProj, unpack, wt]
    constructor
    · ring
    · left; ring
  by_cases hm : j = 0
  · subst j
    norm_num [baseProj, pairAt, modeProj, unpack, wt]
  simp [hn, hm, baseProj]

theorem T0V {α x : ℝ} (ha : 0 < α) (hx : 0 < x) (hr : wave α x + wave α (x+2) = 2)
    {T0 : WOp2}
    (hT : ∀ u j, pairAt (T0 u) j = ((x - j : ℝ):ℂ)⁻¹ • pencil α x j (pairAt u j))
    (v : Two) : T0 (V α x v) = 0 := by
  obtain ⟨hn, hm⟩ := endpoints ha hx hr
  apply pairAt_ext
  intro j
  rw [hT, pairAt_V]
  change _ = (0 : ℂ × ℂ)
  split_ifs with h k
  · subst j
    rw [(hn.2.2.1 _).mpr rfl, smul_zero]
  · subst j
    rw [(hm.2.2.1 _).mpr rfl, smul_zero]
  · simp [pencil]

private theorem readLine_zero {α x ρ : ℝ} {j : ℤ} (he : Endpoint α x j ρ)
    {T0 : WOp2}
    (hT : ∀ u i, pairAt (T0 u) i = ((x - i : ℝ):ℂ)⁻¹ • pencil α x i (pairAt u i))
    (u : W × W) : readLine j ρ (T0 u) = 0 := by
  have hn := Complex.ofReal_ne_zero.mpr he.1
  have hw := Complex.ofReal_ne_zero.mpr (wt_pos j).ne'
  have hl := he.2.2.2.1 (pairAt u j)
  rw [readLine_apply]
  change (((pairAt (T0 u) j).1 / (wt j : ℂ) +
    (pairAt (T0 u) j).2 / (wt j : ℂ) / (ρ : ℂ)) / 2) = 0
  rw [hT]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, eq_neg_of_add_eq_zero_right hl]
  field_simp
  ring

theorem JT0 {α x : ℝ} (ha : 0 < α) (hx : 0 < x) (hr : wave α x + wave α (x+2) = 2)
    {T0 : WOp2}
    (hT : ∀ u j, pairAt (T0 u) j = ((x - j : ℝ):ℂ)⁻¹ • pencil α x j (pairAt u j))
    (u : W × W) : J α x (T0 u) = 0 := by
  obtain ⟨hn, hm⟩ := endpoints ha hx hr
  exact Prod.ext (readLine_zero hn hT u) (readLine_zero hm hT u)

private theorem unpack_sum_pair (u v : W) (j : ℤ) :
    unpack (u + v) j = unpack u j + unpack v j :=
  add_div (u j) (v j) (wt j : ℂ)

/-- The fundamental harmonic only shifts by one, so the compressed
first-order operator vanishes on both input columns. -/
theorem JN1V (α x : ℝ) {N₁ : WOp2}
    (hN : ∀ u, N₁ u = (wc phi u.1 + wc phi u.2, wc phi u.2))
    (v : Two) : J α x (N₁ (V α x v)) = 0 := by
  have hv (j : ℤ) (hn : j ≠ -2) (hm : j ≠ 0) :
      unpack (V α x v).1 j = 0 ∧ unpack (V α x v).2 j = 0 := by
    have h := unpack_V α x v j
    rw [ite_eq_right hn, ite_eq_right hm] at h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  obtain ⟨h₁, h₂⟩ := hv (-3) (by decide) (by decide)
  obtain ⟨h₃, h₄⟩ := hv (-1) (by decide) (by decide)
  obtain ⟨h₅, h₆⟩ := hv 1 (by decide) (by decide)
  rw [J_apply, hN]
  norm_num [unpack_sum_pair, unpack_wc_phi, h₁, h₂, h₃, h₄, h₅, h₆]

#print axioms unpack_V
#print axioms J_apply
#print axioms JV
#print axioms VJ
#print axioms T0V
#print axioms JT0
#print axioms JN1V
end HPTBW
