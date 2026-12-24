import HPTBW.Stokes.Carrier
import Mathlib.Tactic.LinearCombination

/-! The unweighted coordinates of an arbitrary small steady branch.
Only the original equations, evenness, and absolute summability are used. -/

noncomputable section
namespace HPTBW
open Paper Filter Topology

private def rawOf (a : Profile) : Wiener := by
  classical
  exact if h : Memℓp (fun j => (a j : ℂ)) 1 then ⟨fun j => a j, h⟩ else 0

private theorem rawOf_apply {a : Profile} (ha : SmoothEven a) (j : ℤ) :
    rawOf a j = (a j : ℂ) := by
  have hs : Memℓp (fun k => (a k : ℂ)) 1 := by
    apply memℓp_gen
    simpa [Complex.norm_real, Real.norm_eq_abs] using ha.2 0
  rw [rawOf, dite_eq_left hs]

private theorem rawOf_tendsto {f : ℝ → Profile} (hf : small f)
    (hg : ∀ᶠ e in 𝓝 (0:ℝ), SmoothEven (f e)) :
    Tendsto (fun e => rawOf (f e)) (𝓝 0) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  unfold small at hf
  apply hf.congr'
  filter_upwards [hg] with e he
  simpa only [rawOf_apply he, Complex.norm_real, Real.norm_eq_abs] using
    (wiener_hasSum_norm (rawOf (f e))).tsum_eq

def rawη (S : Stokes) (e : ℝ) : Wiener := rawOf (S.η e)
def rawU (α : ℝ) (S : Stokes) (e : ℝ) : Wiener := (c₀ α : ℂ)⁻¹ • rawOf (S.u e)
def rawD (α : ℝ) (S : Stokes) (e : ℝ) : ℂ := (S.c e : ℂ) / (c₀ α : ℂ) - 1

variable {α e : ℝ} {S : Stokes}

theorem rawη_apply (hs : Steady α e S) (j : ℤ) :
    rawη S e j = (S.η e j : ℂ) := rawOf_apply hs.1 j

theorem rawU_apply (hs : Steady α e S) (j : ℤ) :
    rawU α S e j = (S.u e j : ℂ) / (c₀ α : ℂ) := by
  change (c₀ α : ℂ)⁻¹ * rawOf (S.u e) j = _
  rw [rawOf_apply hs.2.1, div_eq_mul_inv, mul_comm]

theorem rawη_tendsto (hs : Branch α S) : Tendsto (rawη S) (𝓝 0) (𝓝 0) :=
  rawOf_tendsto hs.2.2.1 (hs.2.2.2.2.mono fun _ he => he.1)

theorem rawU_tendsto (_ha : 0 < α) (hs : Branch α S) :
    Tendsto (rawU α S) (𝓝 0) (𝓝 0) := by
  have hu := rawOf_tendsto hs.2.2.2.1 (hs.2.2.2.2.mono fun _ he => he.2.1)
  unfold rawU
  simpa only [smul_zero] using hu.const_smul ((c₀ α : ℂ)⁻¹)

theorem rawD_tendsto (ha : 0 < α) (hs : Branch α S) :
    Tendsto (rawD α S) (𝓝 0) (𝓝 0) := by
  have hc : (c₀ α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (carrier_c₀_pos ha).ne'
  unfold rawD
  simpa only [hs.1, div_self hc, sub_self] using
    (hs.2.1.tendsto.ofReal.div_const (c₀ α : ℂ)).sub_const 1

private theorem raw_ηu (hs : Steady α e S) (j : ℤ) :
    convL (rawη S e) (rawU α S e) j = (conv (S.η e) (S.u e) j : ℂ) / (c₀ α : ℂ) := by
  rw [convL_apply, conv, Complex.ofReal_tsum, ← tsum_div_const]
  exact tsum_congr (fun k => by rw [rawη_apply hs, rawU_apply hs, Complex.ofReal_mul, mul_div_assoc])

private theorem raw_uu (hs : Steady α e S) (j : ℤ) :
    convL (rawU α S e) (rawU α S e) j = (conv (S.u e) (S.u e) j : ℂ) / (c₀ α : ℂ)^2 := by
  rw [convL_apply, conv, Complex.ofReal_tsum, ← tsum_div_const]
  exact tsum_congr (fun k => by rw [rawU_apply hs, rawU_apply hs, Complex.ofReal_mul,
    div_mul_div_comm, sq])

private theorem raw_first (hs : Steady α e S) :
    rawU α S e = rawη S e + rawD α S e • rawη S e - convL (rawη S e) (rawU α S e) := by
  apply lp.ext
  funext j
  simp only [lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, raw_ηu hs, rawU_apply hs, rawη_apply hs, rawD]
  have h1 := congrArg Complex.ofReal (hs.2.2.2 j).1
  push_cast at h1
  rw [sub_mul, one_mul, add_sub_cancel, div_mul_eq_mul_div, h1, add_div, add_sub_cancel_right]

private theorem raw_second (hs : Steady α e S) (j : ℤ) :
    (1 + rawD α S e) * rawU α S e j =
      (symbol α j : ℂ) / (c₀ α : ℂ)^2 * rawη S e j +
        (1/2 : ℂ) * convL (rawU α S e) (rawU α S e) j := by
  have h2 := congrArg Complex.ofReal (hs.2.2.2 j).2
  push_cast at h2
  rw [raw_uu hs, rawU_apply hs, rawη_apply hs, rawD, add_sub_cancel, div_mul_div_comm, h2]
  ring

/-- Exact reduction in the unweighted space. The equation at frequency one
is retained separately because the inverse annihilates the two carrier modes. -/
theorem raw_eqs (ha : 0 < α) (hs : Branch α S) :
    ∀ᶠ e in 𝓝 (0:ℝ),
      let η := rawη S e
      let U := rawU α S e
      let d := rawD α S e
      η = (e:ℂ) • ((1/2:ℂ) • phi) +
          Rop α (convL η U + (1/2:ℂ) • convL U U - d • (η+U)) ∧
      U = η + d • η - convL η U ∧
      (η 1 + U 1) * d = (convL η U + (1/2:ℂ) • convL U U) 1 ∧
      η 1 = (e:ℂ)/2 := by
  filter_upwards [hs.2.2.2.2] with e he
  let η := rawη S e
  let U := rawU α S e
  let d := rawD α S e
  let Q := convL η U + (1/2:ℂ) • convL U U
  have hη : η 1 = (e:ℂ)/2 := by
    have h := congrArg Complex.ofReal he.2.2.1
    push_cast at h
    rw [show η 1 = _ from rawη_apply he 1, ← h]
    ring
  have balance (j : ℤ) :
      Q j - d * (η j + U j) = η j * (1 - (symbol α j : ℂ) / (c₀ α : ℂ)^2) := by
    have h1 : U j = η j + d * η j - convL η U j :=
      congrArg (fun v : Wiener => v j) (raw_first he)
    have h2 : (1 + d) * U j = (symbol α j : ℂ) / (c₀ α : ℂ)^2 * η j +
        (1/2:ℂ) * convL U U j := raw_second he j
    change convL η U j + (1/2:ℂ) * convL U U j - d * (η j + U j) = _
    linear_combination h1 - h2
  refine ⟨?_, raw_first he, ?_, hη⟩
  · apply lp.ext
    funext j
    change η j = (e:ℂ) * ((1/2:ℂ) * phi j) + Rop α (Q - d • (η+U)) j
    rw [phi_apply, Rop_apply ha]
    split
    · next hj =>
      have ht : η j = η 1 := by
        rcases hj with rfl | rfl
        · rfl
        · exact (rawη_apply he (-1)).trans
            ((congrArg Complex.ofReal (he.1.1 1)).trans (rawη_apply he 1).symm)
      rw [ht, hη]
      ring
    · next hj =>
      rw [mul_zero, mul_zero, zero_add]
      change η j = (Q j - d * (η j + U j)) / _
      rw [balance, mul_div_cancel_right₀ _ (carrier_ne ha (not_or.mp hj).1 (not_or.mp hj).2)]
  · have ht := balance 1
    have hc : (c₀ α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (carrier_c₀_pos ha).ne'
    have hk : (symbol α 1 : ℂ) = (c₀ α : ℂ)^2 := by
      rw [← Complex.ofReal_pow, carrier_c₀_sq ha]
      simp [symbol]
    rw [hk, div_self (pow_ne_zero 2 hc), sub_self, mul_zero] at ht
    change (η 1 + U 1) * d = Q 1
    rw [mul_comm]
    exact (sub_eq_zero.mp ht).symm

end HPTBW

