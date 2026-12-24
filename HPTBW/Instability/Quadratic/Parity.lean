import HPTBW.Stokes.Uniqueness
import HPTBW.Reduction.Residual

/-! Translation by a half-period takes the normalized Stokes branch at e to
the same branch at −e. Its Fourier multiplier preserves the weighted space. -/
noncomputable section
open Filter Topology
namespace HPTBW.Paper

private def phase (j : ℤ) : ℝ := (-1 : ℝ)^j

private theorem phase_neg (j : ℤ) : phase (-j) = phase j := by
  unfold phase
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

private theorem phase_abs (j : ℤ) : |phase j| = 1 := abs_neg_one_zpow j

private theorem phase_mul (j k : ℤ) : phase (j-k)*phase k = phase j := by
  unfold phase
  rw [← zpow_add₀ (by norm_num), sub_add_cancel]

private def turn (f : Profile) : Profile := fun j => phase j * f j

private theorem turn_turn (f : Profile) : turn (turn f) = f := by
  funext j
  have h := phase_mul 0 j
  rw [zero_sub, phase_neg, show phase 0 = 1 by simp [phase]] at h
  rw [turn, turn, ← mul_assoc, h, one_mul]

private theorem turn_conv (f g : Profile) (j : ℤ) :
    conv (turn f) (turn g) j = phase j * conv f g j := by
  rw [conv, conv, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [turn, turn, mul_mul_mul_comm, phase_mul]

private theorem turn_smooth {f : Profile} (h : SmoothEven f) : SmoothEven (turn f) := by
  constructor
  · intro j
    rw [turn, turn, phase_neg, h.1]
  · intro n
    simpa only [turn, abs_mul, phase_abs, one_mul] using h.2 n

private def opposite (S : Stokes) : Stokes :=
  ⟨fun e => turn (S.η (-e)), fun e => turn (S.u (-e)), fun e => S.c (-e)⟩

private theorem opposite_branch {α : ℝ} {S : Stokes} (h : Branch α S) :
    Branch α (opposite S) := by
  have hn : Tendsto (fun e : ℝ => -e) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℝ))
  have hs {f : ℝ → Profile} (hf : small f) : small (fun e => turn (f (-e))) := by
    unfold small at *
    simpa only [turn, abs_mul, phase_abs, one_mul, Function.comp_def] using hf.comp hn
  refine ⟨by simp [opposite,h.1], ?_, hs h.2.2.1, hs h.2.2.2.1, ?_⟩
  · simpa only [opposite, ContinuousAt, neg_zero, Function.comp_def] using h.2.1.tendsto.comp hn
  filter_upwards [hn.eventually h.2.2.2.2] with e he
  obtain ⟨hη,hu,h1,hj⟩ := he
  refine ⟨turn_smooth hη, turn_smooth hu, ?_, ?_⟩
  · simp only [opposite, turn, phase, zpow_one]
    linarith
  intro j
  obtain ⟨a,b⟩ := hj j
  dsimp only [opposite]
  rw [turn_conv, turn_conv]
  unfold turn
  constructor
  · linear_combination phase j * a
  · linear_combination phase j * b

private theorem opposite_profiles {α : ℝ} {S : Stokes} (ha : 0 < α) (hS : Branch α S) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), S.η (-e) = turn (S.η e) ∧ S.u (-e) = turn (S.u e) ∧
      S.c (-e) = S.c e := by
  filter_upwards [local_unique ha hS (opposite_branch hS)] with e he
  obtain ⟨hη,hu,hc⟩ := he
  simp only [opposite] at hη hu hc
  simp only [hη, hu, turn_turn, hc, and_self]

private def turnW (f : W) : W := by
  refine ⟨fun j => (phase j : ℂ)*f j, ?_⟩
  apply memℓp_gen
  simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, phase_abs] using
    (wiener_hasSum_norm f).summable

private def turnV (v : Vector) : Vector := fun j =>
  ((phase j:ℂ)*(v j).1, (phase j:ℂ)*(v j).2)

private theorem turn_emit (α : ℝ) (u : W × W) :
    emit α (turnW u.1, turnW u.2) = turnV (emit α u) := by
  funext j
  apply Prod.ext <;> dsimp only [emit, turnV, unpack, turnW] <;> ring

private theorem turn_cross (f : Profile) (g : ℤ → ℂ) (j : ℤ) :
    cross (turn f) (fun k => (phase k:ℂ)*g k) j = (phase j:ℂ) * cross f g j := by
  rw [cross, cross, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [turn, Complex.ofReal_mul, mul_mul_mul_comm, ← Complex.ofReal_mul, phase_mul]

private theorem turn_linearized {α e μ : ℝ} {S : Stokes}
    (hη : S.η (-e) = turn (S.η e)) (hu : S.u (-e) = turn (S.u e)) (hc : S.c (-e) = S.c e)
    (v : Vector) :
    linearized α S (-e) μ (turnV v) = turnV (linearized α S e μ v) := by
  funext j
  dsimp only [linearized, turnV]
  rw [hη, hu, hc, turn_cross, turn_cross, turn_cross]
  apply Prod.ext <;> dsimp only <;> ring

/-- The covariance includes all Fourier modes, for any Floquet parameter. -/
theorem flip_eigen {α : ℝ} {S : Stokes} (ha : 0 < α) (hS : Branch α S) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ (μ : ℝ) (l : ℂ) (u : W × W), emit α u ≠ 0 →
      linearized α S e μ (emit α u) = l • emit α u →
      ∃ w : W × W, w ≠ 0 ∧ linearized α S (-e) μ (emit α w) = l • emit α w := by
  filter_upwards [opposite_profiles ha hS] with e he
  intro μ l u hn hl
  refine ⟨(turnW u.1,turnW u.2), ?_, ?_⟩
  · intro hz
    have h := turn_emit α u
    rw [hz, emit_zero] at h
    apply hn
    funext j
    have hj := congrFun h.symm j
    have hp : (phase j : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (zpow_ne_zero j (by norm_num : (-1:ℝ) ≠ 0))
    apply Prod.ext
    · exact (mul_eq_zero.mp (congrArg Prod.fst hj)).resolve_left hp
    · exact (mul_eq_zero.mp (congrArg Prod.snd hj)).resolve_left hp
  · rw [turn_emit, turn_linearized he.1 he.2.1 he.2.2, hl]
    funext j
    apply Prod.ext <;> simp only [turnV, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> ring

end HPTBW.Paper
