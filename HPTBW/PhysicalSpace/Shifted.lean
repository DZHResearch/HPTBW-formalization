import HPTBW.PhysicalSpace.BranchEquiv

/-!
# Bloch shifts and their Fourier symbols

See `lifted_modes` and `bloch_symbol`.
-/

noncomputable section
namespace HPTBW.Physical

/-- Symbol in (9)–(10), evaluated at a real frequency, with its removable value. -/
def ksym (α q : ℝ) : ℝ := if α*q = 0 then 1 else Real.tanh (α*q)/(α*q)

theorem ksym_bound (α q : ℝ) : |ksym α q| ≤ 1 := by
  have aux (x : ℝ) (hx : 0 < x) : |Real.tanh x / x| ≤ 1 := by
    obtain ⟨t,_,ht⟩ := exists_hasDerivAt_eq_slope Real.tanh (fun r => 1 - Real.tanh r ^ 2)
      hx continuous_tanh.continuousOn (fun r _ => hasDerivAt_tanh r)
    simp only [Real.tanh_zero, sub_zero] at ht
    rw [abs_of_pos (div_pos (tanh_pos hx) hx), ← ht]
    exact sub_le_self _ (sq_nonneg _)
  unfold ksym
  split
  · simp
  next h =>
    rcases lt_or_gt_of_ne h with h | h
    · simpa [Real.tanh_neg] using aux _ (neg_pos.mpr h)
    exact aux _ h

theorem ksym_cancel (α q : ℝ) : α * q * ksym α q = Real.tanh (α*q) := by
  unfold ksym
  split
  next h => simp [h]
  next h => exact mul_div_cancel₀ _ h

def shiftedK (α μ : ℝ) (f : Fn) := syn (fun j : ℤ => (ksym α (j+μ) : ℂ) * cf f j)

theorem shifted_abs (α μ : ℝ) {f : Fn} (hf : Domain f) :
    Summable (fun j : ℤ => ‖(ksym α (j+μ) : ℂ) * cf f j‖) := by
  refine (sob_abs ((sobolev_iff f).mp hf)).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro j
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (ksym_bound _ _)

theorem shifted_cf (α μ : ℝ) {f : Fn} (hf : Domain f) (j : ℤ) :
    cf (shiftedK α μ f) j = (ksym α (j+μ) : ℂ) * cf f j := cf_syn (shifted_abs α μ hf) j

theorem shifted_zero {α : ℝ} (ha : 0 < α) (f : Fn) : shiftedK α 0 f = K α f := by
  simp only [shiftedK, K, add_zero, ksym, Paper.symbol, mul_eq_zero, ha.ne',
    false_or, Int.cast_eq_zero]

theorem shifted_deriv {α : ℝ} (ha : 0 < α) (μ : ℝ) {f : Fn} (hf : Domain f) :
    Bloch α μ (shiftedK α μ f) (Complex.I • disp α μ (emb f)) := by
  apply (bloch_iff ha _ _ _).mpr
  intro j
  rw [shifted_cf _ _ hf, map_smul, smul_eq_mul, coeffL_eq, disp_cf, cf_emb,
    ← ksym_cancel α (j+μ), Complex.ofReal_mul, Complex.ofReal_mul]
  ring

def phase (μ x : ℝ) := Complex.exp (Complex.I * μ * x)
def liftWave (μ : ℝ) (f : Fn) (x : ℝ) := phase μ x * f (x : Circle)

theorem phase_mode (μ x : ℝ) (j : ℤ) :
    phase μ x * fourier j (x : Circle) = phase (j+μ) x := by
  rw [fourier_coe_apply]
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  unfold T
  push_cast
  field_simp
  ring

theorem lifted_modes {a : ℤ → ℂ} (ha : Summable (fun j => ‖a j‖)) (μ x : ℝ) :
    HasSum (fun j : ℤ => a j * phase (j+μ) x) (liftWave μ (syn a) x) := by
  have h := ((ContinuousMap.evalCLM ℂ (x:Circle)).hasSum (syn_sum ha)).mul_left (phase μ x)
  refine h.congr_fun ?_
  intro j
  symm
  change phase μ x * (a j * fourier j (x:Circle)) = _
  rw [mul_left_comm, phase_mode]

/-- Action on the actual lifted wave, at every spatial point. -/
theorem bloch_symbol (α μ : ℝ) {f : Fn} (hf : Domain f) (x : ℝ) :
    HasSum (fun j : ℤ => cf f j * phase (j+μ) x) (liftWave μ f x) ∧
    HasSum (fun j : ℤ => (ksym α (j+μ):ℂ) * cf f j * phase (j+μ) x)
      (liftWave μ (shiftedK α μ f) x) := by
  have ha := sob_abs ((sobolev_iff _).mp hf)
  have he : syn (cf f) = f := cf_inj (funext (cf_syn ha))
  exact ⟨by simpa only [he] using lifted_modes ha μ x, lifted_modes (shifted_abs α μ hf) μ x⟩

end HPTBW.Physical
