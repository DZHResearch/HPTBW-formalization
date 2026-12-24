import HPTBW.Instability.Quintic.FiveJetSymBase
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Taylor coefficients of the symbols. Displaced Fourier modes have quadratic
and quartic corrections and the rescaled spectral parameter first enters at order five. -/
noncomputable section
open Filter Topology
namespace HPTBW.Five

private theorem fst_an (z : ℂ) : AnalyticAt ℂ Prod.fst ((0,z):Two) :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _

private theorem an_pow (z : ℂ) (n : ℕ) : AnalyticAt ℂ (fun p : Two => p.1^n) (0,z) :=
  (fst_an z).pow n

private theorem an_mul {f g : Two → ℂ} {z : ℂ} (h : AnalyticAt ℂ f (0,z)) (k : AnalyticAt ℂ g (0,z)) :
    AnalyticAt ℂ (fun p => f p * g p) (0,z) := h.mul k

private theorem an_add {f g : Two → ℂ} {z : ℂ} (h : AnalyticAt ℂ f (0,z)) (k : AnalyticAt ℂ g (0,z)) :
    AnalyticAt ℂ (fun p => f p + g p) (0,z) := h.add k

theorem jet_fst_pow (k n : ℕ) (z : ℂ) :
    jet n (fun p => p.1 ^ k) z = if n = k then (1:ℂ) else 0 := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero]
    exact jet_const _ _ _
  | succ k ih =>
    simp only [pow_succ]
    rw [jet_mul n (an_pow z k) (fst_an z),Finset.sum_eq_single k]
    · rw [ih,jet_fst]
      simp only [ite_true,one_mul]
      simp only [show n-k = 1 ↔ n = k+1 by omega]
    · intro i _ hi
      simp [ih,hi]
    · intro hk
      simp only [Finset.mem_range] at hk
      simp [ih,jet_fst,show n-k ≠ 1 by omega]

private theorem jet_scalar {f : Two → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f (0,z))
    (c : ℂ) (n : ℕ) : jet n (fun p => c * f p) z = c * jet n f z :=
  jet_clm (c • ContinuousLinearMap.id ℂ ℂ) n hf

theorem jet_deltaC (d D : ℝ) (z : ℂ) (n : ℕ) :
    jet n (deltaC d D) z = (if n=2 then (d:ℂ) else 0) + (if n=4 then (D:ℂ) else 0) := by
  unfold deltaC
  rw [jet_add n (an_mul analyticAt_const (an_pow z 2)) (an_mul analyticAt_const (an_pow z 4)),
    jet_scalar (an_pow z 2),jet_scalar (an_pow z 4),jet_fst_pow,jet_fst_pow]
  simp [mul_ite]

theorem jet_freqN (a : ℝ) (c : Center) (z : ℂ) (n : ℕ) :
    jet n (freqN a c) z = (if n=0 then (s0 a:ℂ) else 0) +
      ((if n=2 then (c.f:ℂ) else 0) + (if n=4 then (c.F:ℂ) else 0)) +
      (if n=5 then z else 0) := by
  have h := deltaC_an c.f c.F z
  have h5 := an_pow z 5
  have hz : AnalyticAt ℂ Prod.snd ((0,z):Two) := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _
  change jet n (fun p => (s0 a:ℂ) + deltaC c.f c.F p + p.1^5*p.2) z = _
  rw [jet_add n (an_add analyticAt_const h) (an_mul h5 hz),jet_add n analyticAt_const h,
    jet_const,jet_deltaC,jet_mul n h5 hz]
  simp only [jet_fst_pow,jet_snd,ite_mul,zero_mul,one_mul,Finset.sum_ite_eq',
    Finset.mem_range,Nat.lt_succ_iff]
  split_ifs <;> first | rfl | omega

private theorem jet_delta_mul {f : Two → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f (0,z))
    (d D : ℝ) (n : ℕ) :
    jet n (fun p => deltaC d D p * f p) z =
      (if 2 ≤ n then (d:ℂ)*jet (n-2) f z else 0) +
      (if 4 ≤ n then (D:ℂ)*jet (n-4) f z else 0) := by
  rw [jet_mul n (deltaC_an d D z) hf]
  simp only [jet_deltaC,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_range,Nat.lt_succ_iff]

private theorem dslope_real_eq {g : ℂ → ℂ} {f : ℝ → ℝ} (hg : AnalyticAt ℂ g 0)
    (h : ∀ e : ℝ, g e = (f e:ℂ)) (e : ℝ) : dslope g 0 e = ((dslope f 0 e:ℝ):ℂ) := by
  have hz := h 0
  rw [Complex.ofReal_zero] at hz
  by_cases he : e = 0
  · subst e
    rw [Complex.ofReal_zero,dslope_same,dslope_same]
    have hd : HasDerivAt g (deriv g 0) ((0:ℝ):ℂ) := by
      rw [Complex.ofReal_zero]
      exact hg.differentiableAt.hasDerivAt
    have h1 : HasDerivAt f (deriv g 0).re 0 := by simpa [h] using hd.real_of_complex
    have h2 : HasDerivAt (fun e : ℝ => (f e:ℂ)) (deriv g 0) 0 := by
      simpa only [h] using hd.comp_ofReal
    exact h2.unique h1.differentiableAt.hasDerivAt.ofReal_comp
  · rw [dslope_of_ne _ (Complex.ofReal_ne_zero.mpr he),dslope_of_ne _ he]
    simp [slope,h,hz]

private theorem shiftedK_deriv {a q : ℝ} (ha : 0 < a) (hq : q ≠ 0) :
    dslope (shiftedK a q) 0 0 = (kp a q:ℂ) ∧
    dslope (dslope (shiftedK a q) 0) 0 0 = (kk a q:ℂ) := by
  have h := shiftedK_an ha hq
  have eq := dslope_real_eq h (shiftedK_real a q)
  have h2 := dslope_real_eq (h.dslope 0) eq 0
  have h1 := eq 0
  rw [Complex.ofReal_zero] at h1 h2
  refine ⟨?_,by rw [kk,h2,Complex.ofReal_re]⟩
  rw [h1,dslope_same,← kp_deriv ha hq]
  simp [deriv_comp_const_add]

private theorem jet_delta_comp {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (d D : ℝ) (z : ℂ) (n : ℕ) :
    jet n (fun p => g (deltaC d D p)) z = (if n = 0 then g 0 else 0) +
      ((if 2 ≤ n then (d:ℂ)*jet (n-2) (fun p => dslope g 0 (deltaC d D p)) z else 0) +
       (if 4 ≤ n then (D:ℂ)*jet (n-4) (fun p => dslope g 0 (deltaC d D p)) z else 0)) := by
  have h := deltaC_an d D z
  have h' : AnalyticAt ℂ (dslope g 0) (deltaC d D (0,z)) := by
    simpa [deltaC] using hg.dslope 0
  have hd : AnalyticAt ℂ (fun p => dslope g 0 (deltaC d D p)) (0,z) := h'.comp h
  have he : (fun p => g (deltaC d D p)) =
      fun p => g 0 + deltaC d D p * dslope g 0 (deltaC d D p) := by
    funext p
    have h1 := sub_smul_dslope g 0 (deltaC d D p)
    rw [sub_zero,smul_eq_mul] at h1
    rw [h1,add_sub_cancel]
  rw [he,jet_add n analyticAt_const (an_mul h hd),jet_const,jet_delta_mul hd]

theorem jet_kSym {a : ℝ} (ha : 0 < a) (hx : 1/2 < P3.loc a) (c : Center) (j : ℤ)
    (z : ℂ) (n : ℕ) (hn : n ≤ 5) :
    jet n (kSym a c j) z = ((kj a c j (kk a (q0 a j)) n:ℝ):ℂ) := by
  have h := shiftedK_an ha (q_ne ha hx j)
  obtain ⟨h1,h2⟩ := shiftedK_deriv ha (q_ne ha hx j)
  have h0 : shiftedK a (q0 a j) 0 = (scaledK a (q0 a j):ℂ) := by
    simpa only [Complex.ofReal_zero,add_zero] using shiftedK_real a (q0 a j) 0
  have e1 := jet_delta_comp h c.d c.D z
  have e2 := jet_delta_comp (h.dslope 0) c.d c.D z
  have e3 := jet_delta_comp ((h.dslope 0).dslope 0) c.d c.D z
  unfold kSym
  interval_cases n <;> simp only [e1,e2,e3,h0,h1,h2] <;> norm_num [kj] <;> ring

private theorem uSym_rec {a : ℝ} (ha : 0 < a) (hx : 1/2 < P3.loc a) (c : Center) (j : ℤ)
    (z : ℂ) (n : ℕ) :
    (q0 a j:ℂ) * jet n (uSym a c j) z +
      ((if 2 ≤ n then (c.d:ℂ)*jet (n-2) (uSym a c j) z else 0) +
       (if 4 ≤ n then (c.D:ℂ)*jet (n-4) (uSym a c j) z else 0)) =
      jet n (freqN a c) z := by
  have hu := uSym_an ha hx c j z
  have hd := deltaC_an c.d c.D z
  have hq : (q0 a j:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (q_ne ha hx j)
  have hp : AnalyticAt ℂ (fun p => (q0 a j:ℂ) + deltaC c.d c.D p) (0,z) :=
    analyticAt_const.add hd
  have he := jet_congr_real n
    (an_add (an_mul (analyticAt_const (v := (q0 a j:ℂ))) hu) (an_mul hd hu))
    (freqN_an a c z)
  rw [jet_add n (an_mul analyticAt_const hu) (an_mul hd hu),jet_scalar hu,jet_delta_mul hu] at he
  apply he
  have ht : Tendsto (fun e : ℝ => ((e:ℂ),z)) (𝓝 0) (𝓝 ((0,z):Two)) :=
    (by simpa using Complex.continuous_ofReal.tendsto (0:ℝ) :
      Tendsto (fun e : ℝ => (e:ℂ)) (𝓝 0) (𝓝 0)).prodMk_nhds tendsto_const_nhds
  have hne : (q0 a j:ℂ) + deltaC c.d c.D (0,z) ≠ 0 := by simpa [deltaC] using hq
  filter_upwards [ht.eventually (hp.continuousAt.eventually_ne hne)]
    with e he'
  rw [← add_mul,uSym,mul_div_cancel₀ _ he']

private theorem uj_rec {a : ℝ} (ha : 0 < a) (hx : 1/2 < P3.loc a) (c : Center) (j : ℤ)
    (z : ℂ) (n : ℕ) (hn : n ≤ 5) :
    (q0 a j:ℂ) * uj a c j z n +
      ((if 2 ≤ n then (c.d:ℂ)*uj a c j z (n-2) else 0) +
       (if 4 ≤ n then (c.D:ℂ)*uj a c j z (n-4) else 0)) =
      jet n (freqN a c) z := by
  have hq : (q0 a j:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (q_ne ha hx j)
  rw [jet_freqN]
  interval_cases n <;> norm_num [uj,u4,u2,u0] <;> field_simp <;> ring

theorem jet_uSym {a : ℝ} (ha : 0 < a) (hx : 1/2 < P3.loc a) (c : Center) (j : ℤ)
    (z : ℂ) (n : ℕ) (hn : n ≤ 5) :
    jet n (uSym a c j) z = uj a c j z n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hq : (q0 a j:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (q_ne ha hx j)
    have h := (uSym_rec ha hx c j z n).trans (uj_rec ha hx c j z n hn).symm
    have h2 : ∀ _ : 2 ≤ n, jet (n-2) (uSym a c j) z = uj a c j z (n-2) :=
      fun _ => ih _ (by omega) (by omega)
    have h4 : ∀ _ : 4 ≤ n, jet (n-4) (uSym a c j) z = uj a c j z (n-4) :=
      fun _ => ih _ (by omega) (by omega)
    apply mul_left_cancel₀ hq
    by_cases he : 2 ≤ n
    · by_cases hu : 4 ≤ n
      · simp only [h2 he,h4 hu,add_left_inj] at h
        exact h
      · simp only [h2 he,ite_eq_right hu,add_left_inj] at h
        exact h
    · have hu : ¬4 ≤ n := by omega
      simp only [ite_eq_right he,ite_eq_right hu,add_left_inj] at h
      exact h

end HPTBW.Five
