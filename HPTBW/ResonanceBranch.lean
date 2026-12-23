import HPTBW.ResonanceImplicit
import HPTBW.GeneralResonance

/-! Collision parameter on the physical depth axis. At zero use the signed
dispersion q sqrt(tanhc(aq)/tanhc(a)), allowing q to cross zero. -/
noncomputable section
namespace HPTBW.General
open Set Filter Topology
set_option maxHeartbeats 800000

private theorem joint_wave {a q : ℝ} {t r : ℝ → ℝ}
    (ht : ∀ x, AnalyticAt ℝ t x) (ht0 : t a ≠ 0)
    (hr : AnalyticAt ℝ r (q*t (a*q)/t a)) :
    AnalyticAt ℝ (fun u : ℝ × ℝ => r (u.2 * t (u.1*u.2) / t u.1)) (a,q) := by
  have h₁ : AnalyticAt ℝ (fun u : ℝ × ℝ => u.1) (a,q) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _
  have h₂ : AnalyticAt ℝ (fun u : ℝ × ℝ => u.2) (a,q) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _
  have ht₁ := (ht a).comp (f := fun u : ℝ × ℝ => u.1) h₁
  have ht₂ := (ht (a*q)).comp (f := fun u : ℝ × ℝ => u.1*u.2) (h₁.mul h₂)
  have h := (h₂.mul ht₂).div ht₁ ht0
  exact hr.comp (f := fun u : ℝ × ℝ => u.2 * t (u.1*u.2) / t u.1) h

theorem wave_analytic {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    AnalyticAt ℝ (fun u : ℝ × ℝ => wave u.1 u.2) (a,q) :=
  joint_wave (a := a) (q := q) (r := Real.sqrt) tanh_analytic (tanh_pos ha).ne'
    (sqrt_analytic (div_pos (mul_pos hq (tanh_pos (mul_pos ha hq))) (tanh_pos ha)))

private theorem hderiv {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    HasDerivAt (wave a) (deriv (wave a) q) q := by
  have hf : AnalyticAt ℝ (wave a) q :=
    (wave_analytic ha hq).comp (f := fun t => (a,t)) (analyticAt_const.prod analyticAt_id)
  exact hf.differentiableAt.hasDerivAt

theorem loc_analytic {p a : ℝ} (hp : 1 < p) (ha : 0 < a) :
    AnalyticAt ℝ (loc p) a := by
  let x := loc p a
  obtain ⟨hx,hx'⟩ := loc_spec hp ha
  have hy : 0 < x + p := add_pos hx (zero_lt_one.trans hp)
  let F := fun u : ℝ × ℝ => sumWave p u.1 u.2 - p
  have hf : AnalyticAt ℝ F (a,x) := by
    have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt (a,x)
    have h₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt (a,x)
    have h : AnalyticAt ℝ (fun u : ℝ × ℝ => wave u.1 (u.2+p)) (a,x) :=
      (wave_analytic ha hy).comp (g := fun u : ℝ × ℝ => wave u.1 u.2) (f := fun u : ℝ × ℝ => (u.1,u.2+p)) (h₁.prod (h₂.add analyticAt_const))
    exact ((wave_analytic ha hx).add h).sub analyticAt_const
  have hd : HasDerivAt (fun q => F (a,q)) (deriv (wave a) x + deriv (wave a) (x+p)) x := by
    have hh := (hderiv ha hy).comp x ((hasDerivAt_id' x).add_const p)
    rw [mul_one] at hh
    exact ((hderiv ha hx).add hh).sub_const p
  obtain ⟨r,hr,h0,he,_⟩ := analyticRoot_slice F a x _
    (add_pos (wave_deriv_pos ha hx) (wave_deriv_pos ha hy)).ne' (sub_eq_zero.mpr hx') hf hd
  apply hr.congr
  filter_upwards [he, lt_mem_nhds ha, hr.continuousAt.eventually
    (lt_mem_nhds (show 0 < r a by rw [h0]; exact hx))] with t ht ht' hrt
  exact (loc_iff hp ht' hrt).mpr (sub_eq_zero.mp ht)

def tanhc := dslope Real.tanh 0

@[simp] theorem tanhc_zero : tanhc 0 = 1 := by
  rw [tanhc,dslope_same,(hasDerivAt_tanh 0).deriv]
  simp

theorem tanhc_ne {x : ℝ} (hx : x ≠ 0) : tanhc x = Real.tanh x / x := by
  rw [tanhc,dslope_of_ne _ hx,slope_def_field]
  simp

theorem tanhc_analytic (x : ℝ) : AnalyticAt ℝ tanhc x := (tanh_analytic x).dslope 0

def signedWave (a q : ℝ) : ℝ := q * Real.sqrt (tanhc (a*q) / tanhc a)

@[simp] theorem signedWave_zero (q : ℝ) : signedWave 0 q = q := by simp [signedWave]

theorem signedWave_pos {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    signedWave a q = wave a q := by
  rw [signedWave, wave, tanhc_ne ha.ne', tanhc_ne (mul_pos ha hq).ne',
    ← Real.sqrt_sq hq.le, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  rw [Real.sqrt_sq hq.le]
  have := tanh_pos ha
  field_simp

theorem signedWave_analytic (q : ℝ) :
    AnalyticAt ℝ (fun u : ℝ × ℝ => signedWave u.1 u.2) (0,q) := by
  have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt ((0:ℝ),q)
  have h₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt ((0:ℝ),q)
  have h : AnalyticAt ℝ (fun u : ℝ × ℝ => tanhc (u.1*u.2) / tanhc u.1) (0,q) :=
    ((tanhc_analytic (0*q)).comp (f := fun u : ℝ × ℝ => u.1*u.2) (h₁.mul h₂)).div ((tanhc_analytic 0).comp (f := fun u : ℝ × ℝ => u.1) h₁)
      (show tanhc 0 ≠ 0 by simp)
  exact h₂.mul ((sqrt_analytic (show 0 < tanhc (0*q) / tanhc 0 by simp)).comp
    (f := fun u : ℝ × ℝ => tanhc (u.1*u.2) / tanhc u.1) h)

private theorem signed_unique {a p x : ℝ} (hp : 1 < p) (ha : 0 < a)
    (he : signedWave a x + signedWave a (x+p) = p) : x = loc p a := by
  have hn {q : ℝ} (hq : q ≤ 0) : signedWave a q ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hq (Real.sqrt_nonneg _)
  have hx : 0 < x := by
    by_contra! h
    rcases le_or_gt (x+p) 0 with hq|hq
    · linarith [hn h,hn hq]
    · rw [signedWave_pos ha hq] at he
      have hw : wave a (x+p) ≤ wave a p := by
        rcases h.eq_or_lt with e|e
        · simp [e]
        · exact (wave_mono ha hq (by linarith : x+p < p)).le
      linarith [hn h,wave_lt_self ha hp]
  rw [signedWave_pos ha hx,signedWave_pos ha (add_pos hx (zero_lt_one.trans hp))] at he
  exact (loc_iff hp ha hx).mpr he

theorem loc_shallow {p : ℝ} (hp : 1 < p) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧ g =ᶠ[𝓝[>] (0:ℝ)] loc p := by
  let F := fun u : ℝ × ℝ => signedWave u.1 u.2 + signedWave u.1 (u.2+p) - p
  have hf : AnalyticAt ℝ F (0,0) := by
    have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt ((0:ℝ),0)
    have h₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt ((0:ℝ),0)
    have h : AnalyticAt ℝ (fun u : ℝ × ℝ => signedWave u.1 (u.2+p)) (0,0) :=
      (signedWave_analytic (0+p)).comp (g := fun u : ℝ × ℝ => signedWave u.1 u.2) (f := fun u : ℝ × ℝ => (u.1,u.2+p)) (h₁.prod (h₂.add analyticAt_const))
    exact ((signedWave_analytic 0).add h).sub analyticAt_const
  have hd : HasDerivAt (fun q => F (0,q)) (1+1) 0 := by
    simpa only [F,signedWave_zero,Pi.add_apply] using!
      (((hasDerivAt_id' (0:ℝ)).add ((hasDerivAt_id' 0).add_const p)).sub_const p)
  obtain ⟨r,hr,h0,he,_⟩ := analyticRoot_slice F 0 0 (1+1) (by norm_num) (by simp [F]) hf hd
  refine ⟨r,hr,h0,?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with t ht ht'
  exact signed_unique hp ht' (sub_eq_zero.mp ht)

/-- The internal denominators are positive on the whole open interval
between the two frequencies, even for non-integral indices. -/
theorem gap_pos {p a : ℝ} (hp : 1 < p) (ha : 0 < a) {i : ℝ} (hi : 0 < i) (hip : i < p) :
    0 < Real.tanh (a*(loc p a+i))/(Real.tanh a*(loc p a+i)) -
      (1 - (loc p a + wave a (loc p a))/(loc p a+i))^2 := by
  obtain ⟨hx,he⟩ := loc_spec hp ha
  unfold sumWave at he
  let x := loc p a
  let q := x+i
  let s := x + wave a x
  have hq : 0 < q := add_pos hx hi
  have hs : 0 < s := add_pos hx (wave_pos ha hx)
  have h₁ : s < q + wave a q := add_lt_add (lt_add_of_pos_right _ hi)
    (wave_mono ha hx (lt_add_of_pos_right _ hi))
  have h₂ : q - wave a q < s := by
    rcases lt_trichotomy q 1 with h|h|h
    · linarith [self_lt_wave ha hq h]
    · rw [h,wave_one ha,sub_self]
      exact hs
    · have hh : q - wave a q < (x+p) - wave a (x+p) :=
        minus_strictMono ha h (show 1 < x+p by linarith)
          (show q < x+p by unfold q; linarith)
      exact hh.trans_eq (by unfold s x; linarith)
  have h₃ : 0 < (wave a q)^2 - (q-s)^2 := by
    rw [sq_sub_sq]
    exact mul_pos (by linarith) (by linarith)
  have ht := tanh_pos ha
  have e : Real.tanh (a*q)/(Real.tanh a*q) - (1-s/q)^2 =
      ((wave a q)^2 - (q-s)^2)/q^2 := by
    rw [wave_sq ha hq]
    field_simp
  rw [e]
  exact div_pos h₃ (sq_pos_of_pos hq)

end HPTBW.General
