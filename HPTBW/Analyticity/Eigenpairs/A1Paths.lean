import HPTBW.Analyticity.Eigenpairs.A1Criterion
import HPTBW.HigherOrder.Resonance.ResonanceImplicit

/-! Constant quadratic detuning (including fixed Floquet exponent) and
analytic paths that follow or cross a limiting endpoint. -/
noncomputable section
open Filter Topology Set
namespace HPTBW.A1
open Island Paper
set_option maxHeartbeats 1200000

theorem stable_of_flip {d : ℝ → ℝ} (hd : AnalyticAt ℝ d 0)
    (hf : ∀ᶠ e in 𝓝 (0:ℝ), 0 < d e → 0 ≤ d (-e)) : StableSign d := by
  by_cases hz : ∀ᶠ e in 𝓝 (0:ℝ), d e = 0
  · exact .inl (hz.mono fun _ h => h.ge)
  obtain ⟨n,g,hg,hg0,he⟩ := hd.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hz
  simp only [sub_zero,smul_eq_mul] at he
  have ht : Tendsto (fun e : ℝ => -e) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℝ)
  rcases lt_or_gt_of_ne hg0 with h|h
  · right
    have H : ∀ᶠ e in 𝓝 (0:ℝ), 0 < e → d e < 0 := by
      filter_upwards [he,hg.continuousAt.eventually (gt_mem_nhds h)] with e he' hn hp
      rw [he']
      exact mul_neg_of_pos_of_neg (pow_pos hp _) hn
    filter_upwards [hf,H,ht.eventually H,he] with e h₁ h₂ h₃ h₄
    rcases lt_trichotomy e 0 with a|a|a
    · exact le_of_not_gt fun h' => (h₃ (neg_pos.mpr a)).not_ge (h₁ h')
    · subst e
      rw [h₄]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h.le
    exact (h₂ a).le
  · left
    have H : ∀ᶠ e in 𝓝 (0:ℝ), 0 < e → 0 < d e := by
      filter_upwards [he,hg.continuousAt.eventually (lt_mem_nhds h)] with e he' hn hp
      rw [he']
      exact mul_pos (pow_pos hp _) hn
    filter_upwards [ht.eventually hf,H,ht.eventually H,he] with e h₁ h₂ h₃ h₄
    rcases lt_trichotomy e 0 with a|a|a
    · simpa using h₁ (h₃ (neg_pos.mpr a))
    · subst e
      rw [h₄]
      exact mul_nonneg (by positivity) h.le
    exact (h₂ a).le

theorem Chart.constantSign {α x : ℝ} {T : Paper.Stokes} (C : Chart α x T)
    (ha : 0 < α) (hT : Branch α T) (hn : 0 < physicalN α x) (u : ℝ) :
    StableSign (fun e => gap C.A (e,u)) := by
  apply stable_of_flip ((realAnalytic (analyticTrace (C.red.hol u)).2).comp_of_eq
    (analyticAt_id.prod analyticAt_const) rfl)
  have tp : Tendsto (fun e : ℝ => (e,u)) (𝓝 0) (𝓝 (0,u)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have tn : Tendsto (fun e : ℝ => (-e,u)) (𝓝 0) (𝓝 (0,u)) :=
    (by simpa using continuous_neg.tendsto (0:ℝ) : Tendsto (fun e : ℝ => -e) (𝓝 0) (𝓝 0)).prodMk_nhds
      tendsto_const_nhds
  have tq : Tendsto (fun e : ℝ => Family.atScale (realPt (e,u))) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun e : ℝ => Family.atScale (realPt (e,u))) := by
      unfold Family.atScale realPt
      fun_prop
    simpa [Family.atScale,realPt] using! hc.tendsto 0
  filter_upwards [tp.eventually (local_spec C.red hn u),tn.eventually (local_spec C.red hn u),
    tp.eventually (C.red.eqv u),tp.eventually (C.ok u),tq.eventually C.fix,
    eventually_nhdsWithin_iff.mp (flip_eigen ha hT)] with e h₁ h₂ hq ho hg hf hd
  change 0 < gap C.A (e,u) at hd
  by_cases he : e = 0
  · subst e
    simpa using! hd.le
  let z := (middle C.A (e,u):ℂ) + Complex.I * (Real.sqrt (gap C.A (e,u)):ℂ)
  have hz : (z - (middle C.A (e,u):ℂ))^2 = -(gap C.A (e,u):ℂ) := by
    unfold z
    rw [add_sub_cancel_left,mul_pow,Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt hd.le,neg_one_mul]
  have ep := ((h₁ he).2 z).mpr hz
  obtain ⟨v,hv,hzv⟩ := ((hq he).2 z ep.2).mp ep.1
  have hl := C.lift (e,u) z v hg hzv ho
  have hne : emit α (C.B (realPt (e,u)) v) ≠ 0 := by
    intro h
    have h0 := emit_inj ha (h.trans (emit_zero α).symm)
    exact hv ((C.f.jl _ _ v).symm.trans ((congrArg C.f.P.J h0).trans (map_zero _)))
  obtain ⟨w,hw,hw'⟩ := hf he _ _ _ hne hl
  have ep' : EP α x T C.r (-e,u) z := by
    refine ⟨⟨emit α w,emit_H1 ha _,fun h => hw (emit_inj ha (h.trans (emit_zero α).symm)),?_⟩,?_⟩
    · simpa only [loc,Physical.localPoint,Complex.ofReal_neg,neg_sq] using hw'
    · simpa only [Complex.ofReal_neg,neg_sq] using ep.2
  apply (sign_of_eq (((h₂ (neg_ne_zero.mpr he)).2 z).mp ep')).2
  simpa [z] using (Real.sqrt_pos.mpr hd).ne'

theorem edgePath {ν L D B C : ℝ} {h d : Field2} (s : Shape ν L D B C h d)
    (u : ℝ) (hu : u = ν-L ∨ u = ν+L) (k : ℝ) :
    ∃ t : ℝ → ℝ, AnalyticAt ℝ t 0 ∧ t 0 = u ∧ ∀ᶠ e in 𝓝 (0:ℝ), d (e,t e) = k*e := by
  have hl := s.len
  have h0 : d (0,u) = 0 := by
    rw [s.d0]
    rcases hu with rfl|rfl
    · rw [show (ν-L-ν)/L = -1 by field_simp; ring]; norm_num
    · rw [show (ν+L-ν)/L = 1 by field_simp; ring]; norm_num
  have ne : deriv (sectionAt d 0) u ≠ 0 := by
    rw [s.slope]
    have ht : u-ν ≠ 0 := by rcases hu with rfl|rfl <;> linarith
    simp [ht,hl.ne',s.width.ne']
  let f : Plane → ℝ := fun p => d p - k * p.1
  have hf : AnalyticAt ℝ f (0,u) :=
    (s.ad u).sub (analyticAt_const.mul ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _))
  have hs : HasDerivAt (fun w => f (0,w)) (deriv (sectionAt d 0) u) u := by
    simp only [f,mul_zero,sub_zero]
    exact (differentiableAt_of_deriv_ne_zero ne).hasDerivAt
  obtain ⟨t,ht,ht0,he,_⟩ := General.analyticRoot_slice f 0 u _ ne (by simp [f,h0]) hf hs
  exact ⟨t,ht,ht0,he.mono fun _ h => sub_eq_zero.mp h⟩

theorem crossing {d : ℝ → ℝ} (h : ∀ᶠ e in 𝓝 (0:ℝ), d e = e) : ¬ StableSign d := by
  rintro (hs|hs)
  · obtain ⟨e,⟨he,he'⟩,hn⟩ := (((h.and hs).filter_mono (nhdsWithin_le_nhds :
      𝓝[<] (0:ℝ) ≤ 𝓝 0)).and eventually_mem_nhdsWithin).exists
    exact (show e < 0 from hn).not_ge (he ▸ he')
  · obtain ⟨e,⟨he,he'⟩,hn⟩ := (((h.and hs).filter_mono (nhdsWithin_le_nhds :
      𝓝[>] (0:ℝ) ≤ 𝓝 0)).and eventually_mem_nhdsWithin).exists
    exact (show 0 < e from hn).not_ge (he ▸ he')

end HPTBW.A1
