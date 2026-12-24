import HPTBW.Instability.Quintic.FiveOpRoot
import HPTBW.Physical

/-! Passage from the two signed implicit branches to a single unstable
eigenvalue curve for real amplitudes, uniform in the choice of Stokes germ. -/
noncomputable section
open Filter Topology
namespace HPTBW.Five
open Paper

def centerFreq (c : Center) (speed e : ℝ) : ℂ :=
  -Complex.I * (starA * speed * (s0 starA + dw c e) : ℝ)

/-- A common physical eigenvalue curve, including both its complex asymptotic
relative to the corrected carrier and its growth rate. -/
def Result (c : Center) : Prop :=
  (∃ S, Physical.Stokes starA S) ∧
  ∃ Λ : ℝ → ℂ,
    Tendsto Λ (𝓝 0) (𝓝 (Paper.freq starA (P3.loc starA))) ∧
    Tendsto (fun e => (Λ e).re / |e|^5) (𝓝[≠] 0) (𝓝 (rate starA)) ∧
    ∀ S, Physical.Stokes starA S →
      (∀ᶠ e in 𝓝[≠] (0:ℝ), Zone (mu starA c e) ∧ 0 < (Λ e).re ∧
        Physical.Eigen starA (S.c e) (S.η e) (S.u e) (mu starA c e) (Λ e)) ∧
      Tendsto (fun e => (Λ e - centerFreq c (S.c e) e) / (|e|^5:ℝ))
        (𝓝[≠] 0) (𝓝 (rate starA:ℂ))

private theorem transfer {Y : YType} (hy : Germ starA Y)
    {S : Physical.Family} (hs : Physical.Stokes starA S) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), S.c e = (stokes starA Y).c e ∧
      ∀ μ z, Physical.Eigen starA (S.c e) (S.η e) (S.u e) μ z ↔
        Paper.Eigen starA (stokes starA Y) e μ z := by
  obtain ⟨A,hA,hm⟩ := (Physical.branch_equivalence star_pos S).mp hs
  filter_upwards [local_unique star_pos hA (hy.branch star_pos),
    hm.filter_mono nhdsWithin_le_nhds] with e h m
  refine ⟨m.1.trans h.2.2,?_⟩
  intro μ z
  rw [Physical.spectrum_iff star_pos m]
  have heq : linearized starA A e μ = linearized starA (stokes starA Y) e μ := by
    funext v j
    simp only [linearized,h.1,h.2.1,h.2.2]
  simp only [Paper.Eigen,heq]

private def growthTerm (t : ℝ) (z : ℂ) := -Complex.I * (starA * t : ℝ) * z

private theorem signed_eq {Y : YType} {e : ℝ} (hy : SymJet (Y e)) (c : Center) (z : ℂ) :
    let t := (stokes starA Y).c e
    lam starA Y c (e,if 0 < e then z else -z) =
      centerFreq c t e + (|e|^5:ℝ) * growthTerm t z := by
  have he : ((stokes starA Y).c e:ℂ) = (c₀ starA:ℂ) * C Y e := speed_eq starA e hy
  unfold lam freqN centerFreq growthTerm dw scale
  dsimp only
  push_cast
  rw [he]
  by_cases h : 0 < e
  · rw [ite_eq_left h,abs_of_pos h]
    ring
  · rw [ite_eq_right h,abs_of_nonpos (not_lt.mp h),Complex.ofReal_neg]
    ring

private theorem growthTerm_lim {t : ℝ → ℝ} (ht : Tendsto t (𝓝 0) (𝓝 (c₀ starA)))
    {r : ℝ → ℂ} (hr : Tendsto r (𝓝 0) (𝓝 (Complex.I * (P3.amplitude starA (P3.b5 starA):ℂ)))) :
    Tendsto (fun e => growthTerm (t e) (r e)) (𝓝 0) (𝓝 (rate starA:ℂ)) := by
  have h : Tendsto (fun e => growthTerm (t e) (r e)) (𝓝 0)
      (𝓝 (growthTerm (c₀ starA) (Complex.I * (P3.amplitude starA (P3.b5 starA):ℂ)))) :=
    (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul ht))).mul hr
  suffices hz : (rate starA:ℂ) = growthTerm (c₀ starA) (Complex.I * (P3.amplitude starA (P3.b5 starA):ℂ)) by
    rw [hz]
    exact h
  unfold growthTerm rate scale
  rw [Complex.ofReal_mul (starA * c₀ starA)]
  linear_combination ((starA * c₀ starA:ℝ):ℂ) * (P3.amplitude starA (P3.b5 starA):ℂ) * Complex.I_sq

private theorem centerLimit (c : Center) {t : ℝ → ℝ} {x : ℝ}
    (ht : Tendsto t (𝓝 0) (𝓝 x)) {g : ℝ → ℂ} {y : ℂ} (hg : Tendsto g (𝓝 0) (𝓝 y)) :
    Tendsto (fun e : ℝ => centerFreq c (t e) e + (|e|^5:ℝ) * g e)
      (𝓝 0) (𝓝 (centerFreq c x 0)) := by
  have hcont : Continuous (fun p : ℝ × ℝ => centerFreq c p.1 p.2) := by
    unfold centerFreq dw
    fun_prop
  have hpair : Tendsto (fun e : ℝ => (t e,e)) (𝓝 0) (𝓝 (x,0)) :=
    ht.prodMk_nhds tendsto_id
  have hcen := (hcont.tendsto (x,0)).comp hpair
  have hz : Tendsto (fun e : ℝ => ((|e|^5:ℝ):ℂ)) (𝓝 0) (𝓝 0) := by
    have hh : Continuous (fun e : ℝ => ((|e|^5:ℝ):ℂ)) := by fun_prop
    simpa using hh.tendsto 0
  have h := hcen.add (hz.mul hg)
  rw [zero_mul,add_zero] at h
  exact h

set_option maxHeartbeats 450000 in
theorem finish (c : Center) (hc : Both starA c) : Result c := by
  obtain ⟨Y,hY⟩ := symmetric_germ star_pos
  change Germ starA Y at hY
  obtain ⟨r,hr,he⟩ := two_roots hY hc
  let t := (stokes starA Y).c
  let g (e : ℝ) := growthTerm (t e) (r e)
  let Λ (e : ℝ) := centerFreq c (t e) e + (|e|^5:ℝ) * g e
  have hA := hY.branch star_pos
  have ht : Tendsto t (𝓝 0) (𝓝 (c₀ starA)) := hA.1 ▸ hA.2.1.tendsto
  have hg : Tendsto g (𝓝 0) (𝓝 (rate starA:ℂ)) := growthTerm_lim ht hr
  have hgp : Tendsto g (𝓝[≠] 0) (𝓝 (rate starA:ℂ)) := hg.mono_left nhdsWithin_le_nhds
  have hre : Tendsto (fun e => (Λ e).re / |e|^5) (𝓝[≠] 0) (𝓝 (rate starA)) := by
    have hgr : Tendsto (fun e => (g e).re) (𝓝[≠] 0) (𝓝 (rate starA)) :=
      Complex.continuous_re.continuousAt.tendsto.comp hgp
    apply hgr.congr'
    filter_upwards [eventually_mem_nhdsWithin] with e hn
    have hn' : |e|^5 ≠ 0 := pow_ne_zero _ (abs_ne_zero.mpr (show e ≠ 0 from hn))
    simp only [Λ,centerFreq,Complex.add_re,Complex.mul_re,Complex.neg_re,Complex.neg_im,
      Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,
      neg_zero,sub_zero,zero_add,mul_div_cancel_left₀ _ hn']
  refine ⟨⟨Physical.decode (stokes starA Y),(Physical.stokes_iff star_pos _).mpr
    (Physical.from_fourier star_pos hA)⟩,Λ,?_,hre,?_⟩
  · have hzero : Paper.freq starA (P3.loc starA) = centerFreq c (c₀ starA) 0 := by
      simp [centerFreq,dw,s0,Paper.freq,scale]
    rw [hzero]
    exact centerLimit c ht hg
  intro S hS
  have htr := transfer hY hS
  constructor
  · filter_upwards [htr, (zone star_pos star_half c).filter_mono nhdsWithin_le_nhds,
      he.filter_mono nhdsWithin_le_nhds, hY.2.2.2.filter_mono nhdsWithin_le_nhds,
      hre.eventually (lt_mem_nhds rate_pos),eventually_mem_nhdsWithin] with e h hz hev hy hp hn
    refine ⟨hz,?_,(h.2 _ _).mpr ?_⟩
    · have hn' : 0 < |e|^5 := pow_pos (abs_pos.mpr (show e ≠ 0 from hn)) _
      exact (div_pos_iff_of_pos_right hn').mp hp
    · rw [signed_eq hy c (r e)] at hev
      exact hev
  · apply hgp.congr'
    filter_upwards [htr,eventually_mem_nhdsWithin] with e h hn
    have hn' := Complex.ofReal_ne_zero.mpr (pow_ne_zero 5 (abs_ne_zero.mpr (show e ≠ 0 from hn)))
    change g e = (Λ e - centerFreq c (S.c e) e) / (|e|^5:ℝ)
    rw [h.1]
    change g e = (centerFreq c (t e) e + (|e|^5:ℝ) * g e - centerFreq c (t e) e) / (|e|^5:ℝ)
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hn']

/-- The quotient statement gives the little-o remainder in the norm of ℂ. -/
theorem remainder {c : Center} {S : Physical.Family} {Λ : ℝ → ℂ}
    (h : Tendsto (fun e => (Λ e - centerFreq c (S.c e) e) / (|e|^5:ℝ))
      (𝓝[≠] 0) (𝓝 (rate starA:ℂ))) :
    Asymptotics.IsLittleO (𝓝[≠] (0:ℝ))
      (fun e => Λ e - centerFreq c (S.c e) e - (|e|^5:ℝ) * (rate starA:ℂ))
      (fun e => ((|e|^5:ℝ):ℂ)) := by
  have hn : ∀ᶠ e in 𝓝[≠] (0:ℝ), ((|e|^5:ℝ):ℂ) ≠ 0 := by
    filter_upwards [eventually_mem_nhdsWithin] with e hne
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (abs_ne_zero.mpr (show e ≠ 0 from hne)))
  apply Asymptotics.isLittleO_of_tendsto' (hn.mono fun _ he he' => (he he').elim)
  have hh := h.sub (tendsto_const_nhds (x := (rate starA:ℂ)))
  rw [sub_self] at hh
  apply hh.congr'
  filter_upwards [hn] with e he
  rw [sub_div (_ - _),mul_div_cancel_left₀ _ he]

end HPTBW.Five
