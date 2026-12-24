import HPTBW.Analyticity.Eigenpairs.A1Paths

/-!
# A1 · Analytic selection along a detuning path

The parameter of the eigenpair is the amplitude. Compare interior paths
with paths through an endpoint: existence of spectral points alone does
not give an analytic choice of normalized eigenvectors.
-/

/-! CDT §4.1 (25)–(29). A1 is the project label for the analyticity
assumption. The detuning is allowed to move analytically at second order. -/
noncomputable section
open Filter Topology Set
namespace HPTBW.A1
open Island Paper Physical
set_option maxHeartbeats 1300000

/-- Both branches, including the actual normalized periodic eigenfunctions.
An analytic labeling need not preserve the sign of growth at a double root. -/
def Pair (α x : ℝ) (t : ℝ → ℝ) (R : ℝ) : Prop :=
  ∃ Λp Λm : ℝ → ℂ, DataBranch α x t Λp ∧ DataBranch α x t Λm ∧
    ∀ S, Physical.Stokes α S → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ lam : ℂ,
      ‖lam - freq α x‖ < R →
      (Physical.Eigen α (S.c e) (S.η e) (S.u e) (-x+t e*e^2) lam ↔ lam = Λp e ∨ lam = Λm e)

def GrowingPair (α x : ℝ) (t : ℝ → ℝ) : Prop :=
  ∃ Λp Λm : ℝ → ℂ, DataBranch α x t Λp ∧ DataBranch α x t Λm ∧
    ∀ᶠ e in 𝓝[≠] (0:ℝ), 0 < (Λp e).re ∧ (Λm e).re < 0

variable {α x : ℝ} {T : Paper.Stokes} {t : ℝ → ℝ}

namespace Chart
variable (C : Chart α x T)
def center (t : ℝ → ℝ) (e : ℝ) : ℂ := (middle C.A (e,t e):ℂ)
def Δ (t : ℝ → ℝ) (e : ℝ) := gap C.A (e,t e)

theorem analytic_Δ (ht : AnalyticAt ℝ t 0) : AnalyticAt ℝ (C.Δ t) 0 :=
  (realAnalytic (analyticTrace (C.red.hol (t 0))).2).comp_of_eq (analyticAt_id.prod ht) rfl

theorem branches (ha : 0 < α) (hT : Paper.Branch α T)
    (hn : 0 < physicalN α x) (hm : physicalM α x < 0)
    (ht : AnalyticAt ℝ t 0) {s : ℝ → ℂ} (hs : AnalyticAt ℝ s 0)
    (he : ∀ᶠ e in 𝓝 (0:ℝ), (s e)^2 = -(C.Δ t e:ℂ)) :
    DataBranch α x t (fun e => localPoint α x e (C.center t e + s e)) ∧
    DataBranch α x t (fun e => localPoint α x e (C.center t e - s e)) := by
  have hc : AnalyticAt ℝ (C.center t) 0 :=
    (Complex.ofRealCLM.analyticAt _).comp
      ((realAnalytic (analyticTrace (C.red.hol (t 0))).1).comp_of_eq (analyticAt_id.prod ht) rfl)
  constructor
  · apply C.dataBranch ha hT hn hm ht (hc.add hs)
    filter_upwards [he] with e h
    simpa [center,Δ] using h
  · apply C.dataBranch ha hT hn hm ht (hc.sub hs)
    filter_upwards [he] with e h
    change (C.center t e - s e - C.center t e)^2 = _
    rw [sub_right_comm,sub_self,zero_sub,neg_sq]
    exact h

theorem sufficient (ha : 0 < α) (hT : Paper.Branch α T)
    (hn : 0 < physicalN α x) (hm : physicalM α x < 0)
    (ht : AnalyticAt ℝ t 0) (hd : StableSign (C.Δ t)) :
    Pair α x t (scale α * C.r) := by
  obtain ⟨s,hs,he⟩ := sameSignRoots (C.analytic_Δ ht) hd
  obtain ⟨hp,hq⟩ := C.branches ha hT hn hm ht hs he
  refine ⟨_,_,hp,hq,fun S hS => ?_⟩
  filter_upwards [C.spectrum ha hT hn ht hS,he.filter_mono nhdsWithin_le_nhds,
    (hp.eigen ha S hS).filter_mono nhdsWithin_le_nhds,
    (hq.eigen ha S hS).filter_mono nhdsWithin_le_nhds] with e hv h hp' hq' lam hl
  constructor
  · intro hw
    obtain ⟨z,rfl,hz⟩ := hv lam hl hw
    have heq : (z-C.center t e)^2 = (s e)^2 := hz.trans h.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h|h
    · left
      rw [sub_eq_iff_eq_add'.mp h]
    · right
      rw [sub_eq_iff_eq_add'.mp h,← sub_eq_add_neg]
  · rintro (rfl|rfl)
    · exact hp'
    · exact hq'

theorem interior (ha : 0 < α) (hT : Paper.Branch α T)
    (hn : 0 < physicalN α x) (hm : physicalM α x < 0)
    (ht : AnalyticAt ℝ t 0) (hd : 0 < C.Δ t 0) : GrowingPair α x t := by
  obtain ⟨s,hs,he⟩ := splitRoots (C.analytic_Δ ht) hd.ne'
  obtain ⟨hp,hq⟩ := C.branches ha hT hn hm ht hs (he.mono fun _ h => h.1)
  refine ⟨_,_,hp,hq,?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with e hh he'
  have hb := mul_pos (sq_pos_of_ne_zero (show e ≠ 0 from he')) (scale_pos ha)
  simp only [loc_re,center,Complex.add_im,Complex.sub_im,Complex.ofReal_im,zero_add,zero_sub]
  exact ⟨mul_pos hb (hh.2.1 hd),mul_neg_of_pos_of_neg hb (neg_lt_zero.mpr (hh.2.1 hd))⟩

end Chart

/-- Exact path criterion. The radius is independent of the detuning germ and
the Stokes family. At fixed depth the amplitude neighbourhood may depend on both. -/
def Result (α x ν L C R : ℝ) (d : Plane → ℝ) : Prop :=
  0 < L ∧ 0 < C ∧ 0 < R ∧ scale α * C = growth α x ∧
  (∀ u, AnalyticAt ℝ d (0,u) ∧ d (0,u) = C^2 * (1-((u-ν)/L)^2)) ∧
  (∀ u : ℝ, Pair α x (fun _ => u) R) ∧
  (∀ u : ℝ, u = ν-L ∨ u = ν+L →
    (∃ t : ℝ → ℝ, AnalyticAt ℝ t 0 ∧ t 0 = u ∧
      (∀ᶠ e in 𝓝 (0:ℝ), d (e,t e) = 0) ∧ Pair α x t R) ∧
    (∃ t : ℝ → ℝ, AnalyticAt ℝ t 0 ∧ t 0 = u ∧
      (∀ᶠ e in 𝓝 (0:ℝ), d (e,t e) = e) ∧ ¬ SpectralCurve α x t)) ∧
  ∀ t : ℝ → ℝ, AnalyticAt ℝ t 0 →
    (SpectralCurve α x t ↔ StableSign (fun e => d (e,t e))) ∧
    (Pair α x t R ↔ StableSign (fun e => d (e,t e))) ∧
    (t 0 ∈ Ioo (ν-L) (ν+L) → GrowingPair α x t)

end HPTBW.A1

namespace HPTBW.Physical
open A1 Island

/-- Analytic spectral data at the p=2 collision, for every positive depth. -/
theorem a1 {α : ℝ} (ha : 0 < α) :
    (∃ S, Stokes α S) ∧ ∃ (x ν L C R : ℝ) (d : Plane → ℝ),
      0 < x ∧ x < 1/2 ∧ wave α x + wave α (x+2) = 2 ∧
      Paper.Collision α (-x) (Paper.freq α x) ∧ Result α x ν L C R d := by
  obtain ⟨x,hx,hx',hr,hu,hl,hb⟩ := resonance ha
  obtain ⟨y,hy,_,he,_,_,hn,hm,hp⟩ := physical_signs ha
  have hxy := resonance_unique ha hx hy hr he
  subst y
  obtain ⟨Y,hY⟩ := symmetric_germ ha
  change Paper.Germ α Y at hY
  obtain ⟨Q⟩ := A1.chart ha hx hx' hr hY
  have hT := hY.branch ha
  have hex : ∃ S, Stokes α S := ⟨decode _,(stokes_iff ha _).mpr (from_fourier ha hT)⟩
  have s := shape ha hx hp Q.red.hol Q.red.base
  let ν := Paper.drift α x Q.a Q.d
  let C := Real.sqrt (-(physicalN α x * physicalM α x))
  let L := C / (((-1+deriv (wave α) (x+2))-(-1-deriv (wave α) x))/2)
  refine ⟨hex,x,ν,L,C,Paper.scale α * Q.r,gap Q.A,hx,hx',hr,Paper.collision ha hx hx' hr,
    s.len,s.width,mul_pos (Paper.scale_pos ha) Q.red.rad,(Paper.growth_eq ha hx hr hu hl hb).2.symm,
    fun u => ⟨s.ad u,s.d0 u⟩,fun u =>
      Q.sufficient ha hT hn hm analyticAt_const (Q.constantSign ha hT hn u),?_,fun t ht => ?_⟩
  · intro u hmem
    obtain ⟨t,ht,ht0,he⟩ := edgePath s u hmem 0
    obtain ⟨v,hv,hv0,hv'⟩ := edgePath s u hmem 1
    have he' : ∀ᶠ e in 𝓝 (0:ℝ), gap Q.A (e,t e) = 0 :=
      he.mono fun _ h => h.trans (zero_mul _)
    have hv'' : ∀ᶠ e in 𝓝 (0:ℝ), gap Q.A (e,v e) = e :=
      hv'.mono fun _ h => h.trans (one_mul _)
    exact ⟨⟨t,ht,ht0,he',Q.sufficient ha hT hn hm ht (.inl (he'.mono fun _ h => h.ge))⟩,
      ⟨v,hv,hv0,hv'',fun h => crossing hv'' (Q.necessary ha hT hn hv h)⟩⟩
  have hp' : Pair α x t (Paper.scale α * Q.r) → SpectralCurve α x t := by
    rintro ⟨p,_,h,_,_⟩
    obtain ⟨S,hS⟩ := hex
    exact ⟨S,p,hS,h.1,h.2.1,(h.eigen ha S hS).filter_mono nhdsWithin_le_nhds⟩
  have nec := Q.necessary ha hT hn ht
  have suf := Q.sufficient ha hT hn hm ht
  refine ⟨⟨nec,hp' ∘ suf⟩,⟨nec ∘ hp',suf⟩,fun hi => Q.interior ha hT hn hm ht ?_⟩
  have hL : 0 < L := s.len
  have hlo : -1 < (t 0-ν)/L := (lt_div_iff₀ hL).mpr (by linarith [hi.1])
  have hhi : (t 0-ν)/L < 1 := (div_lt_iff₀ hL).mpr (by linarith [hi.2])
  change 0 < gap Q.A (0,t 0)
  rw [show gap Q.A (0,t 0) = C^2 * (1-((t 0-ν)/L)^2) from s.d0 (t 0)]
  exact mul_pos (sq_pos_of_pos s.width) (by nlinarith [mul_pos (sub_pos.mpr hhi) (sub_pos.mpr hlo)])

end HPTBW.Physical
