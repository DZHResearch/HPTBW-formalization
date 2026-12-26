import HPTBW.Depth.DepthWave
import HPTBW.HigherOrder.Morse.MorseInverse

/-! Roots of a quadratic whose coefficients depend on the unknown complex
frequency. All coordinates here are relative to the moving double point. -/
noncomputable section
namespace HPTBW.Depth.Neutral
open Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1200000

abbrev V := Plane × ℂ
def realPt (x : Plane × ℝ) : V := (x.1,x.2)
theorem realPt_an : AnalyticAt ℝ realPt 0 :=
  analyticAt_fst.prod ((Complex.ofRealCLM.analyticAt _).comp (f:=Prod.snd) analyticAt_snd)
theorem realPt_lim : Tendsto realPt (𝓝 0) (𝓝 0) := by
  simpa [show realPt 0 = 0 by simp [realPt]] using realPt_an.continuousAt.tendsto

structure Regular (f : V → ℂ) : Prop where
  an : AnalyticAt ℝ f 0
  real : ∀ᶠ x in 𝓝 (0 : Plane × ℝ), conj (f (realPt x)) = f (realPt x)

variable {f g : V → ℂ}

theorem constant (a : ℝ) : Regular (fun _ => (a:ℂ)) :=
  ⟨analyticAt_const,Eventually.of_forall fun _ => Complex.conj_ofReal _⟩
theorem Regular.mul (h : Regular f) (k : Regular g) :
    Regular (fun x => f x * g x) := by
  refine ⟨h.an.mul k.an,?_⟩
  filter_upwards [h.real,k.real] with x hf hg
  rw [map_mul,hf,hg]
theorem Regular.add (h : Regular f) (k : Regular g) :
    Regular (fun x => f x + g x) := by
  refine ⟨h.an.add k.an,?_⟩
  filter_upwards [h.real,k.real] with x hf hg
  rw [map_add,hf,hg]
theorem Regular.sub (h : Regular f) (k : Regular g) :
    Regular (fun x => f x - g x) := by
  refine ⟨h.an.sub k.an,?_⟩
  filter_upwards [h.real,k.real] with x hf hg
  rw [map_sub,hf,hg]
theorem Regular.div (h : Regular f) (k : Regular g) (hn : g 0 ≠ 0) :
    Regular (fun x => f x / g x) := by
  refine ⟨h.an.div k.an hn,?_⟩
  filter_upwards [h.real,k.real] with x hf hg
  rw [map_div₀,hf,hg]

theorem Regular.root (h : Regular f) {k : ℝ} (hk : 0 < k) (hf : f 0 = k) :
    ∃ r : V → ℂ, Regular r ∧ r 0 = Real.sqrt k ∧ ∀ᶠ x in 𝓝 (0:V), r x ^ 2 = f x := by
  obtain ⟨s,hs,h0,he⟩ := Morse.sqrt_germ hk
  let L := fun x => f x - (k:ℂ)
  have hL : AnalyticAt ℝ L 0 := h.an.sub analyticAt_const
  have hL0 : L 0 = 0 := sub_eq_zero.mpr hf
  let r := s ∘ L
  have hr : AnalyticAt ℝ r 0 := hs.restrictScalars.comp_of_eq hL hL0
  have hr0 : r 0 = Real.sqrt k := by simp [r,hL0,h0]
  have hsq : ∀ᶠ x in 𝓝 (0:V), r x ^ 2 = f x := by
    have ht := hL.continuousAt.tendsto
    rw [hL0] at ht
    filter_upwards [ht.eventually he] with x hx
    rw [show r x = s (L x) from rfl,hx]; unfold L; ring
  refine ⟨r,⟨hr,?_⟩,hr0,hsq⟩
  have hn : 0 < (r 0).re := by simpa [hr0] using Real.sqrt_pos.mpr hk
  filter_upwards [h.real,realPt_lim.eventually hsq,
    realPt_lim.eventually (((Complex.continuous_re.tendsto _).comp hr.continuousAt.tendsto).eventually (lt_mem_nhds hn))] with x hx h2 hp
  have H : conj (r (realPt x)) ^ 2 = r (realPt x) ^ 2 := by rw [← map_pow,h2,hx]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp H with hh|hh
  · exact hh
  · have := congrArg Complex.re hh
    simp only [Complex.conj_re,Complex.neg_re] at this
    change 0 < (r (realPt x)).re at hp
    linarith

/-- Invert on the real slice, then use uniqueness in the two real
dimensions of the complex frequency. The detuning need not be nonzero. -/
theorem Regular.solve (h : Regular f) :
    ∃ z : Plane → ℝ, AnalyticAt ℝ z 0 ∧ z 0 = 0 ∧
      (∀ᶠ p in 𝓝 (0:Plane), (z p:ℂ) = p.2 • f (p,z p)) ∧
      ∀ᶠ u in 𝓝 (0:V), u.2 = u.1.2 • f u ↔ u.2 = (z u.1:ℂ) := by
  let g := fun x : Plane × ℝ => (f (realPt x)).re
  have hg : AnalyticAt ℝ g ((0,0),0) :=
    (Complex.reCLM.analyticAt _).comp (h.an.comp_of_eq realPt_an (by simp [realPt]))
  obtain ⟨z,hz,he,_⟩ := parametric_fixed hg
  have hz0 : z 0 = 0 := by simpa using! he.self_of_nhds
  have ht := hz.continuousAt.tendsto
  rw [show z (0,0) = 0 from hz0] at ht
  have hu : Tendsto (fun p => (p,z p)) (𝓝 (0:Plane)) (𝓝 0) := tendsto_id.prodMk_nhds ht
  have eq : ∀ᶠ p in 𝓝 (0:Plane), (z p:ℂ) = p.2 • f (p,z p) := by
    filter_upwards [he,hu.eventually h.real] with p hp hr
    have hr' : ((g (p,z p):ℝ):ℂ) = f (p,z p) := Complex.conj_eq_iff_re.mp hr
    exact (congrArg Complex.ofReal hp).trans (by rw [smul_eq_mul,Complex.ofReal_mul,hr',Complex.real_smul])
  obtain ⟨w,_,_,hw⟩ := parametric_fixed (a:=0) h.an
  have hwz : ∀ᶠ p in 𝓝 (0:Plane), w p = (z p:ℂ) := by
    filter_upwards [eq,(realPt_lim.comp hu).eventually hw] with p hp hh
    exact hh hp
  refine ⟨z,hz,hz0,eq,?_⟩
  have hf : Tendsto Prod.fst (𝓝 (0:V)) (𝓝 (0:Plane)) := continuousAt_fst
  filter_upwards [hw,hf.eventually hwz,hf.eventually eq] with u h₁ h₂ h₃
  exact ⟨fun he => (h₁ he).symm.trans h₂,fun he => he.trans (h₃.trans
    (congrArg (fun v => u.1.2 • f v) (Prod.ext rfl he.symm)))⟩

end HPTBW.Depth.Neutral
