import HPTBW.P2
import HPTBW.Foundations.Fourier
import HPTBW.Analyticity.Eigenpairs.A1Synthesis

/-! Keep the invariant graph, so that a selected root lifts to a specified
vector even at the double eigenvalue. -/
noncomputable section
open Filter Topology
namespace HPTBW.A1
open Island Paper
set_option maxHeartbeats 1200000

abbrev X := W × W

structure Chart (α x : ℝ) (T : Stokes) where
  f : Island.Family X
  G : Two → Col X
  a : ℝ
  d : ℝ
  r : ℝ
  inj : f.P.V = V α x
  hol : AnalyticAt ℂ G 0
  fix : ∀ᶠ p in 𝓝 (0:Two), G p = f.H p (p.1 • f.step p (G p))
  ok : ∀ t : ℝ, ∀ᶠ p : Plane in 𝓝 (0,t), Ready α x T f p
  red : Reduction α x T (fun p => f.small p (G (Family.atScale p))) a d r

variable {α x : ℝ} {T : Stokes}

theorem chart {Y : ℂ → Data.Jet W} (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2)
    (hr : wave α x + wave α (x+2) = 2) (hY : Germ α Y) :
    Nonempty (Chart α x (stokes α Y)) := by
  obtain ⟨S⟩ := Moving.symbols (α := α) hx hx'
  obtain ⟨F⟩ := full_pencil ha hx hx' hY 0
  let f := S.family ha hx hx' hr hY F
  obtain ⟨a,d,hi⟩ := S.initial ha hx hx' hr hY F
  obtain ⟨G,hG,h0,hg⟩ := f.graph
  have ok := ready ha hx hx' hr hY S F
  obtain ⟨r,H⟩ := reductionOfGraph (a:=a) (d:=d) ha f (S.rs ha hx hx' hr hY F) ok hi hG h0 hg
  exact ⟨⟨f,G,a,d,r,rfl,hG,hg,ok,H⟩⟩

def vec (A : Mat) (z : ℂ) : Two := ((A Blocks.e₂).1,z-(A Blocks.e₁).1)

theorem vec_eq (A : Mat) (z : ℂ) (h : (z-tr A)^2 = -disc A) :
    A (vec A z) = z • vec A z := by
  have v : vec A z = (A Blocks.e₂).1 • Blocks.e₁ + (z-(A Blocks.e₁).1) • Blocks.e₂ := by
    simp [vec,Blocks.e₁,Blocks.e₂]
  rw [v,map_add,map_smul,map_smul]
  unfold tr disc at h
  apply Prod.ext
  · simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    change _ = z * (_ * 1 + _ * 0)
    ring
  · simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    change _ = z * (_ * 0 + _ * 1)
    linear_combination -h

theorem vec_snd {A : Mat} {z : ℂ} (hb : (A Blocks.e₂).1 ≠ 0) (hc : (A Blocks.e₁).2 ≠ 0)
    (h : (z-tr A)^2 = -disc A) : (vec A z).2 ≠ 0 := by
  intro he
  have hz : z = (A Blocks.e₁).1 := sub_eq_zero.mp he
  subst z
  unfold tr disc at h
  apply mul_ne_zero hb hc
  linear_combination -h

namespace Chart
variable (C : Chart α x T)
def A (p : Two) := C.f.small p (C.G (Family.atScale p))
def B (p : Two) := C.f.lift (Family.atScale p) (C.G (Family.atScale p))
def raw (p : Two) (z : ℂ) := C.B p (vec (C.A p) z)

theorem B_zero (t : ℝ) : C.B (0,t) = V α x := by
  simp [B,Family.lift,Family.atScale,C.inj]

theorem B_hol (t : ℝ) : AnalyticAt ℂ C.B (0,t) := by
  have a : AnalyticAt ℂ (fun p : Two => p.1) (0,t) := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
  have b : AnalyticAt ℂ (fun p : Two => p.2) (0,t) := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _
  have h : AnalyticAt ℂ Family.atScale (0,t) := a.prod (a.mul b)
  have g := C.hol.comp_of_eq h (by simp [Family.atScale])
  exact analyticAt_const.add (a.smul (ac analyticAt_const g))

def path (t : ℝ → ℝ) (e : ℝ) := realPt (e,t e)

theorem path_analytic {t : ℝ → ℝ} (ht : AnalyticAt ℝ t 0) : AnalyticAt ℝ (path t) 0 :=
  (Complex.ofRealCLM.analyticAt _).prod ((Complex.ofRealCLM.analyticAt _).comp ht)

theorem path_zero (t : ℝ → ℝ) : path t 0 = ((0:ℂ),(t 0:ℂ)) := by simp [path,realPt]

theorem raw_analytic {t : ℝ → ℝ} {z : ℝ → ℂ} (ht : AnalyticAt ℝ t 0)
    (hz : AnalyticAt ℝ z 0) : AnalyticAt ℝ (fun e => C.raw (path t e) (z e)) 0 := by
  have hb (v : Two) : AnalyticAt ℝ (fun e => C.B (path t e) v) 0 :=
    (((ContinuousLinearMap.apply ℂ X v).analyticAt _).comp (C.B_hol (t 0))).restrictScalars.comp_of_eq
      (path_analytic ht) (path_zero t)
  have ha (v : Two) : AnalyticAt ℝ (fun e => (C.A (path t e) v).1) 0 :=
    (((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp
      (((ContinuousLinearMap.apply ℂ Two v).analyticAt _).comp (C.red.hol (t 0)))).restrictScalars.comp_of_eq
        (path_analytic ht) (path_zero t)
  have h := ((ha Blocks.e₂).fun_smul (hb Blocks.e₁)).add ((hz.sub (ha Blocks.e₁)).fun_smul (hb Blocks.e₂))
  convert h using 1
  funext e
  simp only [raw, Pi.add_apply, Pi.sub_apply]
  rw [← map_smul, ← map_smul, ← map_add]
  simp [vec,Blocks.e₁,Blocks.e₂]

theorem lift (p : Plane) (z : ℂ) (v : Two)
    (hg : let q := Family.atScale (realPt p)
          C.G q = C.f.H q (q.1 • C.f.step q (C.G q)))
    (hv : C.A (realPt p) v = z • v) (hp : Ready α x T C.f p) :
    let u := C.B (realPt p) v
    linearized α T p.1 (-x+p.2*p.1^2) (emit α u) = loc α x p.1 z • emit α u := by
  let b := realPt p
  let q := Family.atScale b
  have hk : C.f.pencil q (b.1^2*z) (C.B b v) = 0 := by
    rw [B,C.f.lift_eq _ _ _ hg,C.f.small_spec b _ hg]
    change C.f.L q (C.B b ((b.1^2*z) • v - b.1 • b.1 • C.A b v)) = 0
    rw [hv,smul_smul,smul_smul,← pow_two,sub_self,map_zero,map_zero]
  apply sub_eq_zero.mp
  funext j
  rw [hp.2.2.2 z]
  change _ • emit α (C.f.pencil q (b.1^2*z) (C.B b v)) j = _
  rw [hk,emit_zero,Pi.zero_apply,smul_zero]

theorem off (t : ℝ) :
    (C.A (0,t) Blocks.e₂).1 = (physicalN α x:ℂ) ∧
    (C.A (0,t) Blocks.e₁).2 = (physicalM α x:ℂ) := by
  simp [A,C.red.base,Blocks.e₁,Blocks.e₂]

/-- Real and complex characteristic equations agree along the path.
The extension to zero uses continuity, with no division there. -/
theorem complexRoot (hn : 0 < physicalN α x) {t : ℝ → ℝ} {z : ℝ → ℂ}
    (ht : AnalyticAt ℝ t 0) (hz : AnalyticAt ℝ z 0)
    (h : ∀ᶠ e in 𝓝 (0:ℝ), (z e - (middle C.A (e,t e):ℂ))^2 = -(gap C.A (e,t e):ℂ)) :
    ∀ᶠ e in 𝓝 (0:ℝ), (z e - tr (C.A (path t e)))^2 = -disc (C.A (path t e)) := by
  have tp : Tendsto (fun e => (e,t e)) (𝓝 0) (𝓝 (0,t 0)) :=
    tendsto_id.prodMk_nhds ht.continuousAt
  have hA : AnalyticAt ℂ C.A (0,t 0) := C.red.hol _
  have hu : ContinuousAt (fun e => (C.A (path t e) Blocks.e₂).1) 0 :=
    continuous_fst.continuousAt.comp (((ContinuousLinearMap.apply ℂ Two Blocks.e₂).continuous
      |>.continuousAt).comp ((hA.restrictScalars.comp_of_eq (path_analytic ht) (path_zero t)).continuousAt))
  have hu0 : (C.A (path t 0) Blocks.e₂).1 ≠ 0 := by
    rw [path_zero,(C.off _).1]
    exact Complex.ofReal_ne_zero.mpr hn.ne'
  have he : ∀ᶠ e in 𝓝[≠] (0:ℝ), (z e - tr (C.A (path t e)))^2 = -disc (C.A (path t e)) := by
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [h,tp.eventually (local_spec C.red hn (t 0)),tp.eventually (C.red.eqv (t 0)),
      hu.eventually_ne hu0] with e hh he hq hb hne
    have val := ((he hne).2 (z e)).mpr hh
    exact (roots _ _ hb).mp (((hq hne).2 (z e) val.2).mp val.1)
  obtain ⟨htr,hdi⟩ := analyticTrace hA
  have ht' : ContinuousAt (fun e => tr (C.A (path t e))) 0 :=
    (htr.restrictScalars.comp_of_eq (path_analytic ht) (path_zero t)).continuousAt
  have hd' : ContinuousAt (fun e => disc (C.A (path t e))) 0 :=
    (hdi.restrictScalars.comp_of_eq (path_analytic ht) (path_zero t)).continuousAt
  filter_upwards [eventually_nhdsWithin_iff.mp he] with e hh
  by_cases h0 : e = 0
  · subst e
    exact tendsto_nhds_unique_of_eventuallyEq
      (((hz.continuousAt.sub ht').pow 2).tendsto.mono_left nhdsWithin_le_nhds)
      (hd'.neg.tendsto.mono_left nhdsWithin_le_nhds) he
  exact hh h0

end Chart
end HPTBW.A1
