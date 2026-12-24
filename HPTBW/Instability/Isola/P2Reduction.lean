import HPTBW.Instability.Isola.P2Spectrum
import HPTBW.Instability.Isola.P2Geometry

/-!
# Local spectrum from the trace center and gap

See `gap` and `local_spec`.
-/
noncomputable section
open Filter Topology
namespace HPTBW.Island
open Paper Moving Moving.Symbols

structure Reduction (α x : ℝ) (S : Stokes) (A : Two → Mat) (a d r : ℝ) : Prop where
  rad : 0 < r
  hol : ∀ t : ℝ, AnalyticAt ℂ A (0,t)
  base : ∀ (t : ℝ) (v : Two), A (0,t) v =
    (((a+t*(-1+deriv (wave α) (x+2)):ℝ):ℂ)*v.1 + (physicalN α x:ℂ)*v.2,
      (physicalM α x:ℂ)*v.1 + ((d+t*(-1-deriv (wave α) x):ℝ):ℂ)*v.2)
  eqv : ∀ t : ℝ, ∀ᶠ p : Plane in 𝓝 (0,t), p.1 ≠ 0 →
    Zone (-x+p.2*p.1^2) ∧ ∀ z : ℂ, ‖(p.1:ℂ)^2*z‖ < r →
      (Eigen α S p.1 (-x+p.2*p.1^2) (loc α x p.1 z) ↔
        ∃ v : Two, v ≠ 0 ∧ A ((p.1:ℂ),(p.2:ℂ)) v = z • v)

theorem reparam (t : ℝ) : Tendsto realPt (𝓝 (0,t)) (𝓝 (0,t)) := by
  simpa [realPt] using (show Continuous realPt by unfold realPt; fun_prop).tendsto ((0:ℝ),t)

def Ready (α x : ℝ) (T : Stokes) (f : Family (W × W)) (p : Plane) :=
  Zone (-x+p.2*p.1^2) ∧ Steady α p.1 T ∧ (∀ j : ℤ, x-j-p.2*p.1^2 ≠ 0) ∧
    ∀ z (u : W × W) (j : ℤ),
      (linearized α T p.1 (-x+p.2*p.1^2) (emit α u) - loc α x p.1 z • emit α u) j =
      (Complex.I * (scale α:ℂ) * ((x-j-p.2*p.1^2:ℝ):ℂ)) •
        emit α (f.pencil (Family.atScale ((p.1:ℂ),(p.2:ℂ))) ((p.1:ℂ)^2*z) u) j

theorem ready {α x : ℝ} {Y : ℂ → Data.Jet W} (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2)
    (hr : wave α x + wave α (x+2) = 2) (hY : Germ α Y) (S : Symbols α x)
    (F : FullPencil α x 0 Y) (t : ℝ) :
    ∀ᶠ p : Plane in 𝓝 (0,t), Ready α x (stokes α Y) (S.family ha hx hx' hr hY F) p := by
  have he : Tendsto (fun p : Plane => p.1) (𝓝 (0,t)) (𝓝 0) := continuous_fst.tendsto _
  have hc : Tendsto (fun p : Plane => (p.1:ℂ)) (𝓝 (0,t)) (𝓝 0) := by
    simpa using! (Complex.continuous_ofReal.comp continuous_fst).tendsto ((0:ℝ),t)
  have hδ : Tendsto (fun p : Plane => p.2*p.1^2) (𝓝 (0,t)) (𝓝 0) := by
    simpa using (show Continuous (fun p : Plane => p.2*p.1^2) by fun_prop).tendsto (0,t)
  have hz := hδ.eventually (Ioo_mem_nhds (show x-1/2 < 0 by linarith) hx)
  filter_upwards [he.eventually hY.2.2.2,hc.eventually hY.2.2.1,hδ.eventually S.near,
    he.eventually (hY.branch ha).2.2.2.2,hz] with p hsym hfix hS hst hz'
  have hq (j : ℤ) : x-j-p.2*p.1^2 ≠ 0 := by
    intro hz0
    rcases le_or_gt j 0 with hj|hj
    · linarith only [hz0,show (j:ℝ) ≤ 0 by exact_mod_cast hj,hz'.2]
    · linarith only [hz0,show (1:ℝ) ≤ j by exact_mod_cast (show 1 ≤ j by omega),hz'.1]
  refine ⟨⟨by linarith only [hz'.1],by linarith only [hz'.2]⟩,hst,hq,?_⟩
  exact fun z w j => S.identify ha hx hx' hr hY F p.1 p.2 z w j hS hsym hfix (hq j)

private theorem radius {B : Two → ℂ → Prop}
    (h : ∀ᶠ w : Two × ℂ in 𝓝 (0,0), B w.1 w.2) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ p in 𝓝 (0:Two), ∀ z : ℂ, ‖z‖ < r → B p z := by
  rw [nhds_prod_eq] at h
  obtain ⟨u,hu,v,hv,H⟩ := Filter.mem_prod_iff.mp h
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨r,hr,?_⟩
  filter_upwards [hu] with p hp z hz
  exact H (show (p,z) ∈ u ×ˢ v from ⟨hp,hball (by simpa [Metric.mem_ball] using hz)⟩)

def Good (f : Family (W × W)) (r : ℝ) (p : Two) (y : Col (W × W)) : Prop :=
  y = f.H p (p.1 • f.step p y) ∧
    ∀ z : ℂ, ‖z‖ < r → IsUnit (f.test p y z)

private theorem atPoint {α x r : ℝ} {T : Stokes} (ha : 0 < α) (f : Family (W × W))
    (rs : ∀ v, f.P.R (f.P.S v) = v) (p : Plane) (y : Col (W × W))
    (h : Ready α x T f p) (g : Good f r (Family.atScale ((p.1:ℂ),(p.2:ℂ))) y) (he : p.1 ≠ 0) :
    Zone (-x+p.2*p.1^2) ∧ ∀ z : ℂ, ‖(p.1:ℂ)^2*z‖ < r →
      (Eigen α T p.1 (-x+p.2*p.1^2) (loc α x p.1 z) ↔
        ∃ v : Two, v ≠ 0 ∧ f.small ((p.1:ℂ),(p.2:ℂ)) y v = z • v) := by
  obtain ⟨hz,hst,hq,hid⟩ := h
  obtain ⟨hp,hunit⟩ := g
  exact ⟨hz,fun z hb => physical_iff ha hst hq f rs y z hp (hunit _ hb) he (hid z)⟩

private theorem scaledGood (f : Family (W × W)) (G : Two → Col (W × W))
    (hG : AnalyticAt ℂ G 0) (hg : ∀ᶠ p in 𝓝 (0:Two), G p = f.H p (p.1 • f.step p (G p))) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, ∀ᶠ p : Plane in 𝓝 (0,t),
      Good f r (Family.atScale ((p.1:ℂ),(p.2:ℂ))) (G (Family.atScale ((p.1:ℂ),(p.2:ℂ)))) := by
  obtain ⟨r,hr,hu⟩ := radius (B := fun p z => IsUnit (f.test p (G p) z)) (f.regular hG)
  refine ⟨r,hr,?_⟩
  intro t
  have ht : Tendsto (fun p : Plane => Family.atScale ((p.1:ℂ),(p.2:ℂ))) (𝓝 (0,t)) (𝓝 0) := by
    have hc : Continuous (fun p : Plane => Family.atScale ((p.1:ℂ),(p.2:ℂ))) := by
      unfold Family.atScale
      fun_prop
    simpa [Family.atScale] using! hc.tendsto (0,t)
  exact ht.eventually (hg.and hu)

theorem reductionOfGraph {α x a d : ℝ} {T : Stokes} (ha : 0 < α) (f : Family (W × W))
    (rs : ∀ v, f.P.R (f.P.S v) = v)
    (hready : ∀ t : ℝ, ∀ᶠ p : Plane in 𝓝 (0,t), Ready α x T f p)
    (hi : ∀ (t : ℝ) (v : Two), f.small (0,t) (f.P.N.comp f.P.V) v =
    (((a+t*(-1+deriv (wave α) (x+2)):ℝ):ℂ)*v.1 + (physicalN α x:ℂ)*v.2,
      (physicalM α x:ℂ)*v.1 + ((d+t*(-1-deriv (wave α) x):ℝ):ℂ)*v.2))
    {G : Two → Col (W × W)} (hG : AnalyticAt ℂ G 0) (h0 : G 0 = f.P.N.comp f.P.V)
    (hg : ∀ᶠ p in 𝓝 (0:Two), G p = f.H p (p.1 • f.step p (G p))) :
    ∃ r, Reduction α x T (fun p => f.small p (G (Family.atScale p))) a d r := by
  obtain ⟨r,hr',good⟩ := scaledGood f G hG hg
  refine ⟨r,hr',fun t => f.analyticSmall hG t,?_,?_⟩
  · intro t w
    have he : Family.atScale (0,t) = 0 := by simp [Family.atScale]
    exact (congrArg (fun g => f.small (0,t) g w) ((congrArg G he).trans h0)).trans (hi t w)
  intro t
  filter_upwards [hready t,good t] with p hh gg
  exact atPoint ha f rs p (G (Family.atScale ((p.1:ℂ),(p.2:ℂ)))) hh gg

theorem abstractReduction {α x a d : ℝ} {T : Stokes} (ha : 0 < α) (f : Family (W × W))
    (rs : ∀ v, f.P.R (f.P.S v) = v)
    (hready : ∀ t : ℝ, ∀ᶠ p : Plane in 𝓝 (0,t), Ready α x T f p)
    (hi : ∀ (t : ℝ) (v : Two), f.small (0,t) (f.P.N.comp f.P.V) v =
    (((a+t*(-1+deriv (wave α) (x+2)):ℝ):ℂ)*v.1 + (physicalN α x:ℂ)*v.2,
      (physicalM α x:ℂ)*v.1 + ((d+t*(-1-deriv (wave α) x):ℝ):ℂ)*v.2)) :
    ∃ A r, Reduction α x T A a d r := by
  obtain ⟨G,hG,h0,hg⟩ := f.graph
  obtain ⟨r,H⟩ := reductionOfGraph ha f rs hready hi hG h0 hg
  exact ⟨_,r,H⟩

theorem reduce {α x : ℝ} {Y : ℂ → Data.Jet W}
    (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2)
    (hr : wave α x + wave α (x+2) = 2) (hY : Germ α Y) :
    ∃ A a d r, Reduction α x (stokes α Y) A a d r := by
  obtain ⟨S⟩ := symbols (α := α) hx hx'
  obtain ⟨F⟩ := full_pencil ha hx hx' hY 0
  let f := S.family ha hx hx' hr hY F
  obtain ⟨a,d,hi⟩ := S.initial ha hx hx' hr hY F
  obtain ⟨A,r,h⟩ := abstractReduction (a := a) (d := d) ha f
    (S.rs ha hx hx' hr hY F) (ready ha hx hx' hr hY S F) hi
  exact ⟨A,a,d,r,h⟩

def middle (A : Two → Mat) (p : Plane) := (tr (A (realPt p))).re
def gap (A : Two → Mat) (p : Plane) := (disc (A (realPt p))).re

theorem local_spec {α x a d r : ℝ} {S : Stokes} {A : Two → Mat}
    (H : Reduction α x S A a d r) (hn : 0 < physicalN α x) (t : ℝ) :
    ∀ᶠ p : Plane in 𝓝 (0,t), p.1 ≠ 0 → Zone (-x+p.2*p.1^2) ∧
      ∀ z, EP α x S r p z ↔ (z-(middle A p:ℂ))^2 = -(gap A p:ℂ) := by
  have ha := H.hol t
  obtain ⟨ht,hd⟩ := analyticTrace ha
  have hB : (A (0,t) Blocks.e₂).1 ≠ 0 := by simpa [H.base,Blocks.e₂] using hn.ne'
  have hb : ContinuousAt (fun p => (A p Blocks.e₂).1) (0,(t:ℂ)) :=
    continuous_fst.continuousAt.comp (((ContinuousLinearMap.apply ℂ Two Blocks.e₂).continuous
      |>.continuousAt).comp ha.continuousAt)
  have hc : ContinuousAt (fun p : Plane => ‖(p.1:ℂ)^2‖ *
      (‖tr (A (realPt p))‖ + ‖disc (A (realPt p))‖ + 1)) (0,t) :=
    by
      have h0 : realPt (0,t) = ((0:ℂ),(t:ℂ)) := by simp [realPt]
      have hk : ContinuousAt realPt (0,t) := by unfold realPt; fun_prop
      have h1 := ht.continuousAt
      have h2 := hd.continuousAt
      rw [← h0] at h1 h2
      exact ContinuousAt.mul (by fun_prop) (((h1.comp hk).norm.add
        (h2.comp hk).norm).add continuousAt_const)
  filter_upwards [H.eqv t,(reparam t).eventually (hb.eventually (eventually_ne_nhds hB)),
    hc.eventually (gt_mem_nhds (by simpa using H.rad))] with p hp hp' hsize he
  obtain ⟨hz,heq⟩ := hp he
  change ∀ z : ℂ, ‖(p.1:ℂ)^2*z‖ < r → (Eigen _ _ _ _ (loc α x p.1 z) ↔
    ∃ v : Two, v ≠ 0 ∧ A (realPt p) v = z • v) at heq
  let m := tr (A (realPt p))
  let b := disc (A (realPt p))
  have HH (z : ℂ) : EP α x S r p z ↔ (z-m)^2 = -b := by
    constructor
    · exact fun h => (roots _ _ hp').mp ((heq z h.2).mp h.1)
    intro h
    have hl : ‖(p.1:ℂ)^2*z‖ < r := by
      rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (bound h) (norm_nonneg _)) hsize
    exact ⟨(heq z hl).mpr ((roots _ _ hp').mpr h),hl⟩
  obtain ⟨hm,hb'⟩ := reality m b (fun z h => (HH _).mp (ep_conj ((HH z).mpr h)))
  refine ⟨hz,fun z => ?_⟩
  change EP _ _ _ _ _ _ ↔ (z-(m.re:ℂ))^2 = -(b.re:ℂ)
  rw [hm,hb']
  exact HH z
end HPTBW.Island
