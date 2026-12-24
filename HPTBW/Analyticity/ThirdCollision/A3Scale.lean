import HPTBW.HigherOrder.Center.CenterCrossing

/-! Divide in an independent variable t before setting t to the actual
off-diagonal entry. No assumption on the order of vanishing is needed. -/
noncomputable section
namespace HPTBW.A3
open Filter Topology Morse Center
set_option maxHeartbeats 1000000

private def ray (b : ℂ) (u : X) : X := (u.1*u.2.2,u.2.1,u.1*b)

private theorem divided {f : Entry} (hf : AnalyticAt ℂ f 0) (b u : ℂ) :
    ∃ g : Entry, AnalyticAt ℂ g (0,0,u) ∧
    (∀ᶠ x in 𝓝 ((0,0,u):X), f (ray b x) = f (0,x.2.1,0) + x.1*g x) ∧
    ∀ᶠ w in 𝓝 u, g (0,0,w) = w*dz f 0 + b*dy f := by
  have hr : AnalyticAt ℂ (ray b) (0,0,u) := by
    have ha : AnalyticAt ℂ (fun x : X => x.2.2) (0,0,u) := analyticAt_snd.comp analyticAt_snd
    have he : AnalyticAt ℂ (fun x : X => x.2.1) (0,0,u) := analyticAt_fst.comp analyticAt_snd
    exact (analyticAt_fst.mul ha).prod (he.prod (analyticAt_fst.mul analyticAt_const))
  obtain ⟨g,hg,h⟩ := local_quotient (hf.comp_of_eq hr (by simp [ray]))
  have eq : ∀ᶠ x in 𝓝 ((0,0,u):X), f (ray b x) = f (0,x.2.1,0) + x.1*g x := by
    filter_upwards [h] with x hx
    simpa [Function.comp,ray,smul_eq_mul,add_comm] using (eq_sub_iff_add_eq.mp hx).symm
  refine ⟨g,hg,eq,?_⟩
  have ht : Tendsto (fun w : ℂ => ((0:ℂ),(0:ℂ),w)) (𝓝 u) (𝓝 (0,0,u)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  filter_upwards [ht.eventually hg.eventually_analyticAt,ht.eventually eq.eventually_nhds] with w hw he
  have hi : Tendsto (fun t : ℂ => (t,(0:ℂ),w)) (𝓝 0) (𝓝 (0,0,w)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hd : HasDerivAt (fun t : ℂ => ray b (t,0,w)) (w,0,b) 0 := by
    simpa only [one_mul,ray] using! (((hasDerivAt_id' (0:ℂ)).mul_const w).prodMk
      ((hasDerivAt_const (0:ℂ) (0:ℂ)).prodMk ((hasDerivAt_id' (0:ℂ)).mul_const b)))
  have hh := (show AnalyticAt ℂ f (ray b (0,0,w)) by simpa [ray] using! hf).hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt _ hd
  have hj := ((hasDerivAt_id' (0:ℂ)).mul (dz_slice hw)).const_add (f (0,0,0))
  have hq := (hj.congr_of_eventuallyEq (hi.eventually he)).unique hh
  have hv : ((w,0,b):X) = w • ((1,0):X) + b • ((0,0,1):X) := by simp
  simpa only [one_mul,zero_mul,add_zero,show ray b (0,0,w) = 0 by simp [ray],hv,
    map_add,map_smul,smul_eq_mul,dz,dy] using! hq

def coupling (C : Entry) (e : ℂ) := C (0,e,0)

theorem coupling_an {C : Entry} (h : AnalyticAt ℂ C 0) : AnalyticAt ℂ (coupling C) 0 :=
  h.comp_of_eq (f := fun e : ℂ => (0,e,0)) (analyticAt_const.prod
    (analyticAt_id.prod analyticAt_const)) rfl

def path (C : Entry) (b : ℂ) (p : P) : X := (coupling C p.1*p.2,p.1,coupling C p.1*b)

theorem scaled {f C : Entry} {s : ℂ} (hf : AnalyticAt ℂ f 0)
    (hc : AnalyticAt ℂ C 0) (hc0 : C 0 = 0)
    (he : ∀ᶠ e in 𝓝 (0:ℂ), f (0,e,0) = coupling C e*s) (b u : ℂ) :
    ∃ F : P → ℂ, AnalyticAt ℂ F (0,u) ∧
      (∀ᶠ p in 𝓝 ((0,u):P), f (path C b p) = coupling C p.1 * F p) ∧
      ∀ᶠ w in 𝓝 u, F (0,w) = s + (w*dz f 0 + b*dy f) := by
  obtain ⟨g,hg,eq,h0⟩ := divided hf b u
  let i (p : P) : X := (coupling C p.1,p)
  have hi : AnalyticAt ℂ i (0,u) :=
    ((coupling_an hc).comp_of_eq (f := fun p : P => p.1) analyticAt_fst rfl).prod analyticAt_id
  have hz : coupling C 0 = 0 := hc0
  have hi0 : i (0,u) = (0,0,u) := by simp [i,hz]
  refine ⟨fun p => s + g (i p),analyticAt_const.add (hg.comp_of_eq hi hi0),?_,?_⟩
  · have ht := hi.continuousAt.tendsto
    rw [hi0] at ht
    filter_upwards [ht.eventually eq,(continuousAt_fst (p := ((0,u):P))).eventually he] with p h h'
    change f (path C b p) = f (0,p.1,0) + coupling C p.1 * g (i p) at h
    rw [h,h',mul_add]
  · filter_upwards [h0] with w h
    simp [i,hz,h]

end HPTBW.A3
