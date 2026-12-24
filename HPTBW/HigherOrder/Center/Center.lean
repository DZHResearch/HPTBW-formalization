import HPTBW.HigherOrder.Morse.MorseNormal

/-! Exact joint diagonal center by two one-dimensional eliminations.
The first elimination is performed for each of the two diagonal entries
with both parameters free. Distinct slopes give a simple second elimination. -/
noncomputable section
namespace HPTBW.Center
open Filter Topology Morse

abbrev Entry := X → ℂ

def dy (f : Entry) := fderiv ℂ f 0 (0,(0,1))

structure Graph (f : Entry) (r : P → ℂ) : Prop where
  an : AnalyticAt ℂ r 0
  zero : r 0 = 0
  eqn : ∀ᶠ p in 𝓝 (0:P), f (r p,p) = 0
  unique : ∀ᶠ x in 𝓝 (0:X), f x = 0 → x.1 = r x.2

theorem graph {f : Entry} (ha : AnalyticAt ℂ f 0) (h0 : f 0 = 0) (hd : dz f 0 ≠ 0) :
    ∃ r, Graph f r := by
  obtain ⟨r,h⟩ := inverse ha h0 hd
  have ht : AnalyticAt ℂ (fun p : P => ((0:ℂ),p)) 0 := analyticAt_const.prod analyticAt_id
  refine ⟨fun p => r (0,p),h.an.comp (f := fun p => (0,p)) ht,h.zero,
    ht.continuousAt.tendsto.eventually h.right,?_⟩
  filter_upwards [h.left] with x hx he
  rw [he] at hx
  exact hx.symm

theorem Graph.slope {f : Entry} {r : P → ℂ} {v : ℂ} (s : Graph f r)
    (ha : AnalyticAt ℂ f 0) (hd : dz f 0 ≠ 0) (hy : dy f = -dz f 0*v) :
    HasDerivAt (fun t => r (0,t)) v 0 := by
  have ht : HasDerivAt (fun t : ℂ => ((0:ℂ),t)) (0,1) 0 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  let a := fderiv ℂ r 0 (0,1)
  have hr : HasDerivAt (fun t => r (0,t)) a 0 :=
    s.an.hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt _ ht
  have hi : HasDerivAt (fun t : ℂ => (r (0,t),((0:ℂ),t))) (a,(0,1)) 0 := hr.prodMk ht
  have hh := (show HasFDerivAt f (fderiv ℂ f 0) (r (0,0),(0,0)) by
    change HasFDerivAt f _ (r 0,(0:P)); rw [s.zero]; exact ha.hasStrictFDerivAt.hasFDerivAt)
      |>.comp_hasDerivAt _ hi
  have he : (fun t => f (r (0,t), (0,t))) =ᶠ[𝓝 0] fun _ => 0 :=
    ht.continuousAt.tendsto.eventually s.eqn
  have hz : fderiv ℂ f 0 (a,(0,1)) = 0 := hh.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)
  have hid : (a,((0:ℂ),1)) = a • ((1,0):X) + (0,(0,1)) := by simp
  rw [hid,map_add,map_smul,smul_eq_mul] at hz
  change a * dz f 0 + dy f = 0 at hz
  rw [hy] at hz
  have heq : a = v := by
    apply mul_right_cancel₀ hd
    linear_combination hz
  exact heq ▸ hr

structure Joint (f g : Entry) (z y : ℂ → ℂ) : Prop where
  az : AnalyticAt ℂ z 0
  ay : AnalyticAt ℂ y 0
  z0 : z 0 = 0
  y0 : y 0 = 0
  eqn : ∀ᶠ e in 𝓝 (0:ℂ), f (z e,e,y e) = 0 ∧ g (z e,e,y e) = 0
  unique : ∀ᶠ x in 𝓝 (0:X), f x = 0 → g x = 0 → x.1 = z x.2.1 ∧ x.2.2 = y x.2.1

theorem joint {f g : Entry} {v w : ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hdf : dz f 0 ≠ 0) (hdg : dz g 0 ≠ 0)
    (hyf : dy f = -dz f 0*v) (hyg : dy g = -dz g 0*w) (hne : v ≠ w) :
    ∃ z y, Joint f g z y := by
  obtain ⟨r,hr⟩ := graph hf hf0 hdf
  obtain ⟨s,hs⟩ := graph hg hg0 hdg
  have hd := (hr.slope hf hdf hyf).sub (hs.slope hg hdg hyg)
  obtain ⟨y,hy,hy0,he,hu⟩ := analyticRoot_slice (fun p => r p - s p) 0 (v-w)
    (sub_ne_zero.mpr hne) (sub_eq_zero.mpr (hr.zero.trans hs.zero.symm)) (hr.an.sub hs.an) hd
  let p := fun e => (e,y e)
  have hp : AnalyticAt ℂ p 0 := analyticAt_id.prod hy
  have hp0 : p 0 = 0 := Prod.ext rfl hy0
  have ht : Tendsto p (𝓝 0) (𝓝 0) := by simpa only [hp0] using hp.continuousAt.tendsto
  refine ⟨r ∘ p,y,(show AnalyticAt ℂ r (p 0) by rw [hp0]; exact hr.an).comp hp,hy,
    by rw [Function.comp_apply,hp0,hr.zero],hy0,?_,?_⟩
  · filter_upwards [ht.eventually hr.eqn,ht.eventually hs.eqn,he] with e hf hg he
    exact ⟨hf,by rw [Function.comp_apply,show r (p e) = s (p e) from sub_eq_zero.mp he]; exact hg⟩
  · have hq : Tendsto Prod.snd (𝓝 (0:X)) (𝓝 (0:P)) := continuousAt_snd
    filter_upwards [hr.unique,hs.unique,hq.eventually hu] with x hf hg hu hf0 hg0
    have h := hu (sub_eq_zero.mpr ((hf hf0).symm.trans (hg hg0)))
    exact ⟨(hf hf0).trans (congrArg r (Prod.ext rfl h)),h⟩

end HPTBW.Center
