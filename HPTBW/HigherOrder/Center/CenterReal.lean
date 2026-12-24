import HPTBW.HigherOrder.Center.Center
import HPTBW.HigherOrder.Morse.MorseReal

/-!
# Real slices of the shifted center

See `slice_y` and `dy_shift`.
-/

noncomputable section
namespace HPTBW.Center
open Filter Topology Morse
open scoped ComplexConjugate

def reflect (u : X) : X := (conj u.1,conj u.2.1,conj u.2.2)
def RealGerm (f : Entry) : Prop := ∀ᶠ u in 𝓝 (0:X), f (reflect u) = conj (f u)
def offset (z y : ℂ → ℂ) (u : X) : X := (u.1 + z u.2.1, u.2.1,u.2.2+y u.2.1)
def shift (z y : ℂ → ℂ) (f : Entry) : Entry := f ∘ offset z y

theorem reflect_lim : Tendsto reflect (𝓝 0) (𝓝 0) := by
  have h : Continuous reflect := by unfold reflect; fun_prop
  simpa [reflect] using! h.continuousAt.tendsto (x := 0)

namespace Joint
variable {f g : Entry} {z y : ℂ → ℂ} (s : Joint f g z y)
include s

theorem real (hf : RealGerm f) (hg : RealGerm g) :
    ∀ᶠ e : ℝ in 𝓝 (0:ℝ), conj (z e) = z e ∧ conj (y e) = y e := by
  have he : Tendsto (fun e : ℝ => (e:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.continuousAt.tendsto (x := 0)
  have hz := s.az.continuousAt.tendsto.comp he
  have hy := s.ay.continuousAt.tendsto.comp he
  rw [s.z0] at hz
  rw [s.y0] at hy
  have ht : Tendsto (fun e : ℝ => (z e,(e:ℂ),y e)) (𝓝 0) (𝓝 (0:X)) :=
    hz.prodMk_nhds (he.prodMk_nhds hy)
  filter_upwards [he.eventually s.eqn,ht.eventually hf,ht.eventually hg,
    (reflect_lim.comp ht).eventually s.unique] with e h hf hg hu
  have h₁ := hf.trans (by rw [h.1,map_zero])
  have h₂ := hg.trans (by rw [h.2,map_zero])
  simpa only [Function.comp_apply,reflect,Complex.conj_ofReal] using hu h₁ h₂

theorem analytic_offset : AnalyticAt ℂ (offset z y) 0 := by
  have a : AnalyticAt ℂ (fun u : X => u.2.1) 0 := analyticAt_fst.comp analyticAt_snd
  have c : AnalyticAt ℂ (fun u : X => u.2.2) 0 := analyticAt_snd.comp analyticAt_snd
  exact (analyticAt_fst.add (s.az.comp (f := fun u : X => u.2.1) a)).prod
    (a.prod (c.add (s.ay.comp (f := fun u : X => u.2.1) a)))

theorem offset_zero : offset z y 0 = 0 := by simp [offset,s.z0,s.y0]

theorem analytic_shift {a : Entry} (ha : AnalyticAt ℂ a 0) : AnalyticAt ℂ (shift z y a) 0 :=
  (show AnalyticAt ℂ a (offset z y 0) by rw [s.offset_zero]; exact ha).comp s.analytic_offset

theorem reflects_shift (hf : RealGerm f) (hg : RealGerm g) {a : Entry} (ha : RealGerm a) :
    Reflects (shift z y a) := by
  have ht := s.analytic_offset.continuousAt.tendsto
  rw [s.offset_zero] at ht
  have he : Tendsto (fun u : Z => u.2.1) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.tendsto.comp (continuousAt_snd (p := (0:Z))).tendsto
  filter_upwards [(ht.comp lift_lim).eventually ha,he.eventually (s.real hf hg)] with u h h'
  simpa only [reflect,lift,Function.comp_apply,offset,shift,rp,map_add,Complex.conj_ofReal,
    h'.1,h'.2] using h

theorem axis (z' y' : ℂ) : offset z y (z',0,y') = (z',0,y') := by
  simp [offset,s.z0,s.y0]

theorem dz_shift {a : Entry} (ha : AnalyticAt ℂ a 0) : dz (shift z y a) 0 = dz a 0 := by
  have h := dz_slice (z := 0) (p := 0) (s.analytic_shift ha)
  apply h.unique
  exact (dz_slice (z := 0) (p := 0) ha).congr_of_eventuallyEq
    (.of_forall fun t => congrArg a (s.axis t 0))

omit s in
theorem slice_y {a : Entry} (ha : AnalyticAt ℂ a 0) :
    HasDerivAt (fun t : ℂ => a (0,0,t)) (dy a) 0 := by
  have ht : HasDerivAt (fun t : ℂ => ((0:ℂ),(0:ℂ),t)) (0,0,1) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  exact ha.hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt _ ht

theorem dy_shift {a : Entry} (ha : AnalyticAt ℂ a 0) : dy (shift z y a) = dy a := by
  apply (slice_y (s.analytic_shift ha)).unique
  exact (slice_y ha).congr_of_eventuallyEq (.of_forall fun t => congrArg a (s.axis 0 t))

end Joint
end HPTBW.Center
