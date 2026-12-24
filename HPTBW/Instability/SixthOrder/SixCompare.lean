import HPTBW.HigherOrder.Center.CenterCrossing
/-! A local comparison based on analytic secants. With the diagonal
equations centered, their two differences form a nonsingular system
near the origin. Thus an error o(e^n) in both diagonal entries gives an
error o(e^n) in the off-diagonal entry at the exact center. -/
noncomputable section
namespace HPTBW.Center
open Filter Topology Morse
set_option maxHeartbeats 1000000

private def rotate (u : X) : X := (0,u.2.1,u.1)

private theorem divide {f : Entry} (hf : AnalyticAt ℂ f 0) :
    ∃ g : Entry, AnalyticAt ℂ g 0 ∧ g 0 = dz f 0 ∧
      ∀ᶠ x in 𝓝 (0:X), x.1*g x = f x - f (0,x.2) := by
  obtain ⟨g,hg,he⟩ := local_quotient (z := 0) hf
  refine ⟨g,hg,?_,he⟩
  have ht : Tendsto (fun z : ℂ => (z,(0:P))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hd := (hasDerivAt_id' (0:ℂ)).mul (dz_slice hg)
  have hh := (dz_slice (z := 0) (p := 0) hf).sub_const (f 0)
  have h := hd.unique (hh.congr_of_eventuallyEq (ht.eventually he))
  simpa only [one_mul,zero_mul,add_zero] using! h

theorem secants {f : Entry} (hf : AnalyticAt ℂ f 0) :
    ∃ g h : Entry, ContinuousAt g 0 ∧ ContinuousAt h 0 ∧ g 0 = dz f 0 ∧ h 0 = dy f ∧
      ∀ᶠ x in 𝓝 (0:X), f x = f (0,x.2.1,0) + x.1*g x + x.2.2*h x := by
  have har : AnalyticAt ℂ rotate 0 :=
    analyticAt_const.prod ((analyticAt_fst.comp analyticAt_snd).prod analyticAt_fst)
  have ha : AnalyticAt ℂ (f ∘ rotate) 0 := hf.comp (f := rotate) har
  obtain ⟨g,hg,hg0,ge⟩ := divide hf
  obtain ⟨h,hh,hh0,he⟩ := divide ha
  let t := fun u : X => (u.2.2,u.2.1,(0:ℂ))
  have at' : AnalyticAt ℂ t 0 :=
    (analyticAt_snd.comp analyticAt_snd).prod ((analyticAt_fst.comp analyticAt_snd).prod analyticAt_const)
  refine ⟨g,h ∘ t,hg.continuousAt,hh.continuousAt.comp (f := t) at'.continuousAt,hg0,?_,?_⟩
  · exact hh0.trans ((dz_slice (z := 0) (p := 0) ha).unique (Joint.slice_y hf))
  have ht : Tendsto t (𝓝 0) (𝓝 0) := at'.continuousAt
  filter_upwards [ge,ht.eventually he] with u h1 h2
  change u.2.2*h (t u) = f (0,u.2.1,u.2.2) - f (0,u.2.1,0) at h2
  rw [Function.comp_apply,h1,h2]
  change f u = f (0,u.2.1,0) + (f u - f (0,u.2.1,u.2.2)) + _
  ring

private theorem remove {a b c d f g x y z : ℂ} (hne : a*d - b*c ≠ 0) :
    z = (z + x*f + y*g) -
    (((x*a+y*b)*d-(x*c+y*d)*b)*f+((x*c+y*d)*a-(x*a+y*b)*c)*g)/(a*d-b*c) := by
  field_simp
  ring

theorem Crossing.jacobian {A D C : Entry} {a d v w : ℝ} (s : Crossing A D C a d v w) :
    dz A 0 * dy D - dy A * dz D 0 ≠ 0 := by
  rw [s.Ay,s.Dy,s.Az,s.Dz]
  have h : (a:ℂ)*d ≠ 0 := by exact_mod_cast s.sign.ne
  have h' : (v:ℂ)-w ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne s.split)
  convert! mul_ne_zero h h' using 1
  ring

theorem transfer_center {A D C : Entry} {a d v w : ℝ} {n : ℕ} {B : ℂ} {u : ℝ → X}
    (s : Crossing A D C a d v w) (hu : Tendsto u (𝓝[≠] 0) (𝓝 0))
    (he : ∀ᶠ e in 𝓝[≠] (0:ℝ), (u e).2.1 = (e:ℂ))
    (hc : ∀ᶠ e in 𝓝 (0:ℂ), A (0,e,0) = 0 ∧ D (0,e,0) = 0)
    (hA : Tendsto (fun e => A (u e) / (e:ℂ)^n) (𝓝[≠] 0) (𝓝 0))
    (hD : Tendsto (fun e => D (u e) / (e:ℂ)^n) (𝓝[≠] 0) (𝓝 0))
    (hC : Tendsto (fun e => C (u e) / (e:ℂ)^n) (𝓝[≠] 0) (𝓝 B)) :
    Tendsto (fun e : ℝ => C (0,e,0) / (e:ℂ)^n) (𝓝[≠] 0) (𝓝 B) := by
  obtain ⟨r,t,ar,at',er,et,hr⟩ := secants s.hA
  obtain ⟨i,j,ai,aj,ei,ej,hi⟩ := secants s.hD
  obtain ⟨f,g,af,ag,ef,eg,hf⟩ := secants s.hC
  have jac : r 0*j 0 - t 0*i 0 ≠ 0 := by rw [er,ej,et,ei]; exact s.jacobian
  have R := ar.tendsto.comp hu
  have T := at'.tendsto.comp hu
  have I := ai.tendsto.comp hu
  have J := aj.tendsto.comp hu
  have F := af.tendsto.comp hu
  have G := ag.tendsto.comp hu
  have hj := (R.mul J).sub (T.mul I)
  have hl := hC.sub (((((hA.mul J).sub (hD.mul T)).mul F).add
    (((hD.mul R).sub (hA.mul I)).mul G)).div hj jac)
  simp only [zero_mul,sub_zero,add_zero,zero_div] at hl
  have h₀ : Tendsto (fun e : ℝ => (e:ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  apply hl.congr'
  filter_upwards [hu.eventually hr,hu.eventually hi,hu.eventually hf,he,h₀.eventually hc,
    hj.eventually_ne jac] with e h₁ h₂ h₃ e₀ h₄ hj'
  simp only [e₀,h₄.1,h₄.2,zero_add] at h₁ h₂ h₃
  simp only [Pi.div_apply,Function.comp_apply,h₁,h₂,h₃]
  have h := remove (a := r (u e)) (b := t (u e)) (c := i (u e)) (d := j (u e))
    (x := (u e).1) (y := (u e).2.2) (f := f (u e)) (g := g (u e)) (z := C (0,e,0)) hj'
  exact (show _ = _ by
    convert! congrArg (fun x : ℂ => x/(e:ℂ)^n) h.symm using 1
    ring)

end HPTBW.Center
