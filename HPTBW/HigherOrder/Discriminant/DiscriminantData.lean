import HPTBW.HigherOrder.Resonance.GeneralDivision
import HPTBW.HigherOrder.Peak.PeakLaw

/-! Real analytic discriminant of the symmetric two-mode reduction.
Coordinates are (z,(e,y)), with z,y relative to the exact diagonal center. -/
noncomputable section
namespace HPTBW.Discriminant
open Island Filter Topology Set

abbrev Three := ℝ × Plane
abbrev Scalar := Three → ℝ
abbrev O : Plane := (0,0)

def atZero (f : Scalar) (p : Plane) := f (0,p)
def dz (f : Scalar) (p : Plane) := deriv (fun z : ℝ => f (z,p)) 0

structure Reduction (P R B K : Scalar) (m M : Field2) (b : ℝ → ℝ) (v w : ℝ) : Prop where
  aP : AnalyticAt ℝ P (0,O)
  aR : AnalyticAt ℝ R (0,O)
  aB : AnalyticAt ℝ B (0,O)
  aK : AnalyticAt ℝ K (0,O)
  am : AnalyticAt ℝ m O
  centered : ∀ᶠ e in 𝓝 (0:ℝ), atZero P (e,0) = 0 ∧ atZero R (e,0) = 0 ∧
    atZero B (e,0) = b e
  b0 : b 0 = 0
  m0 : m O = 0
  sign : dz P O * dz R O < 0
  split : v ≠ w
  py : deriv (sectionAt (atZero P) 0) 0 = -dz P O * v
  ry : deriv (sectionAt (atZero R) 0) 0 = -dz R O * w
  by0 : deriv (sectionAt (atZero B) 0) 0 = 0
  bz : dz B O = 0
  morse : ∀ᶠ p in 𝓝 O, ∀ᶠ z in 𝓝 (0:ℝ),
    P (z,p)*R (z,p)-B (z,p)^2 = M p - K (z,p)*(z-m p)^2

theorem analytic_zero {f : Scalar} (h : AnalyticAt ℝ f (0,O)) : AnalyticAt ℝ (atZero f) O :=
  h.comp (f := fun p => (0,p)) (analyticAt_const.prod analyticAt_id)

theorem has_z {f : Scalar} {p : Plane} (h : AnalyticAt ℝ f (0,p)) :
    HasDerivAt (fun z : ℝ => f (z,p)) (dz f p) 0 :=
  (h.comp (f := fun z => (z,p)) (analyticAt_id.prod analyticAt_const)).differentiableAt.hasDerivAt

theorem analytic_dz {f : Scalar} (h : AnalyticAt ℝ f (0,O)) : AnalyticAt ℝ (dz f) O := by
  have hg := (((ContinuousLinearMap.apply ℝ ℝ ((1,O):Three)).analyticAt _).comp h.fderiv)
  have ht : AnalyticAt ℝ (fun p : Plane => ((0:ℝ),p)) O := analyticAt_const.prod analyticAt_id
  apply (hg.comp (f := fun p => (0,p)) ht).congr
  filter_upwards [ht.continuousAt.eventually h.eventually_analyticAt] with p hp
  have hd : HasDerivAt (fun z : ℝ => (z,p)) (1,O) 0 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  exact (hp.differentiableAt.hasFDerivAt.comp_hasDerivAt _ hd).deriv.symm

theorem slice_divide {f : Field2} (h : AnalyticAt ℝ f O) :
    ∃ g : Field2, AnalyticAt ℝ g O ∧ g O = deriv (sectionAt f 0) 0 ∧
    ∀ᶠ p in 𝓝 O, f p = f (p.1,0)+p.2*g p := by
  have hs : AnalyticAt ℝ (fun p : Plane => (p.2,p.1)) O := analyticAt_snd.prod analyticAt_fst
  obtain ⟨g,hg,he⟩ := General.local_quotient
    (h.comp (f := fun p : Plane => (p.2,p.1)) hs)
  let G := fun p : Plane => g (p.2,p.1)
  have hG : AnalyticAt ℝ G O := hg.comp (f := fun p : Plane => (p.2,p.1)) hs
  have hx : ∀ᶠ p in 𝓝 O, f p = f (p.1,0)+p.2*G p := by
    filter_upwards [hs.continuousAt.eventually he] with p hp
    change p.2*G p = f p - f (p.1,0) at hp
    linarith
  refine ⟨G,hG,?_,hx⟩
  have ha : AnalyticAt ℝ (fun y : ℝ => ((0:ℝ),y)) 0 := analyticAt_const.prod analyticAt_id
  have hd := (hG.comp (f := fun y => (0,y)) ha).differentiableAt.hasDerivAt
  have h' := ((hasDerivAt_id' (0:ℝ)).mul hd).const_add (f O)
  have hj : HasDerivAt (sectionAt f 0) (G O) 0 := by
    have heq : sectionAt f 0 =ᶠ[𝓝 (0:ℝ)] fun y => f O + y * G (0,y) := by
      filter_upwards [ha.continuousAt.eventually hx] with y hy
      exact hy
    apply HasDerivAt.congr_of_eventuallyEq _ heq
    simpa [O,Function.comp_def] using! h'
  exact hj.deriv.symm

namespace Reduction
variable {P R B K : Scalar} {m M : Field2} {b : ℝ → ℝ} {v w : ℝ}
  (s : Reduction P R B K m M b v w)
include s

theorem analytic_b : AnalyticAt ℝ b 0 := by
  apply ((analytic_zero s.aB).comp (f := fun e => (e,0)) (analyticAt_id.prod analyticAt_const)).congr
  exact s.centered.mono fun _ h => h.2.2

theorem station :
    ∀ᶠ p in 𝓝 O, dz P p*atZero R p + atZero P p*dz R p - 2*atZero B p*dz B p =
      m p * (2 * atZero K p - dz K p * m p) := by
  have ht : Tendsto (fun p : Plane => ((0:ℝ),p)) (𝓝 O) (𝓝 (0,O)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [s.morse,ht.eventually s.aP.eventually_analyticAt,
    ht.eventually s.aR.eventually_analyticAt,ht.eventually s.aB.eventually_analyticAt,
    ht.eventually s.aK.eventually_analyticAt] with p h hp hr hb hk
  have hl := ((has_z hp).mul (has_z hr)).sub ((has_z hb).pow 2)
  have hu := ((has_z hk).mul (((hasDerivAt_id' (0:ℝ)).sub_const (m p)).pow 2)).const_sub (M p)
  have he := hl.unique (hu.congr_of_eventuallyEq h)
  unfold atZero
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply] at he
  linarith only [he]

theorem curvature : atZero K O = -(dz P O*dz R O) := by
  obtain ⟨hp,hr,hb⟩ := s.centered.self_of_nhds
  rw [s.b0] at hb
  change P (0,O) = 0 at hp
  change R (0,O) = 0 at hr
  change B (0,O) = 0 at hb
  have hm := s.morse.self_of_nhds
  have hm0 := hm.self_of_nhds
  simp only [hp,hr,hb,s.m0,sub_zero,mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0)] at hm0
  let q := fun (f : Scalar) => dslope (fun z => f (z,O)) 0
  have hq {f : Scalar} (h : AnalyticAt ℝ f (0,O)) :
      Tendsto (q f) (𝓝[≠] (0:ℝ)) (𝓝 (dz f O)) := by
    have hh := (continuousAt_dslope_same.mpr (has_z h).differentiableAt).tendsto
    rw [dslope_same,(has_z h).deriv] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  have hl := ((hq s.aP).mul (hq s.aR)).sub ((hq s.aB).pow 2)
  have hk : Tendsto (fun z => -K (z,O)) (𝓝[≠] (0:ℝ)) (𝓝 (-atZero K O)) :=
    (s.aK.continuousAt.tendsto.comp
      ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)).neg
  have he : (fun z => q P z*q R z - q B z^2) =ᶠ[𝓝[≠] (0:ℝ)] fun z => -K (z,O) := by
    filter_upwards [hm.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with z h hz
    change z ≠ 0 at hz
    have hu (f : Scalar) (hf : f (0,O) = 0) : z*q f z = f (z,O) := by
      simpa [smul_eq_mul,hf,q] using sub_smul_dslope (fun r => f (r,O)) 0 z
    rw [← hu P hp,← hu R hr,← hu B hb,← hm0,s.m0] at h
    apply mul_left_cancel₀ (pow_ne_zero 2 hz)
    linarith only [h]
  have h := tendsto_nhds_unique (hl.congr' he) hk
  rw [s.bz,zero_pow (by decide : 2 ≠ 0)] at h
  linarith

end Reduction
end HPTBW.Discriminant
