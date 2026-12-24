import HPTBW.HigherOrder.Center.CenterReal

/-! A symmetric 2×2 analytic Schur germ. All derivative hypotheses are
at the unperturbed origin. Only the two diagonal equations are recentered. -/
noncomputable section
namespace HPTBW.Center
open Filter Topology Morse
open scoped ComplexConjugate

def det (A D C : Entry) (u : X) := A u*D u - C u ^ 2

structure Crossing (A D C : Entry) (a d v w : ℝ) : Prop where
  hA : AnalyticAt ℂ A 0
  hD : AnalyticAt ℂ D 0
  hC : AnalyticAt ℂ C 0
  A0 : A 0 = 0
  D0 : D 0 = 0
  C0 : C 0 = 0
  Az : dz A 0 = a
  Dz : dz D 0 = d
  Cz : dz C 0 = 0
  Ay : dy A = -dz A 0*v
  Dy : dy D = -dz D 0*w
  Cy : dy C = 0
  sign : a*d < 0
  split : v ≠ w

structure Centered (A D C : Entry) (a d v w : ℝ) : Prop extends Crossing A D C a d v w where
  realA : Reflects A
  realD : Reflects D
  realC : Reflects C
  eqn : ∀ᶠ e in 𝓝 (0:ℂ), A (0,e,0) = 0 ∧ D (0,e,0) = 0

namespace Crossing
variable {A D C : Entry} {a d v w : ℝ} (s : Crossing A D C a d v w)
include s

theorem recenter (hA : RealGerm A) (hD : RealGerm D) (hC : RealGerm C) :
    ∃ z y, Joint A D z y ∧ Centered (shift z y A) (shift z y D) (shift z y C) a d v w := by
  have hn := mul_ne_zero_iff.mp s.sign.ne
  obtain ⟨z,y,h⟩ := joint s.hA s.hD s.A0 s.D0
    (s.Az ▸ Complex.ofReal_ne_zero.mpr hn.1)
    (s.Dz ▸ Complex.ofReal_ne_zero.mpr hn.2)
    s.Ay s.Dy (Complex.ofReal_injective.ne s.split)
  refine ⟨z,y,h,⟨⟨h.analytic_shift s.hA,h.analytic_shift s.hD,h.analytic_shift s.hC,
    ?_,?_,?_,(h.dz_shift s.hA).trans s.Az,(h.dz_shift s.hD).trans s.Dz,
    (h.dz_shift s.hC).trans s.Cz,?_,?_,(h.dy_shift s.hC).trans s.Cy,s.sign,s.split⟩,
    h.reflects_shift hA hD hA,h.reflects_shift hA hD hD,h.reflects_shift hA hD hC,?_⟩⟩
  · simp [shift,h.offset_zero,s.A0]
  · simp [shift,h.offset_zero,s.D0]
  · simp [shift,h.offset_zero,s.C0]
  · rw [h.dy_shift s.hA,h.dz_shift s.hA,s.Ay]
  · rw [h.dy_shift s.hD,h.dz_shift s.hD,s.Dy]
  · simpa [shift,offset] using h.eqn

theorem analytic_det : AnalyticAt ℂ (det A D C) 0 :=
  (s.hA.mul s.hD).sub (s.hC.pow 2)

omit s in
private theorem diff {u : X} (ha : AnalyticAt ℂ A u) (hd : AnalyticAt ℂ D u)
    (hc : AnalyticAt ℂ C u) :
    dz (det A D C) u = dz A u * D u + A u * dz D u - 2*C u*dz C u := by
  obtain ⟨z,p⟩ := u
  have h := (dz_slice ((ha.mul hd).sub (hc.pow 2))).unique
    (((dz_slice ha).mul (dz_slice hd)).sub ((dz_slice hc).pow 2))
  simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using! h

theorem second : dz (dz (det A D C)) 0 = -2*((-(a*d) : ℝ):ℂ) := by
  have ht : Tendsto (fun z : ℂ => (z,(0:P))) (𝓝 0) (𝓝 (0:X)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have he : (fun z : ℂ => dz (det A D C) (z,0)) =ᶠ[𝓝 0] fun z =>
      dz A (z,0)*D (z,0) + A (z,0)*dz D (z,0) - 2*C (z,0)*dz C (z,0) := by
    filter_upwards [ht.eventually s.hA.eventually_analyticAt,ht.eventually s.hD.eventually_analyticAt,
      ht.eventually s.hC.eventually_analyticAt] with z ha hd hc
    exact diff ha hd hc
  have h := (((dz_slice (z := 0) (p := 0) (dz_analytic s.hA)).mul
    (dz_slice (z := 0) (p := 0) s.hD)).add
    ((dz_slice (z := 0) (p := 0) s.hA).mul (dz_slice (z := 0) (p := 0) (dz_analytic s.hD)))).sub
    (((dz_slice (z := 0) (p := 0) s.hC).const_mul 2).mul
      (dz_slice (z := 0) (p := 0) (dz_analytic s.hC)))
  have hi := (dz_slice (z := 0) (p := 0) (dz_analytic s.analytic_det)).unique
    (h.congr_of_eventuallyEq he)
  change dz (dz (det A D C)) 0 = dz (dz A) 0 * D 0 + dz A 0 * dz D 0 +
    (dz A 0 * dz D 0 + A 0 * dz (dz D) 0) -
      (2*dz C 0 * dz C 0 + 2*C 0 * dz (dz C) 0) at hi
  rw [hi,s.A0,s.D0,s.C0,s.Az,s.Dz,s.Cz]
  push_cast
  ring

theorem normal : ∃ m H R ψ, Normal (det A D C) (-(a*d)) m H R ψ := by
  refine Morse.normal s.analytic_det ?_ ?_ s.second (neg_pos.mpr s.sign)
  · simp [det,s.A0,s.D0,s.C0]
  · rw [diff s.hA s.hD s.hC,s.A0,s.D0,s.C0]
    ring

end Crossing
end HPTBW.Center
