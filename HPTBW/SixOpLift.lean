import HPTBW.SixOpGap
import Mathlib.Tactic.LinearCombination

/-! Recover an eigenvector of the original Bloch operator, including its
physical velocity scaling and the output-index derivatives. -/
noncomputable section
open Filter Topology
namespace HPTBW.Six
open Paper
open Five (YType C eta velN tau)

private theorem scaled {a q : ℝ} {u : ℂ} (ha : 0 < a) (hq : q ≠ 0) (hu : u ≠ 0) :
    (a:ℂ) * q * ((c₀ a:ℂ) * u)^2 * ((u^2)⁻¹ * (scaledK a q:ℂ)) =
      (Real.tanh (a*q):ℂ) := by
  have ht := tanh_pos ha
  have hc : a * q * (c₀ a)^2 * scaledK a q = Real.tanh (a*q) := by
    rw [carrier_c₀_sq ha,scaledK]
    field_simp
  rw [← hc, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow]
  field_simp

private theorem algebra {a q c w t k h r vh vr er : ℂ} (hq : q ≠ 0)
    (ht : a*q*c^2*k = t)
    (e₁ : r + er = (1-w/q)*h - vh)
    (e₂ : k*h - (1-w/q)*r + vr = 0) :
    (Complex.I*a*(-q)*(c*h - c*r - c*vh - c*er),
     Complex.I*a*(-q)*(c*(c*r) - c*(c*vr)) - Complex.I*(-t)*h) =
    ((-Complex.I*a*c*w)*h,(-Complex.I*a*c*w)*(c*r)) := by
  have he : q * (1-w/q) = q-w := by field_simp
  apply Prod.ext
  · dsimp only
    linear_combination Complex.I*a*c*q*e₁ + Complex.I*a*c*h*he
  · dsimp only
    linear_combination Complex.I*a*c^2*q*e₂ + Complex.I*a*c^2*r*he - Complex.I*h*ht

private theorem rawLift {a : ℝ} {Y : YType} {c : Center} {e : ℝ} {z : ℂ}
    (ha : 0 < a) (hy : SymJet (Y e)) (hC : C Y e ≠ 0)
    (hq : ∀ j, q0 a j + dx c e ≠ 0) (h r : W)
    (hn : ∃ j, unpack h j ≠ 0)
    (hh : ∀ j, let u : Two := (e,z)
               let q := q0 a j + dx c e
               let b := 1 - freqN a c u / (q:ℂ)
               unpack r j + unpack (wc (eta Y u) r) j =
                  b * unpack h j - unpack (wc (velN Y u) h) j ∧
               tau Y u * (scaledK a q:ℂ) * unpack h j - b * unpack r j +
                  unpack (wc (velN Y u) r) j = 0) :
    Eigen a (stokes a Y) e (mu a c e) (lam a Y c (e,z)) := by
  let u : Two := (e,z)
  let b := (c₀ a:ℂ) * C Y e
  let v := b • r
  refine ⟨fun j => (unpack h j,unpack v j),unpack_H1 h v,?_,?_⟩
  · obtain ⟨j,hj⟩ := hn
    exact fun he => hj (congrArg (fun g : Vector => (g j).1) he)
  have hv : vel a e (Y e) = b • velN Y u := by
    change (c₀ a:ℂ) • ((e:ℂ) • (phi+(Y e).2.2)) =
      b • ((C Y e)⁻¹ • ((e:ℂ) • (phi+(Y e).2.2)))
    rw [smul_smul b]
    unfold b
    rw [mul_inv_cancel_right₀ hC]
  obtain ⟨_,_,hη,hv'⟩ := fixed_profiles a e hy
  have cv (g : W) (j : ℤ) : cross ((stokes a Y).u e) (unpack g) j =
      b * unpack (wc (velN Y u) g) j := by
    change cross (fun i => (unpack (vel a e (Y e)) i).re) _ _ = _
    rw [← unpack_cross hv',hv,map_smul,smul_apply,un_sm]
  have ce (g : W) (j : ℤ) : cross ((stokes a Y).η e) (unpack g) j =
      unpack (wc (eta Y u) g) j := (unpack_cross hη g j).symm
  have hc : ((stokes a Y).c e:ℂ) = b := speed_eq a e hy
  have he : lam a Y c u = -Complex.I*(a:ℂ)*b*freqN a c u := by
    unfold lam scale b
    change -Complex.I * ((a*c₀ a:ℝ):ℂ) * C Y e * freqN a c u = _
    push_cast
    ring
  funext j
  let q := q0 a j + dx c e
  have eq : (j:ℝ)+mu a c e = -q := by unfold mu q q0; ring
  change (Complex.I*(a:ℂ)*((j+mu a c e:ℝ):ℂ)*
      (((stokes a Y).c e:ℂ)*unpack h j - unpack v j - cross ((stokes a Y).u e) (unpack h) j -
        cross ((stokes a Y).η e) (unpack v) j),
      Complex.I*(a:ℂ)*((j+mu a c e:ℝ):ℂ)*
      (((stokes a Y).c e:ℂ)*unpack v j - cross ((stokes a Y).u e) (unpack v) j) -
        Complex.I*(Real.tanh (a*(j+mu a c e)):ℂ)*unpack h j) =
    (lam a Y c u * unpack h j,lam a Y c u * unpack v j)
  rw [eq, Complex.ofReal_neg, mul_neg a, Real.tanh_neg, Complex.ofReal_neg,
    cv h, cv v, ce v, hc, he]
  simp only [v,map_smul,un_sm]
  exact algebra (Complex.ofReal_ne_zero.mpr (hq j)) (scaled ha (hq j) hC) (hh j).1 (hh j).2


private theorem detKernel {u v w t : ℂ} (h : u*t-w*v=0) :
    ∃ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ x*u+y*v=0 ∧ x*w+y*t=0 := by
  by_cases hu : u = 0
  · by_cases hw : w = 0
    · exact ⟨1,0,Or.inl one_ne_zero,by simp [hu],by simp [hw]⟩
    · exact ⟨t,-w,Or.inr (neg_ne_zero.mpr hw),by linear_combination h,by ring⟩
  · exact ⟨-v,u,Or.inr hu,by ring,by linear_combination h⟩

theorem eigen_of_det {a : ℝ} {Y : YType} {c : Center} (ha : 0 < a) (hX0 : P4.loc a ∈ Set.Ioo (1:ℝ) (3/2)) (hY : Germ a Y)
    (l : Col a Y c (-1)) (r : Col a Y c (-5)) (z₀ : ℂ) :
    ∀ᶠ p : ℝ × ℂ in 𝓝 ((0:ℝ),z₀),
      determinant l r (p.1,p.2) = 0 →
      Eigen a (stokes a Y) p.1 (mu a c p.1) (lam a Y c (p.1,p.2)) := by
  obtain ⟨hx,hx'⟩ := hX0
  have hfst : Tendsto (fun p : ℝ × ℂ => p.1) (𝓝 ((0:ℝ),z₀)) (𝓝 (0:ℝ)) :=
    continuous_fst.continuousAt.tendsto
  have hlim : Tendsto (fun e : ℝ => P4.loc a + dx c e) (𝓝 0) (𝓝 (P4.loc a)) := by
    have hc : Continuous (fun e : ℝ => P4.loc a + dx c e) := by unfold dx; fun_prop
    simpa [dx] using hc.tendsto 0
  have hcoe : Tendsto (fun e : ℝ => (e:ℂ)) (𝓝 0) (𝓝 (0:ℂ)) := by
    simpa using Complex.continuous_ofReal.tendsto (0:ℝ)
  have hc : ContinuousAt (C Y) 0 :=
    continuousAt_const.add (continuousAt_id.mul hY.1.continuousAt.fst)
  have hc' := hc.eventually_ne (show C Y 0 ≠ 0 by simp [C])
  filter_upwards [l.eqn z₀,r.eqn z₀,hfst.eventually hY.2.2.2,
    hfst.eventually (hcoe.eventually hc'),hfst.eventually (hlim.eventually (Ioo_mem_nhds hx hx'))]
    with p hl hr hy hC hX
  intro hd
  unfold determinant entry at hd
  obtain ⟨x,y,hn,h1,h4⟩ := detKernel hd
  let u : Two := (p.1,p.2)
  apply rawLift ha hy hC _ (x • l.h u + y • r.h u) (x • l.r u + y • r.r u)
  · rcases hn with hn|hn
    · have hx := (hl (-1)).2.2
      have hy := (hr (-1)).2.2
      norm_num at hx hy
      exact ⟨-1,by simpa [un_add,un_sm,u,hx,hy] using hn⟩
    · have hx := (hl (-5)).2.2
      have hy := (hr (-5)).2.2
      norm_num at hx hy
      exact ⟨-5,by simpa [un_add,un_sm,u,hx,hy] using hn⟩
  · intro j
    obtain ⟨l1,l2,l3⟩ := hl j
    obtain ⟨r1,r2,r3⟩ := hr j
    have hres : x * unpack (l.R u) j + y * unpack (r.R u) j = 0 := by
      by_cases h : j = -1 ∨ j = -5
      · rcases h with rfl|rfl
        · exact h1
        · exact h4
      · rw [ite_eq_right h] at l3 r3
        simp [u,l3,r3]
    dsimp only
    simp only [map_add,map_smul,un_add,un_sm,u]
    constructor
    · linear_combination x*l1+y*r1
    · unfold u at hres
      linear_combination hres - x*l2 - y*r2
  · intro j
    have hq := qNonzero hX.1 hX.2 j
    unfold q0
    rw [show P4.loc a - 1 - (j:ℝ) + dx c p.1 = P4.loc a + dx c p.1 - 1 - j by ring]
    exact hq

end HPTBW.Six
