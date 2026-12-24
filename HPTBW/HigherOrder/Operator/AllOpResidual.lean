import HPTBW.HigherOrder.Operator.AllOpDual

/-!
# Identification of the spectral residual

See `speedN` and `identify`.
-/

noncomputable section
open Filter Topology
namespace HPTBW.AllOp
open Paper Five
set_option maxHeartbeats 1200000

def speedN (a : ℝ) (Y : YType) (u : Point) : ℂ := (c₀ a:ℂ) * C Y u.1

private theorem scaled {a : ℝ} {Y : YType} {u : RealPt} (ha : 0 < a)
    (hC : C Y u.1 ≠ 0) (x : ℝ) (j : ℤ) :
    (a:ℂ) * speedN a Y (embed u)^2 * (weight j:ℂ) * K a x Y u j =
      (Real.tanh (a*q x u j):ℂ) := by
  have ht := Complex.ofReal_ne_zero.mpr (tanh_pos ha).ne'
  have hw := Complex.ofReal_ne_zero.mpr (weight_pos j).ne'
  have hac := Complex.ofReal_ne_zero.mpr ha.ne'
  have h₀ : (c₀ a:ℂ)^2 = (Real.tanh a:ℂ)/(a:ℂ) := by
    exact_mod_cast carrier_c₀_sq ha
  rw [speedN,mul_pow,h₀,K,tau]
  change (a:ℂ) * ((Real.tanh a:ℂ)/(a:ℂ)*C Y u.1^2) * (weight j:ℂ) *
    ((C Y u.1^2)⁻¹ * (Real.tanh (a*q x u j):ℂ) / (Real.tanh a:ℂ) / (weight j:ℂ)) = _
  field_simp

private theorem row {a c w q ρ Q U K t h r vh vr er : ℂ}
    (hq : ρ * Q = q) (hu : ρ * U = w-q) (ht : a*c^2*ρ*K = t) :
    (Complex.I*a*(-q)*(c*h - c*r - c*vh - c*er),
     Complex.I*a*(-q)*(c*(c*r) - c*(c*vr)) - Complex.I*(-t)*h) -
       (-Complex.I*a*c*w) • (h,c*r) =
    (Complex.I*a*c*ρ) • (U*h + Q*(r + vh + er), c*(K*h + U*r + Q*vr)) := by
  apply Prod.ext <;> simp only [Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  · linear_combination -Complex.I*a*c*(r+vh+er)*hq - Complex.I*a*c*h*hu
  · linear_combination -Complex.I*a*c^2*vr*hq - Complex.I*a*c^2*r*hu - Complex.I*h*ht

theorem identify {a x : ℝ} {Y : YType} {u : RealPt} {T : WOp2}
    (ha : 0 < a) (hy : SymJet (Y u.1)) (hC : C Y u.1 ≠ 0)
    (he : Eqn a x Y u T) (v : W × W) (j : ℤ) :
    let b := speedN a Y (embed u)
    (linearized a (stokes a Y) u.1 (-(x+u.2.1)) (lift b v) -
      lam a x Y (embed u) • lift b v) j =
    (Complex.I * (a:ℂ) * b * (weight j:ℂ)) • lift b (T v) j := by
  intro b
  let z := ep (embed u)
  have hv : vel a u.1 (Y u.1) = b • velN Y z := by
    change (c₀ a:ℂ) • ((u.1:ℂ) • (phi+(Y u.1).2.2)) =
      ((c₀ a:ℂ)*C Y u.1) • ((C Y u.1)⁻¹ • ((u.1:ℂ) • (phi+(Y u.1).2.2)))
    rw [smul_smul ((c₀ a:ℂ)*C Y u.1),mul_inv_cancel_right₀ hC]
  obtain ⟨_,_,hη,hv'⟩ := fixed_profiles a u.1 hy
  have cv (g : W) : cross ((stokes a Y).u u.1) (unpack g) j =
      b * unpack (wc (velN Y z) g) j := by
    change cross (fun i => (unpack (vel a u.1 (Y u.1)) i).re) _ _ = _
    rw [← unpack_cross hv',hv,map_smul,smul_apply,un_sm]
  have cv' : cross ((stokes a Y).u u.1) (fun k => b * unpack v.2 k) j =
      b * (b * unpack (wc (velN Y z) v.2) j) := by
    have h := cv (b • v.2)
    rw [map_smul,un_sm] at h
    exact (show (fun k => b * unpack v.2 k) = unpack (b • v.2) from
      funext fun k => (un_sm b v.2 k).symm).symm ▸ h
  have ce : cross ((stokes a Y).η u.1) (fun k => b * unpack v.2 k) j =
      b * unpack (wc (eta Y z) v.2) j := by
    have h := (unpack_cross hη (b • v.2) j).symm
    rw [map_smul,un_sm] at h
    rw [show (fun k => b * unpack v.2 k) = unpack (b • v.2) from
      funext fun k => (un_sm b v.2 k).symm]
    exact h
  have hc : ((stokes a Y).c u.1:ℂ) = b := speed_eq a u.1 hy
  have hl : lam a x Y (embed u) = -Complex.I*(a:ℂ)*b*freq a x (embed u) := by
    unfold lam scale b speedN
    push_cast; ring
  have hq : (j:ℝ)+ (-(x+u.2.1)) = -q x u j := by unfold q; ring
  rw [Pi.sub_apply,Pi.smul_apply,hl]
  unfold linearized lift
  dsimp only
  rw [hq,Complex.ofReal_neg,mul_neg a, Real.tanh_neg, Complex.ofReal_neg,
    cv v.1,cv',ce,hc,(he v j).1,(he v j).2]
  have hw := Complex.ofReal_ne_zero.mpr (weight_pos j).ne'
  apply row _ _ (scaled ha hC x j)
  · unfold Q; field_simp
  · unfold U; field_simp

end HPTBW.AllOp
