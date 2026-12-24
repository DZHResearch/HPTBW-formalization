import HPTBW.Analyticity.ThirdCollision.A3Lift

/-! Keep the same Fourier witness in the physical equations. The integer
used at the collision stays fixed even at a Brillouin zone seam. -/
noncomputable section
namespace HPTBW.A3
open Paper Filter Topology
set_option maxHeartbeats 900000

def index (x : ℝ) : ℤ := -⌊-x+1/2⌋
def floquet (x : ℝ) (y : ℂ → ℂ) (e : ℝ) := -(x + (y e).re) + index x
def modes (x : ℝ) (v : W × W) : Paper.Vector := fun j => coeffs v (j + index x)

theorem collision (a x : ℝ) (ha : 0 < a) (hx : 0 < x)
    (hr : wave a x + wave a (x+3) = 3) :
    let μ := -x + index x
    let n : ℤ := -3-index x
    let m : ℤ := -index x
    Zone μ ∧ m-n = 3 ∧ (n:ℝ)+μ = -(x+3) ∧ (m:ℝ)+μ = -x ∧
    freq a x ≠ 0 ∧ freq a x = -Complex.I * Ω a 1 (n+μ) ∧
      freq a x = -Complex.I * Ω a (-1) (m+μ) := by
  intro μ n m
  have hn : (n:ℝ)+μ = -(x+3) := by unfold n μ; push_cast; ring
  have hm : (m:ℝ)+μ = -x := by unfold m μ; push_cast; ring
  refine ⟨by simpa [μ,index,AllOp.zoneMu,sub_eq_add_neg] using AllOp.in_zone (-x),
    by unfold n m; omega,hn,hm,freq_ne ha hx,?_,?_⟩
  · unfold freq Ω
    rw [hn,omega_neg ha (by linarith : 0 < x+3),show wave a (x+3) = 3-wave a x by linarith]
    unfold scale
    push_cast
    ring
  · unfold freq Ω
    rw [hm,omega_neg ha hx]
    unfold scale
    push_cast
    ring

-- Witness-preserving version of AllOpPhysical.shift.
private theorem H1_shift {v : Paper.Vector} (hv : H1 v) (k : ℤ) :
    H1 (fun j => v (j+k)) := by
  have h : Summable (fun j : ℤ => (1 + ((j+k:ℤ):ℝ)^2) *
      (‖(v (j+k)).1‖^2 + ‖(v (j+k)).2‖^2)) := (Equiv.addRight k).summable_iff.mpr hv
  apply Summable.of_nonneg_of_le (fun j => by positivity) _ (h.mul_left (2+2*(k:ℝ)^2))
  intro j
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  push_cast
  nlinarith [sq_nonneg ((j:ℝ)+2*k),sq_nonneg (((j:ℝ)+k)*k)]

private theorem cross_shift (a : Profile) (g : ℤ → ℂ) (j k : ℤ) :
    cross a (fun i => g (i+k)) j = cross a g (j+k) := by
  unfold cross
  conv_rhs => rw [← (Equiv.addRight k).tsum_eq]
  apply tsum_congr
  intro i
  change _ = (a (j+k-(i+k)):ℂ) * g (i+k)
  rw [show j+k-(i+k) = j-i by omega]

private theorem shift_vec {a e μ : ℝ} {S : Stokes} {z : ℂ} {v : Paper.Vector}
    (he : linearized a S e μ v = z • v) (k : ℤ) :
    linearized a S e (μ+k) (fun j => v (j+k)) = z • (fun j => v (j+k)) := by
  funext j
  have h' := congrFun he (j+k)
  simp only [linearized,Pi.smul_apply,Int.cast_add] at h' ⊢
  rw [show (j:ℝ)+(μ+k) = j+k+μ by ring,
    cross_shift (S.u e) (fun i => (v i).1) j k,
    cross_shift (S.η e) (fun i => (v i).2) j k,
    cross_shift (S.u e) (fun i => (v i).2) j k]
  exact h'

open Physical in
def Solves (a : ℝ) (S : Family) (e μ : ℝ) (z : ℂ) (v : Paper.Vector) : Prop :=
  ∃ h r P Q : Fn, pair h r = v ∧ Domain h ∧ Domain r ∧ (h ≠ 0 ∨ r ≠ 0) ∧
    Tangent a (S.c e) (S.η e) (S.u e) μ h r P Q ∧
    Bloch a μ P (z • emb h) ∧ Bloch a μ Q (z • emb r)

open Physical in
theorem physical {a e x μ : ℝ} {S : Family} {A : Paper.Stokes} {z : ℂ} {v : W × W}
    (ha : 0 < a) (hm : Match S A e) (hn : (coeffs v (-3)).1 = 1)
    (he : linearized a A e μ (coeffs v) = z • coeffs v) :
    Solves a S e (μ+index x) z (modes x v) ∧
    Physical.Eigen a (S.c e) (S.η e) (S.u e) (AllOp.zoneMu (μ+index x)) z := by
  have hv : H1 (modes x v) := H1_shift (unpack_H1 v.1 v.2) (index x)
  have hne : modes x v ≠ 0 := by
    intro h
    have hh := congrArg Prod.fst (congrFun h (-3-index x))
    simp [modes,hn] at hh
  have hs : linearized a A e (μ+index x) (modes x v) = z • modes x v := shift_vec he _
  refine ⟨?_,(spectrum_iff ha hm _ _).mpr ((AllOp.zone_iff _).mp ⟨_,hv,hne,hs⟩)⟩
  obtain ⟨h,r,hr⟩ := pair_surj _ hv
  rw [← hr] at hv hne hs
  obtain ⟨hh,hd⟩ := (pair_H1 _ _).mp hv
  obtain ⟨hp,hq⟩ := (pair_iff a ha A _ _ _ _ _ hm.2.1 hm.2.2 h r hh hd).mpr hs
  unfold Solves
  rw [hm.1]
  exact ⟨h,r,_,_,hr,hh,hd,(pair_ne _ _).mp hne,tangent_flux _ _ _ _ _ _ _,hp,
    (bloch_sub_iff ha _ _ _ _ (shifted_deriv ha _ hh)).mpr hq⟩

end HPTBW.A3
