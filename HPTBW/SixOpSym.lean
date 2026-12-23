import HPTBW.FiveWaveJet
import HPTBW.SixBase
import Mathlib.Tactic.LinearCombination

/-! The residual is complex symmetric, by bilinear pairing without conjugation.
Both inputs are in the exponentially weighted Wiener space. -/
noncomputable section
open Filter Topology
namespace HPTBW.Six
open Paper
open Five (jet jet_congr_real unpack_an eta velN)

private def defect (a g h : W) (j : ℤ) :=
  unpack (wc a g) j * unpack h j - unpack (wc a h) j * unpack g j

private theorem defect_sum {a : W} (ha : reflectW a = a) (g h : W) :
    HasSum (defect a g h) 0 := by
  have hs (v : W) : Summable (fun j => ‖unpack v j‖) := by simpa using unpack_summable v 0
  let b (j k : ℤ) := unpack a (j-k) * unpack g k * unpack h j
  have hb : Summable (Function.uncurry b) := by
    have hm := Summable.mul_of_nonneg (hs h) (hs g) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    apply (hm.mul_left (∑' i, ‖unpack a i‖)).of_norm_bounded
    rintro ⟨j,k⟩
    simp only [Function.uncurry,b,norm_mul]
    rw [mul_assoc,mul_comm ‖unpack g k‖]
    exact mul_le_mul_of_nonneg_right ((hs a).le_tsum (j-k) (fun _ _ => norm_nonneg _)) (by positivity)
  have h1 (j) : unpack (wc a g) j * unpack h j = ∑' k, b j k := by
    rw [unpack_wc,← tsum_mul_right]
  have h2 (k) : unpack (wc a h) k * unpack g k = ∑' j, b j k := by
    rw [unpack_wc,← tsum_mul_right]
    apply tsum_congr
    intro j
    rw [show k-j = -(j-k) by omega,← unpack_reflectW,ha]
    unfold b
    ring
  have hc : HasSum (fun j => ∑' k, b j k) (∑' j, ∑' k, b j k) := hb.prod.hasSum
  have hd : HasSum (fun k => ∑' j, b j k) (∑' j, ∑' k, b j k) := by
    rw [← hb.tsum_comm]
    exact hb.prod_symm.prod.hasSum
  unfold defect
  simpa only [h1,h2,sub_self] using hc.sub hd

theorem transpose {a Y c} (_ha : 0 < a) (hY : Paper.Germ a Y)
    (l : Col a Y c (-1)) (r : Col a Y c (-5)) (n : ℕ) (z : ℂ) :
    jet n (entry l (-5)) z = jet n (entry r (-1)) z := by
  apply jet_congr_real n (unpack_an _ (l.aR z)) (unpack_an _ (r.aR z))
  have hT : Tendsto (fun e : ℝ => (e,z)) (𝓝 0) (𝓝 ((0:ℝ),z)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hT.eventually (l.eqn z),hT.eventually (r.eqn z),hY.2.2.2] with e hl hr hy
  let u : Two := (e,z)
  have hη : reflectW (eta Y u) = eta Y u := by
    simp only [eta,u,map_add,map_smul,reflectW_phi,hy.2.1]
  have hv : reflectW (velN Y u) = velN Y u := by
    simp only [velN,u,map_add,map_smul,reflectW_phi,hy.2.2.1]
  let f (j : ℤ) := unpack (l.R u) j * unpack (r.h u) j
  let g (j : ℤ) := unpack (r.R u) j * unpack (l.h u) j
  have h0 : HasSum (fun j => f j - g j) 0 := by
    have he (j : ℤ) : f j - g j =
        defect (velN Y u) (l.r u) (r.h u) j + defect (velN Y u) (l.h u) (r.r u) j +
        defect (eta Y u) (l.r u) (r.r u) j := by
      obtain ⟨l1,l2,_⟩ := hl j
      obtain ⟨r1,r2,_⟩ := hr j
      unfold f g defect u
      linear_combination unpack (r.h (e,z)) j*l2 - unpack (l.h (e,z)) j*r2 -
        unpack (r.r (e,z)) j*l1 + unpack (l.r (e,z)) j*r1
    simpa only [he,zero_add] using
      ((defect_sum hv (l.r u) (r.h u)).add (defect_sum hv (l.h u) (r.r u))).add
        (defect_sum hη (l.r u) (r.r u))
  have hf : HasSum f (f (-5)) := by
    apply hasSum_single
    intro j hj
    by_cases hj' : j = -1
    · have he := (hr j).2.2
      simp [hj'] at he
      simp [f,u,hj',he]
    · have he := (hl j).2.2
      simp [hj',hj] at he
      simp [f,u,he]
  have hg : HasSum g (g (-1)) := by
    apply hasSum_single
    intro j hj
    by_cases hj' : j = -5
    · have he := (hl j).2.2
      simp [hj'] at he
      simp [g,u,hj',he]
    · have he := (hr j).2.2
      simp [hj',hj] at he
      simp [g,u,he]
  have eq := sub_eq_zero.mp ((hf.sub hg).unique h0)
  have h1 := (hl (-1)).2.2
  have h4 := (hr (-5)).2.2
  norm_num at h1 h4
  simpa [entry,f,g,u,h1,h4] using eq

end HPTBW.Six
