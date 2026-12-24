import HPTBW.HigherOrder.Operator.AllOp

/-! Reindex the physical Bloch exponent into the half-open Brillouin zone
even if the detuning crosses its boundary. Transfer the same two columns
to every physical Stokes family. -/
noncomputable section
open Filter Topology
namespace HPTBW.AllOp
open Paper Five
set_option maxHeartbeats 500000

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

private theorem shift {a e μ : ℝ} {S : Stokes} {z : ℂ} (h : Eigen a S e μ z) (k : ℤ) :
    Eigen a S e (μ+k) z := by
  obtain ⟨v,hv,hn,he⟩ := h
  refine ⟨fun j => v (j+k),H1_shift hv k,?_,?_⟩
  · intro hh
    apply hn
    funext j
    simpa using congrFun hh (j-k)
  funext j
  have h' := congrFun he (j+k)
  simp only [linearized,Pi.smul_apply,Int.cast_add] at h' ⊢
  rw [show (j:ℝ)+(μ+k) = j+k+μ by ring,
    cross_shift (S.u e) (fun i => (v i).1) j k,
    cross_shift (S.η e) (fun i => (v i).2) j k,
    cross_shift (S.u e) (fun i => (v i).2) j k]
  exact h'

theorem shift_iff {a e : ℝ} {S : Stokes} {z : ℂ} (μ : ℝ) (k : ℤ) :
    Eigen a S e μ z ↔ Eigen a S e (μ+k) z := by
  refine ⟨fun h => shift h k,fun h => ?_⟩
  simpa using shift h (-k)

def zoneMu (μ : ℝ) : ℝ := μ - ⌊μ + 1/2⌋

theorem in_zone (μ : ℝ) : Zone (zoneMu μ) := by
  unfold Zone zoneMu
  constructor <;> linarith [Int.floor_le (μ+1/2),Int.lt_floor_add_one (μ+1/2)]

theorem zone_iff {a e : ℝ} {S : Stokes} {z : ℂ} (μ : ℝ) :
    Eigen a S e μ z ↔ Eigen a S e (zoneMu μ) z := by
  simpa [zoneMu,sub_eq_add_neg] using shift_iff (a := a) (e := e) (S := S) (z := z)
    μ (-⌊μ + 1/2⌋)

theorem germMatches {a : ℝ} {Y : YType} {S : Physical.Family} (ha : 0 < a)
    (hY : Germ a Y) (hS : Physical.Stokes a S) :
    ∀ᶠ e in 𝓝 (0:ℝ), Physical.Match S (stokes a Y) e := by
  obtain ⟨A,hA,hm⟩ := (Physical.branch_equivalence ha S).mp hS
  filter_upwards [hm,eventually_nhdsWithin_iff.mp (local_unique ha hA (hY.branch ha))] with e hm h
  by_cases hz : e = 0
  · subst e
    obtain ⟨hc,hη,hu⟩ := Physical.flat hS
    simp only [Physical.Match,hc,hη,hu,stokes,pr,vel,speed,Data.flow,Data.surface,un_sm]
    simp [Physical.cf_eq]
  · obtain ⟨hη,hu,hc⟩ := h hz
    simpa only [Physical.Match,hη,hu,hc] using hm

theorem physical_reduction {a : ℝ} {p : ℕ} (ha : 0 < a) (hp : 1 < (p:ℝ)) :
    let x := General.loc p a
    (∃ S, Physical.Stokes a S) ∧ ∃ Y : YType, Germ a Y ∧
    ∃ l : Col p a x Y 0, ∃ r : Col p a x Y (-(p:ℤ)),
      ∀ S, Physical.Stokes a S →
      ∀ᶠ u : RealPt in 𝓝 0,
        let μ := zoneMu (-(x+u.2.1))
        let z := lam a x Y (embed u)
        Zone μ ∧
        (determinant l r (embed u) = 0 ↔ Physical.Eigen a (S.c u.1) (S.η u.1) (S.u u.1) μ z) ∧
        (determinant l r (embed u) = 0 ↔ Physical.MatrixEigen a (S.c u.1) (S.η u.1) (S.u u.1) μ z) := by
  intro x
  obtain ⟨hx,hr⟩ := General.loc_spec hp ha
  obtain ⟨Y,hY⟩ := symmetric_germ ha
  change Germ a Y at hY
  obtain ⟨l,r,h⟩ := reduction ha hx hp hr hY
  refine ⟨⟨Physical.decode (stokes a Y),(Physical.stokes_iff ha _).mpr
    (Physical.from_fourier ha (hY.branch ha))⟩,Y,hY,l,r,?_⟩
  intro S hS
  have hf : Tendsto (fun u : RealPt => u.1) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt.tendsto
  filter_upwards [h,hf.eventually (germMatches ha hY hS),hf.eventually hS.2.2.2.2] with u hu hm hw
  have he := hu.trans (zone_iff _)
  exact ⟨in_zone _,he.trans (Physical.spectrum_iff ha hm _ _).symm,
    he.trans (Physical.matrix_iff ha hm hw.1 hw.2.2.1 _ _).symm⟩

end HPTBW.AllOp


