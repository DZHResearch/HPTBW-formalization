import HPTBW.HigherOrder.Isola.ArcPair
import HPTBW.HigherOrder.Growth.HighOrder

/-! Root exhaustion in a fixed-size window about the moving real center.
A and D are shifts in normalized frequency and unfolded wave number. -/
noncomputable section
namespace HPTBW.Arc
open Filter Topology Set Island Morse AllOp Paper
open scoped ComplexConjugate
set_option maxHeartbeats 1400000

def fibre (a x : ℝ) (S : Physical.Family) (A D : ℝ → ℝ) (e t : ℝ) (z : ℂ) :=
  let μ := zoneMu (-(x+(t+D e)))
  let lam' := frequency a x (S.c e) (z+A e)
  Physical.Eigen a (S.c e) (S.η e) (S.u e) μ lam'

def matrix (a x : ℝ) (S : Physical.Family) (A D : ℝ → ℝ) (e t : ℝ) (z : ℂ) :=
  let μ := zoneMu (-(x+(t+D e)))
  let lam' := frequency a x (S.c e) (z+A e)
  Physical.MatrixEigen a (S.c e) (S.η e) (S.u e) μ lam'

def Window (a x : ℝ) (S : Physical.Family) (A D lo hi : ℝ → ℝ)
    (u v : Plane → ℂ) (r δ e : ℝ) : Prop :=
  0 < S.c e ∧ -δ < lo e ∧ lo e ≤ hi e ∧ hi e < δ ∧
  ContinuousOn (fun t => u (e,t)) (Icc (-δ) δ) ∧
  ContinuousOn (fun t => v (e,t)) (Icc (-δ) δ) ∧
  ∀ t ∈ Icc (-δ) δ, Zone (zoneMu (-(x+(t+D e)))) ∧
    ‖u (e,t)‖ < r ∧ ‖v (e,t)‖ < r ∧ Pair (lo e) (hi e) t (u (e,t)) (v (e,t)) ∧
    ∀ z : ℂ, ‖z‖ < r →
      (fibre a x S A D e t z ↔ z = u (e,t) ∨ z = v (e,t)) ∧
      (matrix a x S A D e t z ↔ z = u (e,t) ∨ z = v (e,t))

def Matches (a x : ℝ) (S : Physical.Family) (A D : ℝ → ℝ) (f : X → ℂ) : Prop :=
  ∀ᶠ t in 𝓝 (0:Z),
    (fibre a x S A D t.2.1 t.2.2 t.1 ↔ f (lift t) = 0) ∧
    (matrix a x S A D t.2.1 t.2.2 t.1 ↔ f (lift t) = 0)

theorem windows {a x L : ℝ} {S : Physical.Family} {A D b : ℝ → ℝ} {f : X → ℂ}
    (j : Chart f b L) (ha : 0 < a) (hs : Physical.Stokes a S) (h : Matches a x S A D f) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ e in 𝓝 (0:ℝ),
      Window a x S A D j.interval.lo j.interval.hi j.u j.v r δ e := by
  obtain ⟨ε,hε,hE⟩ := Metric.mem_nhds_iff.mp (h.and j.all)
  have hc : 0 < S.c 0 := hs.1.symm ▸ carrier_c₀_pos ha
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hε)] with r hr hr'
  have hg := j.pair.and ((j.up.eventually (Metric.ball_mem_nhds _ hr)).and
    (j.dn.eventually (Metric.ball_mem_nhds _ hr)))
  obtain ⟨η,hη,hG⟩ := Metric.mem_nhds_iff.mp hg
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (lt_min hε hη))] with δ hδ hδ'
  change 0 < δ at hδ
  obtain ⟨hδ₁,hδ₂⟩ := lt_min_iff.mp hδ'
  filter_upwards [j.interval.left.eventually (lt_mem_nhds (neg_neg_of_pos hδ)),
    j.interval.right.eventually (gt_mem_nhds hδ),j.interval.open_iff,
    hs.2.1.eventually (lt_mem_nhds hc),Metric.ball_mem_nhds (0:ℝ) hδ] with e h1 h2 h3 h4 he
  rw [Metric.mem_ball,dist_zero_right] at he
  have hpt (t : ℝ) (ht : t ∈ Icc (-δ) δ) : ‖(e,t)‖ ≤ δ := by
    rw [Prod.norm_def,Real.norm_eq_abs t]
    exact max_le he.le (abs_le.mpr ht)
  have get (t : ℝ) (ht : t ∈ Icc (-δ) δ) :=
    hG (show (e,t) ∈ Metric.ball (0:Plane) η from
      by rw [Metric.mem_ball,dist_zero_right]; exact (hpt t ht).trans_lt hδ₂)
  refine ⟨h4,h1,h3.1,h2,?_,?_,?_⟩
  · intro t ht
    exact ((get t ht).1.1.comp (f := fun t => (e,t)) (by fun_prop)).continuousWithinAt
  · intro t ht
    exact ((get t ht).1.2.1.comp (f := fun t => (e,t)) (by fun_prop)).continuousWithinAt
  intro t ht
  obtain ⟨⟨_,_,pair⟩,hu,hv⟩ := get t ht
  rw [dist_zero_right] at hu hv
  refine ⟨in_zone _,hu,hv,pair,?_⟩
  intro z hz
  obtain ⟨⟨hm,hn⟩,hh⟩ := hE (show (z,e,t) ∈ Metric.ball (0:Z) ε by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
    exact max_lt (hz.trans hr') ((hpt t ht).trans_lt hδ₁))
  exact ⟨hm.trans hh,hn.trans hh⟩

end HPTBW.Arc
