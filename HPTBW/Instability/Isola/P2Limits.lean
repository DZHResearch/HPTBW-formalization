import HPTBW.Instability.Isola.P2Geometry

/-!
# Limiting endpoints and peak growth

See `edge_limit` and `peak`.
-/
noncomputable section
open Filter Topology Set
namespace HPTBW.Island.Shape
variable {ν L D B C : ℝ} {h d : Field2} (s : Shape ν L D B C h d)
include s

theorem zeros (t : ℝ) (ht : d (0,t) = 0) : t = ν-L ∨ t = ν+L := by
  rw [s.d0] at ht
  have he := sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (pow_ne_zero 2 s.width.ne'))
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show ((t-ν)/L)^2 = (1:ℝ)^2 by simpa using he.symm) with h|h
  · right; linarith [(div_eq_iff s.len.ne').mp h]
  · left; linarith [(div_eq_iff s.len.ne').mp h]

theorem edge_limit {a : ℝ → ℝ} {u v w : ℝ}
    (hz : ∀ t ∈ Icc u v, d (0,t) = 0 → t = w)
    (ha : ∀ᶠ e in 𝓝 (0:ℝ), a e ∈ Icc u v ∧ d (e,a e) = 0) :
    Tendsto a (𝓝[≠] 0) (𝓝 w) := by
  apply Tendsto.mono_left _ nhdsWithin_le_nhds
  refine Metric.tendsto_nhds.mpr ?_
  intro η hη
  have ht := tube (a := u) (b := v) (P := fun p => d p = 0 → dist p.2 w < η) (by
    intro t hmem
    by_cases h0 : d (0,t) = 0
    · have hc : ContinuousAt (fun p : Plane => dist p.2 w) (0,t) := by fun_prop
      filter_upwards [hc.eventually (gt_mem_nhds (by simpa [hz t hmem h0] using hη))] with p hp _
      exact hp
    filter_upwards [(s.ad t).continuousAt.eventually (eventually_ne_nhds h0)] with p hp he
    exact (hp he).elim)
  filter_upwards [ha,ht] with e he ht'
  exact ht' (a e) he.1 he.2

theorem peak (g η : ℝ) (hη : 0 < η) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ t ∈ Icc (ν-2*L) (ν+2*L), d (e,ν) ≤ d (e,t) →
      |g * Real.sqrt (d (e,t)) - g*C| < η ∧ |t-ν| < η := by
  apply tube (P := fun p => d (p.1,ν) ≤ d p →
    |g * Real.sqrt (d p) - g*C| < η ∧ |p.2-ν| < η)
  intro t _
  have hc : d (0,ν) = C^2 := by simp [s.d0]
  by_cases ht : t = ν
  · subst t
    have h1 : ContinuousAt (fun p : Plane => |g * Real.sqrt (d p) - g*C|) (0,ν) :=
      (((s.ad ν).continuousAt.sqrt.const_mul g).sub continuousAt_const).abs
    have h2 : ContinuousAt (fun p : Plane => |p.2-ν|) (0,ν) := by fun_prop
    filter_upwards [h1.eventually (gt_mem_nhds (by simpa [hc,Real.sqrt_sq s.width.le] using hη)),
      h2.eventually (gt_mem_nhds (by simpa using hη))] with p hp hq _
    exact ⟨hp,hq⟩
  have hs : d (0,t) < d (0,ν) := by
    rw [hc,s.d0]
    have hp := sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr ht) s.len.ne')
    nlinarith [mul_pos (sq_pos_of_pos s.width) hp]
  have hn : ContinuousAt (fun p : Plane => d (p.1,ν)) (0,t) :=
    (s.ad ν).continuousAt.comp (f := fun p : Plane => (p.1,ν)) (by fun_prop)
  obtain ⟨b,hb,hb'⟩ := exists_between hs
  filter_upwards [(s.ad t).continuousAt.eventually (gt_mem_nhds hb),
    hn.eventually (lt_mem_nhds hb')] with p hp hq hk
  exact ((hp.trans hq).not_ge hk).elim

end HPTBW.Island.Shape
