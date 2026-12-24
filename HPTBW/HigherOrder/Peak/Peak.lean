import HPTBW.Instability.Isola.P2Geometry
import HPTBW.HigherOrder.Resonance.GeneralFinite

/-! A compact-window maximum theorem. The sign convention here is D = -M
times a positive analytic factor. Real.sqrt truncates negative values to zero.
The remainder terms U,V,H are allowed to depend on both coordinates. -/
noncomputable section
namespace HPTBW.Peak
open Filter Topology Set Island

def disc (b : ℝ → ℝ) (U V H : Field2) (p : Plane) :=
  b p.1 ^ 2 * U p + b p.1 * p.2 * V p - p.2 ^ 2 * H p

def cap (U V H : Field2) (p : Plane) := U p + V p ^ 2 / (4 * H p)

theorem upper {b : ℝ → ℝ} {U V H : Field2} {p : Plane} (hh : 0 < H p) :
    disc b U V H p ≤ b p.1 ^ 2 * cap U V H p := by
  unfold disc cap
  have he : b p.1 ^ 2 * (U p + V p ^ 2 / (4 * H p)) -
      (b p.1 ^ 2 * U p + b p.1 * p.2 * V p - p.2 ^ 2 * H p) =
      (b p.1 * V p - 2 * p.2 * H p)^2 / (4 * H p) := by field_simp; ring
  exact sub_nonneg.mp (he.symm ▸ (by positivity : 0 ≤
    (b p.1 * V p - 2 * p.2 * H p)^2 / (4 * H p)))

variable {b : ℝ → ℝ} {U V H : Field2} {d : ℝ}

/-- The hypotheses concern only the normal form. In particular no maximizing
point or asymptotic growth estimate is assumed. -/
structure Form (b : ℝ → ℝ) (U V H : Field2) (d : ℝ) : Prop where
  width : 0 < d
  zero : b 0 = 0
  continuous : ContinuousAt b 0
  u : ∀ t ∈ Icc (-d) d, ContinuousAt U (0,t)
  v : ∀ t ∈ Icc (-d) d, ContinuousAt V (0,t)
  h : ∀ t ∈ Icc (-d) d, ContinuousAt H (0,t)
  positive : ∀ t ∈ Icc (-d) d, 0 < H (0,t)
  central : 0 < U (0,0)
  cross : V (0,0) = 0
  slice : ∀ᶠ e in 𝓝 (0:ℝ), ContinuousOn (fun t => disc b U V H (e,t)) (Icc (-d) d)

namespace Form
variable (s : Form b U V H d)
include s

theorem inside : (0:ℝ) ∈ Icc (-d) d := ⟨neg_nonpos.mpr s.width.le,s.width.le⟩

theorem continuous_disc {t : ℝ} (ht : t ∈ Icc (-d) d) :
    ContinuousAt (disc b U V H) (0,t) := by
  have hc : ContinuousAt (fun p : Plane => b p.1) (0,t) := s.continuous.comp (f := fun p : Plane => p.1) continuousAt_fst
  exact (((hc.pow 2).mul (s.u t ht)).add ((hc.mul continuousAt_snd).mul (s.v t ht))).sub
    ((continuousAt_snd.pow 2).mul (s.h t ht))

theorem peak_exists :
    ∃ y : ℝ → ℝ, ∀ᶠ e in 𝓝 (0:ℝ), IsMaxOn (fun t => disc b U V H (e,t)) (Icc (-d) d) (y e) ∧
      y e ∈ Icc (-d) d := by
  classical
  let P := fun e t => IsMaxOn (fun u => disc b U V H (e,u)) (Icc (-d) d) t ∧ t ∈ Icc (-d) d
  refine ⟨fun e => if h : ∃ t, P e t then h.choose else 0,?_⟩
  filter_upwards [s.slice] with e he
  obtain ⟨y,hy,h⟩ := isCompact_Icc.exists_isMaxOn ⟨0,s.inside⟩ he
  have hh : ∃ t, P e t := ⟨y,h,hy⟩
  rw [dite_eq_left hh]
  exact hh.choose_spec

theorem peak_location {y : ℝ → ℝ}
    (hy : ∀ᶠ e in 𝓝 (0:ℝ), IsMaxOn (fun t => disc b U V H (e,t)) (Icc (-d) d) (y e) ∧
      y e ∈ Icc (-d) d) : Tendsto y (𝓝 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  have ht := tube (a := -d) (b := d)
      (P := fun p => 0 ≤ disc b U V H p → dist p.2 0 < η) (by
    intro t ht
    by_cases h : t = 0
    · subst t
      filter_upwards [continuousAt_snd.eventually (Metric.ball_mem_nhds (0:ℝ) hη :
        Metric.ball 0 η ∈ 𝓝 ((0,(0:ℝ)) : Plane).2)] with p hp _
      exact hp
    have hn : disc b U V H (0,t) < 0 := by
      simp [disc,s.zero,mul_pos (sq_pos_of_ne_zero h) (s.positive t ht)]
    filter_upwards [(s.continuous_disc ht).eventually (gt_mem_nhds hn)] with p hp hp'
    exact (hp.not_ge hp').elim)
  have hu : Tendsto (fun e => U (e,0)) (𝓝 0) (𝓝 (U (0,0))) :=
    (s.u 0 s.inside).tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
  filter_upwards [hy,ht,hu.eventually (lt_mem_nhds s.central)] with e he hh hp
  apply hh (y e) he.2
  refine le_trans ?_ (he.1 s.inside)
  simpa [disc] using mul_nonneg (sq_nonneg (b e)) hp.le

theorem maximum :
    ∃ (y C : ℝ → ℝ), Tendsto y (𝓝 0) (𝓝 0) ∧
      Tendsto C (𝓝 0) (𝓝 (Real.sqrt (U (0,0)))) ∧
      ∀ᶠ e in 𝓝 (0:ℝ), y e ∈ Icc (-d) d ∧
        IsGreatest ((fun t => Real.sqrt (disc b U V H (e,t))) '' Icc (-d) d) (|b e| * C e) := by
  obtain ⟨y,hy⟩ := s.peak_exists
  have hl := s.peak_location hy
  let D := fun e => disc b U V H (e,y e)
  let C := fun e => if b e = 0 then U (e,0) else D e / (b e)^2
  have h0 := s.positive 0 s.inside
  have hcap : ContinuousAt (cap U V H) (0,0) :=
    (s.u 0 s.inside).add (((s.v 0 s.inside).pow 2).div
      (continuousAt_const.mul (s.h 0 s.inside)) (by positivity))
  have hxy : Tendsto (fun e => (e,y e)) (𝓝 0) (𝓝 (0,0)) := tendsto_id.prodMk_nhds hl
  have hU : Tendsto (fun e => U (e,0)) (𝓝 0) (𝓝 (U (0,0))) :=
    (s.u 0 s.inside).tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
  have hV : Tendsto (fun e => cap U V H (e,y e)) (𝓝 0) (𝓝 (U (0,0))) := by
    simpa only [Function.comp_def,cap,s.cross,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero]
      using hcap.tendsto.comp hxy
  have hb : ∀ᶠ e in 𝓝 (0:ℝ), U (e,0) ≤ C e ∧ C e ≤ max (U (e,0)) (cap U V H (e,y e)) ∧
      D e = (b e)^2 * C e := by
    filter_upwards [hy,hxy.eventually ((s.h 0 s.inside).eventually (lt_mem_nhds h0))] with e he hh
    have lo : (b e)^2 * U (e,0) ≤ D e := by simpa [disc,D] using he.1 s.inside
    have hi : D e ≤ (b e)^2 * cap U V H (e,y e) := upper hh
    by_cases h : b e = 0
    · rw [h] at lo hi
      simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul] at lo hi
      simp [C,h,le_antisymm hi lo]
    · have hp := sq_pos_of_ne_zero h
      rw [show C e = D e / (b e)^2 by simp [C,h]]
      exact ⟨(le_div_iff₀ hp).mpr (by rwa [mul_comm]),
        le_max_of_le_right ((div_le_iff₀ hp).mpr (by rwa [mul_comm])),
        (mul_div_cancel₀ _ hp.ne').symm⟩
  have hC : Tendsto C (𝓝 0) (𝓝 (U (0,0))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hU (by simpa using hU.max hV :
      Tendsto (fun e => max (U (e,0)) (cap U V H (e,y e))) _ _)
      (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2.1)
  refine ⟨y,fun e => Real.sqrt (C e),hl,hC.sqrt,?_⟩
  filter_upwards [hy,hb] with e h k
  have he : Real.sqrt (disc b U V H (e,y e)) = |b e| * Real.sqrt (C e) := by
    change Real.sqrt (D e) = _
    rw [k.2.2,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  refine ⟨h.2,⟨y e,h.2,he⟩,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  rw [← he]
  exact Real.sqrt_le_sqrt (h.1 ht)

end Form
end HPTBW.Peak
