import HPTBW.Instability.Quintic.FiveBeta

/-! Identify the physical centred coupling at every nearby depth, including
the simple cubic zero. No depth uniformity is used in this identification. -/
noncomputable section
namespace HPTBW.Five
open Filter Topology Paper Raw
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

private theorem limit3 {f : Two → ℂ} {b : ℂ}
    (hf : AnalyticAt ℂ f (0,0))
    (hz : ∀ z, ∀ k < 3, jet k f z = 0) (he : jet 3 f 0 = b) :
    Tendsto (fun e : ℝ => f (e,0) / (e:ℂ)^3) (𝓝[≠] 0) (𝓝 b) := by
  have ht : Tendsto (fun e : ℝ => (e:ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun e : ℝ => ((e:ℂ), (0:ℂ))) (𝓝[≠] 0) (𝓝 ((0,0):Two)) :=
    ht.prodMk_nhds tendsto_const_nhds
  rw [← he,jet]
  apply ((tail_analytic 3 hf).continuousAt.tendsto.comp hu).congr'
  filter_upwards [eventually_mem_nhdsWithin] with e he
  have hn := Complex.ofReal_ne_zero.mpr (show e ≠ 0 from he)
  rw [jet_factor hz ((e:ℂ),0),smul_eq_mul,eq_div_iff (pow_ne_zero _ hn)]
  exact mul_comm _ _

theorem cubic_limits {a : ℝ} {Y : YType} (ha : 0 < a) (hx : 1/2 < P3.loc a)
    (hY : Germ a Y) (l : Col a Y (tuned a) (-1)) (r : Col a Y (tuned a) (-4)) :
    Tendsto (fun e : ℝ => entry l (-1) (e,0) / (e:ℂ)^3) (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun e : ℝ => entry r (-4) (e,0) / (e:ℂ)^3) (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun e : ℝ => entry l (-4) (e,0) / (e:ℂ)^3) (𝓝[≠] 0) (𝓝 (P3.b3 a:ℂ)) := by
  have L (z : ℂ) (n : ℕ) (hn : n ≤ 3) : jet n (entry l (-1)) z = 0 := by
    obtain ⟨w,hw⟩ := rows_of ha hx hY l z
    unfold tuned at w
    rw [← hw]
    interval_cases n
    · exact eqc0L0i0 ha hx w
    · exact (w.vanish ha hx 1 (by decide) (-1) (by unfold Rows.away; decide) (by decide)).2.2
    · rw [eqc0L2i0 ha hx w,(second ha).1,Complex.ofReal_zero]
    · exact (w.vanish ha hx 3 (by decide) (-1) (by unfold Rows.away; decide) (by decide)).2.2
  have R (z : ℂ) (n : ℕ) (hn : n ≤ 3) : jet n (entry r (-4)) z = 0 := by
    obtain ⟨w,hw⟩ := rows_of ha hx hY r z
    unfold tuned at w
    rw [← hw]
    interval_cases n
    · exact eqc3L0i3 ha hx w
    · exact (w.vanish ha hx 1 (by decide) (-4) (by unfold Rows.away; decide) (by decide)).2.2
    · rw [eqc3L2i3 ha hx w,(second ha).2,Complex.ofReal_zero]
    · exact (w.vanish ha hx 3 (by decide) (-4) (by unfold Rows.away; decide) (by decide)).2.2
  refine ⟨limit3 (unpack_an (-1) (l.aR 0)) (fun z k hk => L z k hk.le) (L 0 3 le_rfl),
    limit3 (unpack_an (-4) (r.aR 0)) (fun z k hk => R z k hk.le) (R 0 3 le_rfl),
    limit3 (unpack_an (-4) (l.aR 0)) ?_ (offdiag ha hx hY l 0).1⟩
  intro z k hk
  obtain ⟨w,hw⟩ := rows_of ha hx hY l z
  exact (hw k (-4)).symm.trans (w.vanish ha hx k (by omega) (-4)
    (Or.inl (by norm_num; omega)) (by omega)).2.2

end HPTBW.Five

namespace HPTBW.AllOp
open Filter Topology
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

theorem three_beta {Y : Five.YType} {a a₀ d v w : ℝ} {z y : ℂ → ℂ}
    (ha : 0 < a) (hx : 1/2 < P3.loc a) (hY : Paper.Germ a Y)
    (l : Col 3 a (P3.loc a) Y 0) (r : Col 3 a (P3.loc a) Y (-3))
    (s : Center.Crossing (block l 0) (block r (-3)) (block l (-3)) a₀ d v w)
    (h : Center.Joint (block l 0) (block r (-3)) z y) :
    Tendsto (fun e => Center.beta (Center.shift z y (block l (-3))) e / e^3)
      (𝓝[≠] 0) (𝓝 (P3.b3 a)) := by
  obtain ⟨L,R,_⟩ := Five.realize ha hx hY (Five.tuned a)
  obtain ⟨hL,hR,hC⟩ := Five.cubic_limits ha hx hY L R
  have eqL := five_curve (n := 3) ha (P3.loc_spec ha).1 hY l L (by decide)
  have eqR := five_curve (n := 3) ha (P3.loc_spec ha).1 hY r R (by decide)
  exact h.beta_transferAlong5 (c := Five.tuned a) s
    (hL.congr' (eqL 0 (-1) (by decide)).symm)
    (hR.congr' (eqR (-3) (-4) (by decide)).symm)
    (hC.congr' (eqL (-3) (-4) (by decide)).symm)

end HPTBW.AllOp
