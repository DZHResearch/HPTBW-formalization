import HPTBW.HigherOrder.Center.CenterMaximum
import HPTBW.HigherOrder.Operator.AllOpPhysical

/-! Transfer of an attained determinant maximum to the open joint window
of the physical periodic Bloch point spectrum in the original time units.
The bound applies to every spectral point, including neutral points. -/
noncomputable section
namespace HPTBW.AllOp
open Filter Topology Set Paper

def frequency (a x c : ℝ) (z : ℂ) : ℂ :=
  -Complex.I * ((a*c:ℝ):ℂ) * (((x+wave a x:ℝ):ℂ) + z)

def localGrowth (a x : ℝ) (S : Physical.Family) (δ r e : ℝ) : Set ℝ :=
  {u : ℝ | ∃ y : ℝ, |y| < δ ∧ ∃ z : ℂ, ‖z‖ < r ∧
    Zone (zoneMu (-(x+y))) ∧
    Physical.Eigen a (S.c e) (S.η e) (S.u e) (zoneMu (-(x+y))) (frequency a x (S.c e) z) ∧
    (frequency a x (S.c e) z).re = u}

theorem frequency_re (a x c : ℝ) (z : ℂ) :
    (frequency a x c z).re = a*c*z.im := by
  simp [frequency,Complex.mul_re,Complex.mul_im]

theorem frequency_eq {a x : ℝ} {Y : Five.YType} {S : Physical.Family} (ha : 0 < a)
    (hY : Germ a Y) (hS : Physical.Stokes a S) :
    ∀ᶠ u : RealPt in 𝓝 0, lam a x Y (embed u) = frequency a x (S.c u.1) u.2.2 := by
  have ht : Tendsto Prod.fst (𝓝 (0:RealPt)) (𝓝 (0:ℝ)) := continuousAt_fst
  filter_upwards [ht.eventually (germMatches ha hY hS),ht.eventually hY.2.2.2] with u hm hy
  have hc : ((stokes a Y).c u.1:ℂ) = (c₀ a:ℂ) * Five.C Y u.1 := speed_eq a u.1 hy
  rw [hm.1]
  unfold lam frequency freq embed scale
  simp only [Complex.ofReal_mul,hc]
  ring

theorem physical_peak {F : Center.Entry} {g : ℝ → ℝ} {a x : ℝ}
    {Y : Five.YType} {S : Physical.Family}
    (h : Center.Attains F g) (ha : 0 < a) (hY : Germ a Y) (hS : Physical.Stokes a S)
    (he : ∀ᶠ u : RealPt in 𝓝 0, Zone (zoneMu (-(x+u.2.1))) ∧
      (F (u.2.2,u.1,u.2.1) = 0 ↔ Physical.Eigen a (S.c u.1) (S.η u.1) (S.u u.1)
        (zoneMu (-(x+u.2.1))) (lam a x Y (embed u)))) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ e in 𝓝 (0:ℝ),
      IsGreatest (localGrowth a x S δ r e) (a*S.c e*g e) := by
  have ht : Tendsto (fun u : RealPt => (u.2.2,u.1,u.2.1)) (𝓝 0) (𝓝 (0:Morse.Z)) := by
    have h : Continuous (fun u : RealPt => (u.2.2,u.1,u.2.1)) := by fun_prop
    simpa using! h.tendsto 0
  have hp : ∀ᶠ u : RealPt in 𝓝 0, Zone (zoneMu (-(x+u.2.1))) ∧
      (F (u.2.2,u.1,u.2.1) = 0 ↔ Physical.Eigen a (S.c u.1) (S.η u.1) (S.u u.1)
        (zoneMu (-(x+u.2.1))) (frequency a x (S.c u.1) u.2.2)) ∧
      (F (u.2.2,u.1,u.2.1) = 0 → u.2.2.im ≤ g u.1) := by
    filter_upwards [he,frequency_eq (x := x) ha hY hS,ht.eventually h.bound] with u hu hq hb
    rw [← hq]
    exact ⟨hu.1,hu.2,hb⟩
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hp
  obtain ⟨z,y,hz,hy,hh⟩ := h.hit
  have hu : Tendsto (fun e : ℝ => (e,y e,z e)) (𝓝 0) (𝓝 (0:RealPt)) :=
    tendsto_id.prodMk_nhds (hy.prodMk_nhds hz)
  have hc : 0 < S.c 0 := hS.1.symm ▸ carrier_c₀_pos ha
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hε)] with δ hδ hδ'
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hε)] with r hr hr'
  filter_upwards [hu.eventually hp,hh,hz.eventually (Metric.ball_mem_nhds _ hr),
    hy.eventually (Metric.ball_mem_nhds _ hδ),Metric.ball_mem_nhds (0:ℝ) hε,
    hS.2.1.eventually (lt_mem_nhds hc)] with e he hh h1 h2 h3 h4
  rw [dist_zero_right] at h1
  rw [dist_zero_right,Real.norm_eq_abs] at h2
  rw [Metric.mem_ball,dist_zero_right] at h3
  refine ⟨⟨y e,h2,z e,h1,he.1,he.2.1.mp hh.1,by rw [frequency_re,hh.2]⟩,?_⟩
  rintro _ ⟨t,ht,w,hw,_,hw',rfl⟩
  have hs : (e,t,w) ∈ Metric.ball (0:RealPt) ε := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,Prod.norm_def,Real.norm_eq_abs t]
    exact max_lt h3 (max_lt (ht.trans hδ') (hw.trans hr'))
  obtain ⟨_,hi,hj⟩ := hb hs
  rw [frequency_re]
  exact mul_le_mul_of_nonneg_left (hj (hi.mpr hw')) (mul_pos ha h4).le

end HPTBW.AllOp
