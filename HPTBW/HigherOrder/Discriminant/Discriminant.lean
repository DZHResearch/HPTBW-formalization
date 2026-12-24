import HPTBW.HigherOrder.Discriminant.DiscriminantExpansion
import HPTBW.HigherOrder.Coupling.GeneralCoupling

/-! From the real Morse identity to the compact-window peak law.
The window may be shrunk again when comparing with a spectral chart. -/
noncomputable section
namespace HPTBW.Discriminant
open Island Filter Topology Set Asymptotics

theorem window {A : Plane → Prop} (ha : ∀ᶠ x in 𝓝 O, A x) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (-d) d, A (0,t) := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp ha
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hε)] with d hd t ht
  apply he
  change ((0:ℝ),t) ∈ Metric.ball (0:Plane) ε
  rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff,norm_zero,Real.norm_eq_abs]
  exact ⟨hε,lt_of_le_of_lt (abs_le.mpr ht) hd⟩

theorem continuous_form {b : ℝ → ℝ} {U V H : Field2}
    (hb : AnalyticAt ℝ b 0) (hb0 : b 0 = 0)
    (hu : ∀ᶠ p in 𝓝 O, ContinuousAt U p) (hv : ∀ᶠ p in 𝓝 O, ContinuousAt V p)
    (hh : ∀ᶠ p in 𝓝 O, ContinuousAt H p)
    (hu0 : 0 < U O) (hv0 : V O = 0) (hh0 : 0 < H O) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), Peak.Form b U V H d := by
  have hd : ∀ᶠ p in 𝓝 O, ContinuousAt (Peak.disc b U V H) p := by
    have hc : AnalyticAt ℝ (fun p : Plane => b p.1) O :=
      hb.comp (f := Prod.fst) analyticAt_fst
    have hy : AnalyticAt ℝ (@Prod.snd ℝ ℝ) O := analyticAt_snd
    filter_upwards [hc.eventually_continuousAt,hy.eventually_continuousAt,hu,hv,hh]
      with p hc hy hu hv hh
    exact (((hc.pow 2).mul hu).add ((hc.mul hy).mul hv)).sub ((hy.pow 2).mul hh)
  filter_upwards [self_mem_nhdsWithin,window hu,
    window hv,window hh,
    window (hh.self_of_nhds.eventually (lt_mem_nhds hh0)),
    window hd.eventually_nhds] with d hd hU hV hH hpos hs
  refine ⟨hd,hb0,hb.continuousAt,hU,hV,hH,hpos,hu0,hv0,?_⟩
  filter_upwards [tube (P := fun x => ContinuousAt (Peak.disc b U V H) x) hs] with e he y hy
  exact ((he y hy).comp (f := fun t => (e,t)) (by fun_prop)).continuousWithinAt

namespace Reduction
variable {P R B K : Scalar} {m M : Field2} {b : ℝ → ℝ} {v w : ℝ}
  (s : Reduction P R B K m M b v w)
include s

/-- W includes the square of the imaginary-part scaling in the inverse
Morse coordinate and the square of the physical time factor. -/
theorem weighted_form {W : Field2} (hW : ∀ᶠ p in 𝓝 O, ContinuousAt W p) (hW0 : 0 < W O) :
    ∃ U V H : Field2, U O = W O ∧ V O = 0 ∧
      H O = W O * (-(dz P O * dz R O) * (v-w)^2 / 4) ∧
      ∀ᶠ d in 𝓝[>] (0:ℝ), Peak.Form b U V H d ∧
        ∀ᶠ e in 𝓝 (0:ℝ), ∀ t ∈ Icc (-d) d, -M (e,t)*W (e,t) = Peak.disc b U V H (e,t) := by
  obtain ⟨U,V,H,hu,hv,hh,hu0,hv0,hh0,he⟩ := s.expansion
  have hp : 0 < H O := by
    rw [hh0]
    exact div_pos (mul_pos (neg_pos.mpr s.sign) (sq_pos_of_ne_zero (sub_ne_zero.mpr s.split)))
      (by norm_num)
  have hm {f : Field2} (ha : AnalyticAt ℝ f O) : ∀ᶠ p in 𝓝 O, ContinuousAt (W*f) p :=
    (hW.and ha.eventually_continuousAt).mono fun _ h => h.1.mul h.2
  have h := continuous_form s.analytic_b s.b0 (hm hu) (hm hv) (hm hh)
    (mul_pos hW0 (by rw [hu0]; norm_num)) (by simp only [Pi.mul_apply,hv0,mul_zero]) (mul_pos hW0 hp)
  refine ⟨fun p => W p*U p,fun p => W p*V p,fun p => W p*H p,by simp only [hu0,mul_one],
    by simp only [hv0,mul_zero],by simp only [hh0],?_⟩
  filter_upwards [h,window he.eventually_nhds] with d hd hs
  refine ⟨hd,?_⟩
  filter_upwards [tube (P := fun x => -M x = Peak.disc b U V H x) hs] with e he t ht
  rw [he t ht]
  unfold Peak.disc
  ring

/-- The maximum includes degenerate amplitudes b(e)=0, where the real
square root vanishes throughout the window. -/
theorem maximum {W : Field2} (hW : ∀ᶠ p in 𝓝 O, ContinuousAt W p) (hW0 : 0 < W O) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∃ C : ℝ → ℝ, Tendsto C (𝓝 0) (𝓝 (Real.sqrt (W O))) ∧
      ∀ᶠ e in 𝓝 (0:ℝ), IsGreatest ((fun t => Real.sqrt (-M (e,t)*W (e,t))) '' Icc (-d) d)
        (|b e| * C e) := by
  obtain ⟨U,V,H,hu,_,_,h⟩ := s.weighted_form hW hW0
  filter_upwards [h] with d ⟨hs,he⟩
  obtain ⟨_,C,_,hC,hg⟩ := hs.maximum
  refine ⟨C,hu ▸ hC,?_⟩
  filter_upwards [he,hg] with e he hg
  rw [Set.EqOn.image_eq (show EqOn (fun t => Real.sqrt (-M (e,t)*W (e,t)))
    (fun t => Real.sqrt (Peak.disc b U V H (e,t))) (Icc (-d) d)
    from fun t ht => congrArg Real.sqrt (he t ht))]
  exact hg.2

end Reduction
end HPTBW.Discriminant
