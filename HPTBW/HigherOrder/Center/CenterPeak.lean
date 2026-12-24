import HPTBW.HigherOrder.Center.CenterCrossing
import HPTBW.HigherOrder.Morse.MorseGrowth
import HPTBW.HigherOrder.Discriminant.Discriminant

/-! An attained local peak is stable under a moving translation that
preserves the imaginary part. Both the attaining point and the upper
bound are statements about the actual determinant equation. -/
noncomputable section
namespace HPTBW.Center
open Filter Topology Morse Island Set
open scoped ComplexConjugate

def localIm (f : Entry) (δ r e : ℝ) :=
  {u : ℝ | ∃ y : ℝ, y ∈ Icc (-δ) δ ∧ ∃ z : ℂ, ‖z‖ < r ∧ f (z,e,y) = 0 ∧ z.im = u}

structure Attains (f : Entry) (g : ℝ → ℝ) : Prop where
  hit : ∃ (z : ℝ → ℂ) (y : ℝ → ℝ),
    Tendsto z (𝓝 0) (𝓝 0) ∧ Tendsto y (𝓝 0) (𝓝 0) ∧
      ∀ᶠ e : ℝ in 𝓝 0, f (z e,e,y e) = 0 ∧ (z e).im = g e
  bound : ∀ᶠ u in 𝓝 (0:Z), f (lift u) = 0 → u.1.im ≤ g u.2.1

namespace Attains
variable {f : Entry} {g : ℝ → ℝ}

theorem windows (s : Attains f g) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ e in 𝓝 (0:ℝ),
      IsGreatest (localIm f δ r e) (g e) := by
  obtain ⟨z,y,hz,hy,h⟩ := s.hit
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp s.bound
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hε)] with r hr hr'
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hε)] with δ hδ hδ'
  change 0 < δ at hδ
  filter_upwards [h,hz.eventually (Metric.ball_mem_nhds _ hr),
    hy.eventually (Icc_mem_nhds (neg_neg_of_pos hδ) hδ),Metric.ball_mem_nhds (0:ℝ) hε]
    with e he h1 h2 h3
  rw [dist_zero_right] at h1
  rw [Metric.mem_ball,dist_zero_right] at h3
  refine ⟨⟨y e,h2,z e,h1,he⟩,?_⟩
  rintro _ ⟨t,ht,w,hw,hw',rfl⟩
  have hs : (w,e,t) ∈ Metric.ball (0:Z) ε := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,Prod.norm_def,Real.norm_eq_abs t]
    exact max_lt (hw.trans hr') (max_lt h3 ((abs_le.mpr ht).trans_lt hδ'))
  exact hb hs hw'

theorem unshift {z y : ℂ → ℂ} (s : Attains (shift z y f) g)
    (hz : Tendsto z (𝓝 0) (𝓝 0)) (hy : Tendsto y (𝓝 0) (𝓝 0))
    (hr : ∀ᶠ e : ℝ in 𝓝 0, conj (z e) = z e ∧ conj (y e) = y e) :
    Attains f g := by
  have he : Tendsto (fun e : ℝ => (e:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.continuousAt.tendsto (x := 0)
  have hz' : Tendsto (fun e : ℝ => z e) (𝓝 0) (𝓝 0) := hz.comp he
  have hy' : Tendsto (fun e : ℝ => (y e).re) (𝓝 0) (𝓝 0) :=
    Complex.continuous_re.continuousAt.tendsto.comp (hy.comp he)
  constructor
  · obtain ⟨Z,Y,hZ,hY,h⟩ := s.hit
    refine ⟨fun e => Z e + z e,fun e => Y e + (y e).re,?_,?_,?_⟩
    · simpa using! hZ.add hz'
    · simpa using! hY.add hy'
    filter_upwards [h,hr] with e hh hre
    rw [Complex.ofReal_add,Complex.conj_eq_iff_re.mp hre.2,Complex.add_im,
      Complex.conj_eq_iff_im.mp hre.1,add_zero]
    exact hh
  · have h₁ : Tendsto (fun u : Z => u.1) (𝓝 0) (𝓝 0) := continuousAt_fst
    have h₂ : Tendsto (fun u : Z => u.2.1) (𝓝 0) (𝓝 0) :=
      continuousAt_fst.tendsto.comp (continuousAt_snd (p := (0:Z))).tendsto
    have h₃ : Tendsto (fun u : Z => u.2.2) (𝓝 0) (𝓝 0) :=
      continuousAt_snd.tendsto.comp (continuousAt_snd (p := (0:Z))).tendsto
    have h₄ : Tendsto (fun u : Z => u.1 - z u.2.1) (𝓝 0) (𝓝 0) := by
      simpa using! h₁.sub (hz'.comp h₂)
    have h₅ : Tendsto (fun u : Z => u.2.2 - (y u.2.1).re) (𝓝 0) (𝓝 0) := by
      simpa using! h₃.sub (hy'.comp h₂)
    filter_upwards [h₂.eventually hr,(h₄.prodMk_nhds (h₂.prodMk_nhds h₅)).eventually s.bound]
      with u hre h hu
    simpa [shift,offset,lift,rp,Complex.conj_eq_iff_re.mp hre.2,
      Complex.conj_eq_iff_im.mp hre.1] using h
        (by simpa [shift,offset,lift,rp,Complex.conj_eq_iff_re.mp hre.2] using hu)

end Attains
end HPTBW.Center
