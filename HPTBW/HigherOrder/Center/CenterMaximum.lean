import HPTBW.HigherOrder.Center.CenterPeak
import HPTBW.HigherOrder.Discriminant.DiscriminantBridge
import HPTBW.HigherOrder.Center.CenterReflection

/-! Exact peak of the imaginary part over all local zeros of a symmetric
Schur determinant. The real shift is undone before the window is chosen. -/
noncomputable section
namespace HPTBW.Center
open Filter Topology Morse Island Set
open scoped ComplexConjugate
set_option maxHeartbeats 1200000

variable {A D C : Entry} {a d v w : ℝ}

theorem Centered.attained (s : Centered A D C a d v w) :
    ∃ G : ℝ → ℝ, Tendsto G (𝓝 0) (𝓝 (Real.sqrt (1/(-(a*d))))) ∧
      Attains (det A D C) (fun e => |beta C e| * G e) := by
  obtain ⟨m,H,R,ψ,h⟩ := s.toCrossing.normal
  have hk := neg_pos.mpr s.sign
  have ha := s.toCrossing.analytic_det
  have hc := s.reflects
  have hW : 0 < weight (det A D C) m R ψ 0 := by
    rw [h.weight_zero hk]; exact one_div_pos.mpr hk
  obtain ⟨U,V,J,hU,_,_,hs⟩ := (s.reduction h).weighted_form (h.weight_cont hk) hW
  obtain ⟨δ,hd,he⟩ := hs.exists
  obtain ⟨y,hy⟩ := hd.peak_exists
  have hyt := hd.peak_location hy
  obtain ⟨_,G,_,hG,hg⟩ := hd.maximum
  have hu : U (0,0) = 1/(-(a*d)) := hU.trans (h.weight_zero hk)
  rw [hu] at hG
  have ht : Tendsto (fun e : ℝ => (e,y e)) (𝓝 0) (𝓝 (0:Y)) := tendsto_id.prodMk_nhds hyt
  refine ⟨G,hG,⟨⟨upper (det A D C) m ψ ∘ (fun e => (e,y e)),y,
    h.upper_lim.comp ht,hyt,?_⟩,?_⟩⟩
  · filter_upwards [ht.eventually (h.hit ha hc hk),he,hg,hy] with e hm he hg hy
    refine ⟨hm.1,?_⟩
    rw [Function.comp_apply,hm.2,he _ hy.2]
    apply le_antisymm (hg.2.2 ⟨y e,hy.2,rfl⟩)
    obtain ⟨t,ht',heq⟩ := hg.2.1
    rw [← heq]
    exact Real.sqrt_le_sqrt (hy.1 ht')
  · have h₂ : Tendsto (fun u : Z => u.2.1) (𝓝 0) (𝓝 0) :=
      continuousAt_fst.tendsto.comp (continuousAt_snd (p := (0:Z))).tendsto
    have h₃ : Tendsto (fun u : Z => u.2.2) (𝓝 0) (𝓝 0) :=
      continuousAt_snd.tendsto.comp (continuousAt_snd (p := (0:Z))).tendsto
    filter_upwards [h.bound ha hc hk,h₂.eventually he,h₂.eventually hg,
      h₃.eventually (Icc_mem_nhds (neg_neg_of_pos hd.width) hd.width)] with u h he hg hδ hu
    apply (h hu).trans
    rw [show -(height (det A D C) m u.2)*weight (det A D C) m R ψ u.2 =
      Peak.disc (beta C) U V J u.2 from he _ hδ]
    exact hg.2.2 ⟨_,hδ,rfl⟩

namespace Crossing
variable (s : Crossing A D C a d v w)
include s

theorem attained (hA : RealGerm A) (hD : RealGerm D) (hC : RealGerm C) :
    ∃ z y, Joint A D z y ∧ ∃ G : ℝ → ℝ,
      Tendsto G (𝓝 0) (𝓝 (Real.sqrt (1/(-(a*d))))) ∧
      Attains (det A D C) (fun e => |beta (shift z y C) e| * G e) := by
  obtain ⟨z,y,hj,hs⟩ := s.recenter hA hD hC
  obtain ⟨G,hG,h⟩ := hs.attained
  have hz := hj.az.continuousAt.tendsto
  have hy := hj.ay.continuousAt.tendsto
  rw [hj.z0] at hz
  rw [hj.y0] at hy
  exact ⟨z,y,hj,G,hG,Attains.unshift (f := det A D C) h hz hy (hj.real hA hD)⟩

theorem maximum (hA : RealGerm A) (hD : RealGerm D) (hC : RealGerm C) :
    ∃ z y, Joint A D z y ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ δ in 𝓝[>] (0:ℝ),
      ∃ G : ℝ → ℝ, Tendsto G (𝓝 0) (𝓝 (Real.sqrt (1/(-(a*d))))) ∧
        ∀ᶠ e in 𝓝 (0:ℝ), IsGreatest (localIm (det A D C) δ r e)
          (|beta (shift z y C) e| * G e) := by
  obtain ⟨z,y,hj,G,hG,h⟩ := s.attained hA hD hC
  exact ⟨z,y,hj,h.windows.mono fun _ hr => hr.mono fun _ hd => ⟨G,hG,hd⟩⟩

end Crossing
end HPTBW.Center
