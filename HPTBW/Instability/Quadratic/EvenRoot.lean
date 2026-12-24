import HPTBW.Reduction.Reverse
import HPTBW.Reduction.Realize
import HPTBW.Instability.Quadratic.Parity

/-!
# Even spectral curve from the reduced determinant

See `det_of_emit` and `even_curve`.
-/

noncomputable section
open Filter Topology
namespace HPTBW.Paper.FullPencil

variable {α x ν : ℝ} {Y : ℂ → Data.Jet W} (F : FullPencil α x ν Y)

/-- The physical eigenvalue equation forces a zero of the Schur
determinant for a nonzero eigenvector in the weighted Fourier space. -/
theorem det_of_emit (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2)
    (hr : wave α x + wave α (x+2) = 2) (z : ℂ) :
    ∀ᶠ p : ℝ × ℂ in 𝓝 ((0:ℝ),z), p.1 ≠ 0 → ∀ u : W × W, u ≠ 0 →
      linearized α (stokes α Y) p.1 (-x+ν*p.1^2) (emit α u) =
        (freq α x + (p.1:ℂ)^2*shift α p.2) • emit α u →
      (F.data ha hx hx' hr).blocks.det (p.1,p.2) = 0 := by
  let P := F.data ha hx hx' hr
  obtain ⟨_,_,_,⟨_,hd⟩,hu⟩ := P.regular z
  have ht : Tendsto (fun p : ℝ × ℂ => ((p.1:ℂ),p.2)) (𝓝 ((0:ℝ),z)) (𝓝 ((0:ℂ),z)) := by
    simpa using ((Complex.continuous_ofReal.comp continuous_fst).prodMk
      (continuous_snd (Y := ℂ))).tendsto ((0:ℝ),z)
  filter_upwards [F.factor z, pencil_near_zero hx hx' ν z,
    ht.eventually (hd.continuousAt.eventually (Units.isOpen.eventually_mem hu))] with p hf hq hunit
  intro he u hn heq
  apply P.det_of_kernel ((p.1:ℂ),p.2) (Complex.ofReal_ne_zero.mpr he) hunit hn
  apply emit_inj ha
  rw [emit_zero]
  funext j
  have h := hf u j
  rw [heq, sub_self, Pi.zero_apply] at h
  have hm := mul_ne_zero (mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr (scale_pos ha).ne')) (Complex.ofReal_ne_zero.mpr (hq j))
  exact (smul_eq_zero.mp h.symm).resolve_left hm

/-- A simple local root is fixed by sign reversal. Transport an actual
weighted eigenvector, then use the converse above and local uniqueness. -/
theorem even_curve (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2)
    (hr : wave α x + wave α (x+2) = 2) (hY : Germ α Y)
    (r : ℂ → ℂ) (hc : ContinuousAt r 0)
    (hrow : ∀ᶠ e in 𝓝 (0:ℂ), ∃ v w, v ≠ 0 ∧
      (F.data ha hx hx' hr).blocks.row (e,r e) v w = 0)
    (huniq : ∀ᶠ p in 𝓝 ((0:ℂ),r 0), (F.data ha hx hx' hr).blocks.det p = 0 → p.2 = r p.1) :
    ∀ᶠ (e : ℝ) in 𝓝[≠] (0:ℝ), r (e:ℂ) = r (-(e:ℂ)) ∧
      Eigen α (stokes α Y) e (-x+ν*e^2) (freq α x + (e:ℂ)^2*shift α (r e)) := by
  let P := F.data ha hx hx' hr
  let C := F.chart ha hx hx' hr
  have ht : Tendsto (fun e : ℝ => (e:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto (0:ℝ)
  have htr : Tendsto (fun e : ℝ => r (e:ℂ)) (𝓝 0) (𝓝 (r 0)) := hc.tendsto.comp ht
  have ht₁ : Tendsto (fun e : ℝ => (e,r (e:ℂ))) (𝓝 0) (𝓝 ((0:ℝ),r 0)) :=
    tendsto_id.prodMk_nhds htr
  have ht₂ : Tendsto (fun e : ℝ => (-e,r (e:ℂ))) (𝓝 0) (𝓝 ((0:ℝ),r 0)) :=
    (by simpa using (continuous_neg.tendsto (0:ℝ)) : Tendsto (fun e : ℝ => -e) (𝓝 0) (𝓝 0)).prodMk_nhds htr
  have ht₃ : Tendsto (fun e : ℝ => (-(e:ℂ),r (e:ℂ))) (𝓝 0) (𝓝 ((0:ℂ),r 0)) := by
    simpa using (ht.neg.prodMk_nhds htr)
  filter_upwards [flip_eigen ha (Germ.branch hY ha), eventually_mem_nhdsWithin,
    (ht.eventually hrow).filter_mono nhdsWithin_le_nhds,
    (ht₁.eventually (C.factor (r 0))).filter_mono nhdsWithin_le_nhds,
    (ht₂.eventually (F.det_of_emit ha hx hx' hr (r 0))).filter_mono nhdsWithin_le_nhds,
    (ht₃.eventually huniq).filter_mono nhdsWithin_le_nhds] with e hf he hk hfac hdet hun
  obtain ⟨v,w,hv,hw⟩ := hk
  have hn : C.synth v w ≠ 0 := fun h => hv (C.recover v w h)
  have h := hfac v w
  rw [hw,C.out_zero] at h
  have hsp := sub_eq_zero.mp h
  refine ⟨hun ?_, C.synth v w,C.domain v w,hn,hsp⟩
  obtain ⟨u,hu,heq⟩ := hf (-x+ν*e^2) (freq α x + (e:ℂ)^2*shift α (r e)) (P.input v w) hn hsp
  have hh := hdet (neg_ne_zero.mpr (show e ≠ 0 from he)) u hu
  simpa only [Complex.ofReal_neg, neg_sq] using
    hh (by simpa only [Complex.ofReal_neg,neg_sq] using heq)

end HPTBW.Paper.FullPencil
