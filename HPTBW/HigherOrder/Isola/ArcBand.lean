import HPTBW.HigherOrder.Isola.ArcAxis

/-!
# Band edges and their limiting positions

See `edge_limit` and `band`.
-/

noncomputable section
namespace HPTBW.Arc
open Filter Topology Set Island
set_option maxHeartbeats 1200000

variable {b : ℝ → ℝ} {M : Field2} {L : ℝ}

structure Band (b : ℝ → ℝ) (M : Field2) (L : ℝ) where
  lo : ℝ → ℝ
  hi : ℝ → ℝ
  left : Tendsto lo (𝓝 0) (𝓝 0)
  right : Tendsto hi (𝓝 0) (𝓝 0)
  open_iff : ∀ᶠ e in 𝓝 (0:ℝ), lo e ≤ hi e ∧ (lo e < hi e ↔ b e ≠ 0)
  sign : ∀ᶠ p in 𝓝 (0:Plane),
    (M p < 0 ↔ p.2 ∈ Ioo (lo p.1) (hi p.1)) ∧
    (M p = 0 ↔ p.2 = lo p.1 ∨ p.2 = hi p.1)
  limits : ∀ (n : ℕ) (B : ℝ), Tendsto (fun e => b e/e^n) (𝓝[≠] 0) (𝓝 B) →
    Tendsto (fun e => lo e/|e|^n) (𝓝[≠] 0) (𝓝 (-|B|/L)) ∧
    Tendsto (fun e => hi e/|e|^n) (𝓝[≠] 0) (𝓝 (|B|/L))

namespace Axis
variable (s : Axis b M L)
include s

theorem levels (hb : AnalyticAt ℝ b 0) (h0 : b 0 = 0) (σ : ℝ) :
    ∃ u : ℝ → ℝ, Tendsto u (𝓝 0) (𝓝 0) ∧
      ∀ᶠ e in 𝓝 (0:ℝ), s.F (e,u e) = σ*|b e| := by
  have aux (k : ℝ) : ∃ u : ℝ → ℝ, Tendsto u (𝓝 0) (𝓝 0) ∧
      ∀ᶠ e in 𝓝 (0:ℝ), s.F (e,u e) = k*b e := by
    let f : Plane → ℝ := fun p => s.F p - k*b p.1
    have ha : AnalyticAt ℝ f 0 := s.an.sub (analyticAt_const.mul
      (hb.comp (f := Prod.fst) analyticAt_fst))
    have hz : f (0,0) = 0 := by change s.F 0-k*b 0 = 0; rw [s.zero,h0,mul_zero,sub_zero]
    have hd : HasDerivAt (fun z => f (0,z)) L 0 := by
      simp only [f,h0,mul_zero,sub_zero]
      exact s.slope
    obtain ⟨u,hu,hu0,he,_⟩ := root f 0 L s.pos.ne' hz ha hd
    exact ⟨u,by simpa only [hu0] using hu.continuousAt.tendsto,
      he.mono fun _ h => sub_eq_zero.mp h⟩
  obtain ⟨u,hu,h⟩ := aux σ
  obtain ⟨v,hv,k⟩ := aux (-σ)
  refine ⟨fun e => if 0 ≤ b e then u e else v e,hu.if' hv,?_⟩
  filter_upwards [h,k] with e h k
  split
  · next hp => rw [h,abs_of_nonneg hp]
  · next hp => rw [k,abs_of_neg (lt_of_not_ge hp),mul_neg,neg_mul]

theorem edge_limit {u : ℝ → ℝ} {σ B : ℝ} {n : ℕ}
    (hu : Tendsto u (𝓝 0) (𝓝 0))
    (he : ∀ᶠ e in 𝓝 (0:ℝ), s.F (e,u e) = σ*|b e|)
    (ht : Tendsto (fun e => b e/e^n) (𝓝[≠] 0) (𝓝 B)) :
    Tendsto (fun e => u e/|e|^n) (𝓝[≠] 0) (𝓝 (σ*|B|/L)) := by
  obtain ⟨g,q,hg,hq,hg0,hq0,hs⟩ := s.norm
  have hl : Tendsto (fun e => (e,u e)) (𝓝[≠] 0) (𝓝 (0:Plane)) :=
    (tendsto_id.prodMk_nhds hu).mono_left nhdsWithin_le_nhds
  have h₁ : Tendsto (fun e => g (e,u e)) (𝓝[≠] 0) (𝓝 0) :=
    by simpa only [hg0] using! hg.tendsto.comp hl
  have h₂ : Tendsto (fun e => q (e,u e)) (𝓝[≠] 0) (𝓝 L) :=
    hq0 ▸ hq.tendsto.comp hl
  have ha : Tendsto (fun e => |b e|/|e|^n) (𝓝[≠] 0) (𝓝 |B|) := by
    simpa only [abs_div,abs_pow] using ht.abs
  have hz : Tendsto (fun e => b e/|e|^n*g (e,u e)) (𝓝[≠] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_abs,abs_zero,mul_zero] using ha.mul h₁.abs
  have h := hz.add ((tendsto_const_nhds (x := σ) |>.mul ha).div h₂ s.pos.ne')
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,h₂.eventually_ne s.pos.ne',
    eventually_mem_nhdsWithin] with e h hq' hn
  change e ≠ 0 at hn
  rw [hs] at h
  change (u e-b e*g (e,u e))*q (e,u e) = σ*|b e| at h
  simp only [Pi.div_apply]
  field_simp
  linarith only [h]

theorem band (hb : AnalyticAt ℝ b 0) (h0 : b 0 = 0) : Nonempty (Band b M L) := by
  obtain ⟨a,ha,hA⟩ := s.levels hb h0 (-1)
  obtain ⟨c,hc,hC⟩ := s.levels hb h0 1
  have hd : 0 < deriv (sectionAt s.F 0) 0 := s.slope.deriv.symm ▸ s.pos
  have ht : ∀ᶠ p in 𝓝 (0:Plane), ContinuousAt s.F p ∧
      0 < deriv (sectionAt s.F p.1) p.2 :=
    s.an.eventually_continuousAt.and ((slice_deriv s.an).eventually (lt_mem_nhds hd))
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp ht
  let I := Ioo (-r) r
  have hmono (e : ℝ) (he : |e| < r) : StrictMonoOn (sectionAt s.F e) I := by
    have h (t : ℝ) (ht : t ∈ I) : ContinuousAt s.F (e,t) ∧ 0 < deriv (sectionAt s.F e) t := by
      apply hR
      rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
      exact max_lt he (abs_lt.mpr ht)
    exact strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun t ht => ((h t ht).1.comp (f := fun y => (e,y)) (by fun_prop)).continuousWithinAt)
      (fun t ht => (h t (interior_subset ht)).2)
  have hi : I ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (neg_neg_of_pos hr) hr
  have hs : ∀ᶠ e in 𝓝 (0:ℝ), StrictMonoOn (sectionAt s.F e) I ∧ a e ∈ I ∧ c e ∈ I ∧
      sectionAt s.F e (a e) = -|b e| ∧ sectionAt s.F e (c e) = |b e| := by
    filter_upwards [hi,ha.eventually hi,hc.eventually hi,hA,hC] with e he ha hc hl hu
    exact ⟨hmono e (abs_lt.mpr he),ha,hc,by simpa [sectionAt] using hl,
      by simpa [sectionAt] using hu⟩
  refine ⟨⟨a,c,ha,hc,?_,?_,?_⟩⟩
  · filter_upwards [hs] with e h
    obtain ⟨hm,ha,hc,hl,hu⟩ := h
    rw [← hm.le_iff_le ha hc,← hm.lt_iff_lt ha hc,hl,hu]
    exact ⟨neg_le_self (abs_nonneg _),by rw [neg_lt_self_iff,abs_pos]⟩
  · have h₁ : Tendsto Prod.fst (𝓝 (0:Plane)) (𝓝 (0:ℝ)) := continuousAt_fst
    have h₂ : Tendsto Prod.snd (𝓝 (0:Plane)) (𝓝 (0:ℝ)) := continuousAt_snd
    filter_upwards [s.sign,h₁.eventually hs,h₂.eventually hi] with p h he ht
    obtain ⟨hm,ha,hc,hl,hu⟩ := he
    rw [h.1,h.2,abs_lt,mem_Ioo,← hm.lt_iff_lt ha ht,← hm.lt_iff_lt ht hc,
      ← hm.eq_iff_eq ht ha,← hm.eq_iff_eq ht hc,hl,hu]
    change (_ ↔ _) ∧ (|s.F p| = |b p.1| ↔ s.F p = -|b p.1| ∨ s.F p = |b p.1|)
    exact ⟨Iff.rfl,by rw [abs_eq (abs_nonneg _),or_comm]⟩
  · intro n B h
    exact ⟨by simpa using s.edge_limit ha hA h,by simpa using s.edge_limit hc hC h⟩

end Axis
end HPTBW.Arc
