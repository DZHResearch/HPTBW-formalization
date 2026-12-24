import HPTBW.Instability.Isola.P2Statement
/-! Uniform parametrization up to and including both square-root endpoints.
X and Y are the horizontal half-width and ordinate in units g ε². -/
noncomputable section
open Filter Topology Set
namespace HPTBW.Physical

def blend (a b : ℝ → ℝ) (e s : ℝ) := (a e + b e)/2 + (b e-a e)/2*s

def Ellipse (α x : ℝ) (S : Family) : Prop :=
  ∃ (ν L D B C : ℝ) (a b : ℝ → ℝ) (X Y : ℝ → ℝ → ℝ),
    0 < L ∧ B < 0 ∧ 0 < C ∧ Paper.scale α*C = Paper.growth α x ∧
    Tendsto a (𝓝[≠] 0) (𝓝 (ν-L)) ∧ Tendsto b (𝓝[≠] 0) (𝓝 (ν+L)) ∧
    (∀ᶠ e in 𝓝[≠] (0:ℝ), a e < b e ∧ ∀ s ∈ Icc (-1:ℝ) 1,
      let μ := -x + blend a b e s * e^2
      Paper.Zone μ ∧ ∀ σ : ℝ, σ^2 = 1 →
        Eigen α (S.c e) (S.η e) (S.u e) μ
          (Paper.freq α x + (e:ℂ)^2 * Paper.scale α *
           ((σ:ℂ)*X e s + Complex.I*Y e s))) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ s ∈ Icc (-1:ℝ) 1,
      |X e s - C*Real.sqrt (1-s^2)| < η ∧ |Y e s + (D+B*L*s)| < η

private theorem limitAlong {l : Filter (ℝ × ℝ)} {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    {t : ℝ → ℝ → ℝ} {u v r : ℝ}
    (ht : Tendsto (fun p : ℝ × ℝ => t p.1 p.2) l (𝓝 r))
    (he : Tendsto Prod.fst l (𝓝[≠] 0)) (hr : r ∈ Ioo u v) (hg : Continuous g)
    (hu : ∀ η : ℝ, 0 < η → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ w ∈ Icc u v, |f e w - g w| < η) :
    Tendsto (fun p : ℝ × ℝ => f p.1 (t p.1 p.2)) l (𝓝 (g r)) := by
  have h0 : Tendsto (fun p : ℝ × ℝ => f p.1 (t p.1 p.2) - g (t p.1 p.2)) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [ht.eventually (Ioo_mem_nhds hr.1 hr.2),he.eventually (hu η hη)] with p hp h
    simpa [Real.dist_eq] using h _ (Ioo_subset_Icc_self hp)
  simpa [Function.comp_def] using h0.add ((hg.tendsto r).comp ht)

private theorem compact_uniform {P : ℝ → ℝ → Prop}
    (h : ∀ s ∈ Icc (-1:ℝ) 1, ∀ᶠ p in (𝓝[≠] (0:ℝ)) ×ˢ 𝓝 s, P p.1 p.2) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ s ∈ Icc (-1:ℝ) 1, P e s := by
  have hm := isCompact_Icc.mem_prod_nhdsSet_of_forall (s := {p | P p.1 p.2}) h
  obtain ⟨u,hu,v,hv,he⟩ := Filter.mem_prod_iff.mp hm
  filter_upwards [hu] with e he' s hs'
  exact he (show (e,s) ∈ u ×ˢ v from ⟨he',subset_of_mem_nhdsSet hv hs'⟩)

private theorem nearCurve {l : Filter (ℝ × ℝ)} {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    {s η : ℝ} (he : 0 < η)
    (hf : Tendsto (fun p : ℝ × ℝ => f p.1 p.2) l (𝓝 (g s)))
    (hg : Continuous g) (hs : Tendsto Prod.snd l (𝓝 s)) :
    ∀ᶠ p in l, |f p.1 p.2 - g p.2| < η := by
  exact (hf.sub ((hg.tendsto s).comp hs)).abs.eventually
    (gt_mem_nhds (by simpa using he))

private theorem similar {ν L D B C : ℝ} {a b : ℝ → ℝ} {h d : ℝ → ℝ → ℝ}
    (hl : 0 < L) (hc : 0 < C)
    (ha : Tendsto a (𝓝[≠] 0) (𝓝 (ν-L))) (ha' : Tendsto b (𝓝[≠] 0) (𝓝 (ν+L)))
    (hu : ∀ η : ℝ, 0 < η → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (ν-2*L) (ν+2*L),
       |h e t - (D+B*(t-ν))| < η ∧ |d e t - C^2*(1-((t-ν)/L)^2)| < η) :
    ∀ η : ℝ, 0 < η → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ s ∈ Icc (-1:ℝ) 1,
      |Real.sqrt (d e (blend a b e s)) - C*Real.sqrt (1-s^2)| < η ∧
      |-h e (blend a b e s) + (D+B*L*s)| < η := by
  let T := blend a b
  let X (e s : ℝ) := Real.sqrt (d e (T e s))
  let Y (e s : ℝ) := -h e (T e s)
  intro η hη
  apply compact_uniform (P := fun e s => |X e s - C*Real.sqrt (1-s^2)| < η ∧
    |Y e s + (D+B*L*s)| < η)
  intro s hs'
  let l := (𝓝[≠] (0:ℝ)) ×ˢ 𝓝 s
  have he : Tendsto (Prod.fst : ℝ × ℝ → ℝ) l (𝓝[≠] 0) := tendsto_fst
  have hw : Tendsto (Prod.snd : ℝ × ℝ → ℝ) l (𝓝 s) := tendsto_snd
  have ht : Tendsto (fun p : ℝ × ℝ => T p.1 p.2) l (𝓝 (ν+L*s)) := by
    have hA := ha.comp he
    have hB := ha'.comp he
    have hh := ((hA.add hB).div_const 2).add (((hB.sub hA).div_const 2).mul hw)
    rw [show (ν-L+(ν+L))/2 + (ν+L-(ν-L))/2*s = ν+L*s by ring] at hh
    simpa only [Function.comp_def, T, blend] using hh
  have hr : ν+L*s ∈ Ioo (ν-2*L) (ν+2*L) := by constructor <;> nlinarith [hs'.1,hs'.2]
  have hh := limitAlong (f := h) (t := T) (g := fun w => D+B*(w-ν)) ht he hr
    (by fun_prop) (fun δ hδ => (hu δ hδ).mono fun _ q w hw => (q w hw).1)
  have hd := limitAlong (f := d) (t := T) (g := fun w => C^2*(1-((w-ν)/L)^2)) ht he hr
    (by fun_prop) (fun δ hδ => (hu δ hδ).mono fun _ q w hw => (q w hw).2)
  have hX : Tendsto (fun p : ℝ × ℝ => X p.1 p.2) l (𝓝 (C * Real.sqrt (1-s^2))) := by
    have q := hd.sqrt
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hl.ne',Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hc.le] at q
    exact q
  have hY : Tendsto (fun p : ℝ × ℝ => Y p.1 p.2) l (𝓝 (-(D+B*L*s))) := by
    rw [add_sub_cancel_left,← mul_assoc] at hh
    exact hh.neg
  have xx := nearCurve (f := X) (g := fun w => C*Real.sqrt (1-w^2)) hη hX (by fun_prop) hw
  have yy := nearCurve (f := Y) (g := fun w => -(D+B*L*w)) hη hY (by fun_prop) hw
  filter_upwards [xx,yy] with p hx hy
  exact ⟨hx,by simpa only [sub_neg_eq_add] using hy⟩

set_option maxHeartbeats 160000 in
theorem Isola.ellipse {α x : ℝ} {S : Family} (H : Isola α x S) : Ellipse α x S := by
  obtain ⟨ν,L,D,B,C,r,a,b,h,d,hl,hb,hc,hg,_,ha,ha',hu,hs,_⟩ := H
  let T := blend a b
  let X (e s : ℝ) := Real.sqrt (d e (T e s))
  let Y (e s : ℝ) := -h e (T e s)
  refine ⟨ν,L,D,B,C,a,b,X,Y,hl,hb,hc,hg,ha,ha',?_,?_⟩
  · filter_upwards [hs] with e he
    obtain ⟨h1,h2,h3,h4,_,_,_,sp,_⟩ := he
    have hab := h2.trans h3
    refine ⟨hab,?_⟩
    intro s hs'
    have ht : T e s ∈ Icc (a e) (b e) := by
      unfold T blend
      constructor <;> nlinarith [hs'.1,hs'.2]
    obtain ⟨hz,hp,hz',heq⟩ := sp _ (Icc_subset_Icc h1.le h4.le ht)
    have hd : 0 ≤ d e (T e s) := by
      rcases ht.1.eq_or_lt with he|he
      · exact (hz'.mpr (.inl he.symm)).ge
      rcases ht.2.eq_or_lt with hf|hf
      · exact (hz'.mpr (.inr hf)).ge
      exact (hp.mpr ⟨he,hf⟩).le
    refine ⟨hz,?_⟩
    intro σ hσ
    let z : ℂ := h e (T e s) + Complex.I*σ*X e s
    have hr : (z-(h e (T e s):ℂ))^2 = -(d e (T e s):ℂ) := by
      unfold z X
      rw [add_sub_cancel_left,mul_pow,mul_pow,Complex.I_sq,← Complex.ofReal_pow,hσ,
        ← Complex.ofReal_pow,Real.sq_sqrt hd]
      simp
    have hh := ((heq z).mpr hr).1
    have hident : Paper.freq α x + (e:ℂ)^2 * Paper.scale α *
           ((σ:ℂ)*X e s + Complex.I*Y e s) = localPoint α x e z := by
      unfold localPoint Paper.shift z Y
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hident]
    exact hh
  exact similar hl hc ha ha' hu
end HPTBW.Physical
