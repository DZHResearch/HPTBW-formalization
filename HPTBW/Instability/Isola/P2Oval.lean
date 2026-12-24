import HPTBW.Instability.Isola.P2Statement

/-!
# Closure of the two spectral arcs

The endpoint matching is essential for `Isola.oval`. A growing eigenvalue
at one Floquet parameter would establish only a point on one arc.
-/
noncomputable section
open Filter Topology Set
namespace HPTBW.Physical

/-- The two continuous injective arcs at fixed amplitude. Their intersection
consists exactly of their common endpoints, both on the imaginary axis. -/
def Oval (α x e : ℝ) (S : Family) : Prop :=
  ∃ (a b : ℝ) (P M : ℝ → ℂ), a < b ∧
    ContinuousOn P (Icc a b) ∧ ContinuousOn M (Icc a b) ∧
    InjOn P (Icc a b) ∧ InjOn M (Icc a b) ∧
    (∀ t ∈ Icc a b, ∀ u ∈ Icc a b, P t = M u ↔ t = u ∧ (t = a ∨ t = b)) ∧
    (∀ t ∈ Icc a b, Paper.Zone (-x+t*e^2) ∧
      Eigen α (S.c e) (S.η e) (S.u e) (-x+t*e^2) (P t) ∧
      Eigen α (S.c e) (S.η e) (S.u e) (-x+t*e^2) (M t) ∧
      (P t).re = -(M t).re ∧ (0 < (P t).re ↔ t ∈ Ioo a b))

def arc (α x e : ℝ) (h d : ℝ → ℝ) (s t : ℝ) :=
  localPoint α x e ((h t:ℂ) + Complex.I * (s:ℂ) * Real.sqrt (d t))

theorem arc_parts (α x e : ℝ) (h d : ℝ → ℝ) (s t : ℝ) :
    (arc α x e h d s t).re = (e^2 * Paper.scale α) * (s * Real.sqrt (d t)) ∧
    (arc α x e h d s t).im = (Paper.freq α x).im - (e^2 * Paper.scale α) * h t := by
  unfold arc localPoint
  simp only [← Complex.ofReal_pow]
  constructor <;> simp [Paper.freq,Paper.shift,-Complex.ofReal_pow] <;> ring

theorem Isola.oval {α x : ℝ} {S : Family} (ha : 0 < α) (H : Isola α x S) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), Oval α x e S := by
  obtain ⟨ν,L,D,B,C,r,a,b,h,d,_,_,_,_,_,_,_,_,hs,_⟩ := H
  filter_upwards [hs,eventually_mem_nhdsWithin] with e H hn
  obtain ⟨l,m,n,k,hc,ho,dc,hh,_⟩ := H
  have hsub : Icc (a e) (b e) ⊆ Icc (ν-2*L) (ν+2*L) := Icc_subset_Icc l.le k.le
  have hg := mul_pos (sq_pos_of_ne_zero (show e ≠ 0 from hn)) (Paper.scale_pos ha)
  let f := arc α x e (h e) (d e)
  have cont (s : ℝ) : ContinuousOn (f s) (Icc (a e) (b e)) := by
    have c := hc.mono hsub
    have g := dc.mono hsub
    unfold f arc localPoint Paper.shift
    fun_prop
  have inj (s w : ℝ) {t u : ℝ} (ht : t ∈ Icc (a e) (b e)) (hu : u ∈ Icc (a e) (b e))
      (he : f s t = f w u) : t = u := by
    have hi := congrArg Complex.im he
    unfold f at hi
    rw [(arc_parts _ _ _ _ _ _ _).2,(arc_parts _ _ _ _ _ _ _).2] at hi
    exact ho.injOn (hsub ht) (hsub hu) (mul_left_cancel₀ hg.ne' (by linarith only [hi]))
  have nn (t : ℝ) (ht : t ∈ Icc (a e) (b e)) : 0 ≤ d e t := by
    obtain ⟨_,pos,z,_⟩ := hh t (hsub ht)
    rcases ht.1.eq_or_lt with h'|h'
    · exact (z.mpr (.inl h'.symm)).ge
    rcases ht.2.eq_or_lt with k'|k'
    · exact (z.mpr (.inr k')).ge
    exact (pos.mpr ⟨h',k'⟩).le
  refine ⟨a e,b e,f 1,f (-1),m.trans n,cont 1,cont (-1),fun _ ht _ hu => inj 1 1 ht hu,
    fun _ ht _ hu => inj (-1) (-1) ht hu,?_,?_⟩
  · intro t ht u hu
    obtain ⟨_,_,hz,_⟩ := hh t (hsub ht)
    constructor
    · intro he
      have htu := inj _ _ ht hu he
      subst u
      have hr := congrArg Complex.re he
      unfold f at hr
      rw [(arc_parts _ _ _ _ _ _ _).1,(arc_parts _ _ _ _ _ _ _).1] at hr
      have hs := mul_left_cancel₀ hg.ne' hr
      exact ⟨rfl,hz.mp (by rw [← Real.sq_sqrt (nn t ht),show Real.sqrt (d e t) = 0 by linarith]; norm_num)⟩
    rintro ⟨rfl,ht'⟩
    simp [f,arc,hz.mpr ht']
  intro t ht
  obtain ⟨z,pos,_,eq⟩ := hh t (hsub ht)
  have eig (s : ℝ) (hs : s^2 = 1) :
      Eigen α (S.c e) (S.η e) (S.u e) (-x+t*e^2) (f s t) := by
    refine ((eq ((h e t:ℂ)+Complex.I*s*Real.sqrt (d e t))).mpr ?_).1
    rw [add_sub_cancel_left,mul_pow,mul_pow,Complex.I_sq,← Complex.ofReal_pow,hs,
      ← Complex.ofReal_pow,Real.sq_sqrt (nn t ht)]
    simp
  refine ⟨z,eig 1 (by norm_num),eig (-1) (by norm_num),?_,?_⟩
  · unfold f
    rw [(arc_parts _ _ _ _ _ _ _).1,(arc_parts _ _ _ _ _ _ _).1]
    ring
  · unfold f
    rw [(arc_parts _ _ _ _ _ _ _).1,one_mul,mul_pos_iff_of_pos_left hg,Real.sqrt_pos,pos]
end HPTBW.Physical
