import HPTBW.HigherOrder.Isola.ArcWindow

/-! The closed arcs in the original spectral plane. The degenerate
interval is allowed, and then the two images are the same singleton. -/
noncomputable section
namespace HPTBW.Arc
open Filter Topology Set Island AllOp
open scoped ComplexConjugate
set_option maxHeartbeats 1500000

def Loop (l h : ℝ) (U V : ℝ → ℂ) : Prop :=
  ContinuousOn U (Icc l h) ∧ ContinuousOn V (Icc l h) ∧
  InjOn U (Icc l h) ∧ InjOn V (Icc l h) ∧
  (∀ t ∈ Icc l h, V t = -conj (U t) ∧ (0 < (U t).re ↔ t ∈ Ioo l h)) ∧
  ∀ t ∈ Icc l h, ∀ s ∈ Icc l h, U t = V s ↔ t = s ∧ (t = l ∨ t = h)

def graph (a x c A e : ℝ) (u : Plane → ℂ) (t : ℝ) :=
  frequency a x c (u (e,t) + A)

theorem Window.loop {a x r δ e : ℝ} {S : Physical.Family} {A D lo hi : ℝ → ℝ}
    {u v : Plane → ℂ} (hw : Window a x S A D lo hi u v r δ e)
    (ha : 0 < a) (hs : InjOn (fun t => u (e,t)) (Icc (lo e) (hi e))) :
    Loop (lo e) (hi e) (graph a x (S.c e) (A e) e u) (graph a x (S.c e) (A e) e v) := by
  obtain ⟨hc,hl,_,hh,hu,hv,hp⟩ := hw
  let F : ℂ → ℂ := fun z => frequency a x (S.c e) (z + A e)
  have hF : Function.Injective F := by
    intro z z' hz
    have hn : -Complex.I * ((a*S.c e:ℝ):ℂ) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr (mul_pos ha hc).ne')
    exact add_right_cancel (add_left_cancel (mul_left_cancel₀ hn hz))
  have hC : Continuous F := by unfold F frequency; fun_prop
  have hsub : Icc (lo e) (hi e) ⊆ Icc (-δ) δ := Icc_subset_Icc hl.le hh.le
  have pair (t : ℝ) (h : t ∈ Icc (lo e) (hi e)) := (hp t (hsub h)).2.2.2.1
  have hcj (t : ℝ) (h : t ∈ Icc (lo e) (hi e)) : v (e,t) = conj (u (e,t)) :=
    (pair t h).2.2.2.2 h
  refine ⟨hC.comp_continuousOn (hu.mono hsub),hC.comp_continuousOn (hv.mono hsub),
    fun t ht s hs' he => hs ht hs' (hF he),?_,?_,?_⟩
  · intro t ht s hs' he
    have h : v (e,t) = v (e,s) := hF he
    rw [hcj t ht,hcj s hs'] at h
    exact hs ht hs' ((starRingEnd ℂ).injective h)
  · intro t ht
    constructor
    · simp [graph,frequency,hcj t ht]
    · unfold graph
      rw [frequency_re,mul_pos_iff_of_pos_left (mul_pos ha hc)]
      simpa using (pair t ht).2.2.1
  · intro t ht s hs'
    change F (u (e,t)) = F (v (e,s)) ↔ _
    rw [hF.eq_iff]
    constructor
    · intro he
      have eq : u (e,s) = v (e,s) := by
        have h₁ := (pair t ht).1
        rw [he,(pair s hs').2.1] at h₁
        have h₀ : (u (e,s)).im = 0 := le_antisymm (neg_nonneg.mp h₁) (pair s hs').1
        rw [hcj s hs',Complex.conj_eq_iff_im.mpr h₀]
      exact ⟨hs ht hs' (he.trans eq.symm),(pair t ht).2.2.2.1.mp
        (by rw [show t = s from hs ht hs' (he.trans eq.symm)]; exact eq)⟩
    · rintro ⟨rfl,h⟩
      exact (pair t ht).2.2.2.1.mpr h
end HPTBW.Arc
