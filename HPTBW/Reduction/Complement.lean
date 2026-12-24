import HPTBW.Reduction.Gap
import HPTBW.Instability.Quadratic.Endpoints
import HPTBW.Foundations.Fourier
import HPTBW.Foundations.Collision

/-!
# Inversion away from the resonant modes

The projection removes the resonant pair. The inverse constructed here
acts on the remaining subspace, not on the full singular problem.
-/

noncomputable section
namespace HPTBW.Paper

def Qspace (α x : ℝ) (u : Vector) : Prop :=
  (slopeA x (wave α x):ℂ)*(u (-2)).1 + (u (-2)).2 = 0 ∧
  (slopeB x (wave α x):ℂ)*(u 0).1 + (u 0).2 = 0

def P₀ (α x : ℝ) (u : Vector) : Vector := fun j => pencil α x j (u j)

def rescale (α : ℝ) (u : Vector) : Vector :=
  fun j => ((u j).1,(c₀ α:ℂ)*(u j).2)

theorem rescale_id {α x : ℝ} {S : Stokes} (ha : 0 < α) (hS : Branch α S)
    (u : Vector) :
    linearized α S 0 (-x) (rescale α u) - freq α x • rescale α u =
      (Complex.I * (scale α:ℂ)) • rescale α (P₀ α x u) := by
  have ht := tanh_pos ha
  have htc : (Real.tanh α:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hs : (scale α:ℂ) * (c₀ α:ℂ) = Real.tanh α := by
    have h : scale α * c₀ α = Real.tanh α := by
      unfold scale c₀
      rw [mul_assoc, ← sq, Real.sq_sqrt (div_pos ht ha).le]
      field_simp
    exact_mod_cast h
  funext j
  rw [Pi.sub_apply,hS.linearized_zero]
  have hq : (j:ℝ) + -x = -(x - j) := by ring
  simp only [hq, Pi.smul_apply, Prod.smul_mk, Prod.mk_sub_mk, P₀, pencil,
    rescale, freq, smul_eq_mul, mul_neg, Real.tanh_neg]
  apply Prod.ext
  · simp only [scale]
    push_cast
    ring
  · dsimp only
    push_cast
    push_cast at hs htc
    have he : (α:ℂ) * (c₀ α:ℂ) = (scale α:ℂ) := by simp [scale]
    field_simp
    rw [← hs]
    rw [← he]
    ring

theorem maps_Q {α x : ℝ} (ha : 0 < α) (hx : 0 < x)
    (hr : wave α x + wave α (x+2) = 2) (u : Vector) :
    Qspace α x (P₀ α x u) := by
  obtain ⟨hn,hm⟩ := endpoints ha hx hr
  exact ⟨hn.2.2.2.1 _,hm.2.2.2.1 _⟩

/-- The exact, infinite sequence-space complement inverse gains one derivative.
The exceptional modes retain the non-resonant line of each two-dimensional block. -/
theorem complement_inverse {α x : ℝ} (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2)
    (hr : wave α x + wave α (x+2) = 2)
    {f : Vector} (hf : L2 f) (hq : Qspace α x f) :
    ∃! u : Vector, H1 u ∧ Qspace α x u ∧ P₀ α x u = f := by
  obtain ⟨hn,hm⟩ := endpoints ha hx hr
  obtain ⟨vn,⟨hn₁,hn₂⟩,hn₃⟩ := hn.2.2.2.2 _ hq.1
  obtain ⟨vm,⟨hm₁,hm₂⟩,hm₃⟩ := hm.2.2.2.2 _ hq.2
  let u : Vector := fun j => if j = 0 then vm else if j = -2 then vn else blockInv α x j (f j)
  obtain ⟨C,_,hb⟩ := blockInv_bound ha hx hx' hr
  have hu : H1 u := by
    apply h1_of_inverse_bound (C := C) hf
    intro j hj hk
    simpa only [u,ite_eq_right hj,ite_eq_right hk] using hb j hj hk (f j)
  refine ⟨u,⟨hu,?_,?_⟩,?_⟩
  · simp [Qspace,u,hm₂,hn₂]
  · funext j
    by_cases hj : j = 0
    · subst j; simpa [P₀,u] using hm₁
    by_cases hk : j = -2
    · subst j; simpa [P₀,u] using hn₁
    simp only [P₀,u,ite_eq_right hj,ite_eq_right hk]
    exact shiftedBlock_blockInv ha hx hx' hr j hj hk _
  · rintro w ⟨_,hw,he⟩
    funext j
    have hjw : pencil α x j (w j) = f j := congrFun he j
    by_cases hj : j = 0
    · subst j
      simpa [u] using hm₃ (w 0) ⟨hjw,hw.2⟩
    by_cases hk : j = -2
    · subst j
      simpa [u] using hn₃ (w (-2)) ⟨hjw,hw.1⟩
    simp only [u,ite_eq_right hj,ite_eq_right hk,← hjw]
    exact (blockInv_shiftedBlock ha hx hx' hr j hj hk _).symm

end HPTBW.Paper
