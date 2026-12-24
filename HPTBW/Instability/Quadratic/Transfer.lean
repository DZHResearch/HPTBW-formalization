import HPTBW.Analysis.Split
import HPTBW.Foundations.Collision
import HPTBW.Instability.Quadratic.Limits

/-!
# Detuning and transfer of the reduced spectral root

See `Chart` and `transfer`.
-/

noncomputable section
open Filter Topology
namespace HPTBW.Paper

def shift (α : ℝ) (z : ℂ) : ℂ := -Complex.I * (scale α : ℂ) * z

def drift (α x a d : ℝ) : ℝ :=
  (d-a)/((-1 + deriv (wave α) (x+2))-(-1 - deriv (wave α) x))

theorem drift_eq {α x : ℝ} (ha : 0 < α) (hx : 0 < x) (a d : ℝ) :
    a + drift α x a d * (-1 + deriv (wave α) (x+2)) =
    d + drift α x a d * (-1 - deriv (wave α) x) := by
  have hh := detuning_pos ha hx
  have h : drift α x a d * ((-1 + deriv (wave α) (x+2))-(-1 - deriv (wave α) x)) = d-a :=
    div_mul_cancel₀ _ hh.ne'
  linarith

/-- A factorization identity for the entire (untruncated) Fourier pencil,
not a hypothesis of an eigenpair. The synthesis maps may incorporate
the fixed inverse of the zero-amplitude complementary block. The output
map restores the physical factor i g (x − j − ν ε²) at each parameter. -/
structure Chart (α x ν : ℝ) (S : Stokes) (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] (L : Blocks X) where
  synth : Two → X → Vector
  out : ℝ × ℂ → Two × X → Vector
  out_zero : ∀ p, out p 0 = 0
  domain : ∀ v w, H1 (synth v w)
  recover : ∀ v w, synth v w = 0 → v = 0
  factor : ∀ z₀ : ℂ, ∀ᶠ p in 𝓝 ((0:ℝ),z₀), ∀ v w,
    linearized α S p.1 (-x+ν*p.1^2) (synth v w) -
       (freq α x + (p.1:ℂ)^2 * shift α p.2) • synth v w =
       out p (L.row ((p.1:ℂ),p.2) v w)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

theorem transfer {α x a b c d : ℝ} {S : Stokes} {L : Blocks X}
    (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2)
    (he : wave α x + wave α (x+2) = 2)
    (hs : b*c < 0)
    (C : Chart α x (drift α x a d) S X L)
    (hreg : ∀ z : ℂ, L.Regular (0,z))
    (hn : ∀ z : ℂ, L.reduced (0,z) Blocks.e₁ =
      ((↑(a + drift α x a d * (-1 + deriv (wave α) (x+2))) : ℂ)-z,(c:ℂ)))
    (hm : ∀ z : ℂ, L.reduced (0,z) Blocks.e₂ =
      ((b:ℂ),(↑(d + drift α x a d * (-1 - deriv (wave α) x)) : ℂ)-z)) :
    Instability α S := by
  let ν := drift α x a d
  let δ := a + ν * (-1 + deriv (wave α) (x+2))
  have hm' : ∀ z : ℂ, L.reduced (0,z) Blocks.e₂ = ((b:ℂ),δ-z) := by
    intro z
    rw [hm, ← drift_eq ha hx]
  obtain ⟨r,hr,hr0,hrow⟩ := L.complex_split δ b c hs (hreg _) hn hm'
  have ht : Tendsto (fun e : ℝ => (e:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto (0:ℝ))
  have htr : Tendsto (fun e : ℝ => r (e:ℂ)) (𝓝 0) (𝓝 (r 0)) := hr.tendsto.comp ht
  let f : ℝ → ℂ := fun e => shift α (r (e:ℂ))
  have hf : ContinuousAt f 0 := by
    unfold f shift
    apply ContinuousAt.const_mul
    simpa [ContinuousAt] using htr
  have hp : 0 < (f 0).re := by
    have hh : 0 < (Blocks.root δ b c).im := Blocks.root_im hs
    simpa [f,shift,hr0] using mul_pos (scale_pos ha) hh
  apply finish (μ₂ := ν) (collision ha hx hx' he) (by linarith) hf hp
  have ht' : Tendsto (fun e : ℝ => (e,r (e:ℂ))) (𝓝 0) (𝓝 ((0:ℝ),r 0)) :=
    tendsto_id.prodMk_nhds htr
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [ht.eventually hrow, ht'.eventually (C.factor (r 0))] with e hk hc
  obtain ⟨v,w,hv,hw⟩ := hk
  refine ⟨C.synth v w,C.domain v w,fun h => hv (C.recover v w h),?_⟩
  have eq := hc v w
  rw [hw, C.out_zero] at eq
  exact sub_eq_zero.mp eq
end HPTBW.Paper
