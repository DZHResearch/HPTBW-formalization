import HPTBW.Instability.Quadratic.Transfer
import HPTBW.Stokes.Harmonic

/-!
# Sufficient block conditions for instability

See `Realization` and `sufficient`.
-/

noncomputable section
namespace HPTBW.Paper

/-- Open construction problem for the actual nonzero-amplitude pencil.
Neither this proposition nor the non-vacuity of Branch is taken as an axiom. -/
def HasBlocks (α x : ℝ) (S : Stokes) : Prop :=
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X)
    (L : Blocks X) (a d : ℝ),
    Nonempty (Chart α x (drift α x a d) S X L) ∧
    (∀ z : ℂ, L.Regular (0,z)) ∧
    (∀ z : ℂ, L.reduced (0,z) Blocks.e₁ =
      ((↑(a + drift α x a d * (-1 + deriv (wave α) (x+2))) : ℂ)-z,(physicalM α x:ℂ))) ∧
    (∀ z : ℂ, L.reduced (0,z) Blocks.e₂ =
      ((physicalN α x:ℂ),(↑(d + drift α x a d * (-1 - deriv (wave α) x)) : ℂ)-z))

theorem instability_of_blocks {α x : ℝ} {S : Stokes}
    (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2)
    (he : wave α x + wave α (x+2) = 2)
    (h : HasBlocks α x S) : Instability α S := by
  obtain ⟨y,hy,_,hey,_,_,_,_,hs⟩ := physical_signs ha
  have eq : x = y := resonance_unique ha hx hy he hey
  subst y
  obtain ⟨X,i,j,k,L,a,d,⟨C⟩,hreg,hn,hm⟩ := h
  exact transfer ha hx hx' he hs C hreg hn hm

def Existence : Prop := ∀ α : ℝ, 0 < α → ∃ S, Branch α S
def Realization : Prop := ∀ (α x : ℝ) (S : Stokes), 0 < α → Branch α S →
  0 < x → x < 1/2 → wave α x + wave α (x+2) = 2 → HasBlocks α x S

/-- Conditional assembly, not a proof of P1 without inputs. -/
theorem sufficient (hex : Existence) (hreal : Realization) : P1 := by
  intro α ha
  refine ⟨hex α ha, ?_⟩
  intro S hS
  obtain ⟨x,hx,hx',he,_⟩ := resonance ha
  exact instability_of_blocks ha hx hx' he (hreal α x S ha hS hx hx' he)
end HPTBW.Paper
