import HPTBW.Instability.Quadratic.Direct
import HPTBW.Instability.Quadratic.Indirect
import HPTBW.Instability.Quadratic.Extend

/-! Assembly for the original all-branches instability statement. -/
noncomputable section
namespace HPTBW.Paper
open FullPencil

private theorem coupling_sum (α x q ρ σ : ℝ) :
    directOff α q ρ σ + indirect q ρ (midResponse α x σ) =
      modeCoupling x (wave α x) (scaledK α (x+1)) (harmonicE α)
        (harmonicE α - 1/4) q ρ σ := by
  dsimp only [directOff, indirect, midResponse, modeCoupling]
  ring

/-- The real diagonal offsets are determined before selecting the detuning.
The two off-diagonal entries include the common intermediate mode −1. -/
theorem realized_columns {α x : ℝ} {Y : ℂ → Data.Jet W}
    (ha : 0 < α) (hY : Germ α Y) (hx : 0 < x) (hx' : x < 1/2)
    (hr : wave α x + wave α (x+2) = 2) :
    ∃ (a d : ℝ) (F : FullPencil α x (drift α x a d) Y),
      (∀ z : ℂ, AnalyticAt ℂ F.M (0,z)) ∧
      (∀ z : ℂ, (F.data ha hx hx' hr).blocks.reduced (0,z) Blocks.e₁ =
        ((↑(a + drift α x a d * (-1 + deriv (wave α) (x+2))) : ℂ)-z,(physicalM α x:ℂ))) ∧
      (∀ z : ℂ, (F.data ha hx hx' hr).blocks.reduced (0,z) Blocks.e₂ =
        ((physicalN α x:ℂ),(↑(d + drift α x a d * (-1 - deriv (wave α) x)) : ℂ)-z)) := by
  obtain ⟨A,D,hvia⟩ := indirect_rows ha hx hx' hr
  let ρ := slopeA x (wave α x)
  let σ := slopeB x (wave α x)
  let a := directDiag α (x+2) ρ + A
  let d := directDiag α x σ + D
  let ν := drift α x a d
  obtain ⟨F,hF⟩ := analytic_pencil ha hx hx' hY ν
  let P := F.data ha hx hx' hr
  have hn : physicalN α x = directOff α (x+2) ρ σ +
      indirect (x+2) ρ (midResponse α x σ) := (coupling_sum α x (x+2) ρ σ).symm
  have hm : physicalM α x = directOff α x σ ρ +
      indirect x σ (midResponse α x ρ) := (coupling_sum α x x σ ρ).symm
  have cols (z : ℂ) (v : Two) : P.blocks.reduced (0,z) v =
      ((((a+ν*(-1+deriv (wave α) (x+2)):ℝ):ℂ)-z)*v.1 + (physicalN α x:ℂ)*v.2,
        (physicalM α x:ℂ)*v.1 + (((d+ν*(-1-deriv (wave α) x):ℝ):ℂ)-z)*v.2) := by
    obtain ⟨u,hu,h⟩ := F.correction ha hx hx' hr v
    rw [h, map_sub, map_sub, F.direct ha hx hr, hvia v u hu, hn, hm]
    apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub, a,d,ρ,σ,Complex.ofReal_add] <;> ring
  refine ⟨a,d,F,hF,?_,?_⟩
  · intro z
    simpa only [Blocks.e₁, mul_one, mul_zero, zero_add, add_zero] using cols z Blocks.e₁
  · intro z
    simpa only [Blocks.e₂, mul_one, mul_zero, zero_add, add_zero] using cols z Blocks.e₂

theorem germ_blocks : GermBlocks := by
  intro α x Y ha hY hx hx' hr
  obtain ⟨a,d,F,_,hn,hm⟩ := realized_columns ha hY hx hx' hr
  let P := F.data ha hx hx' hr
  exact ⟨W × W, inferInstance, inferInstance, inferInstance, P.blocks, a, d,
    ⟨F.chart ha hx hx' hr⟩, P.regular, hn, hm⟩

/-- Every positive depth admits a small branch, and every such branch
has a two-sided, order-two unstable Bloch eigenvalue in the original units. -/
theorem p1 : P1 := of_germ_blocks germ_blocks

end HPTBW.Paper
