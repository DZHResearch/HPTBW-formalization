import HPTBW.Direct
import HPTBW.Indirect
import HPTBW.Extend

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
theorem germ_blocks : GermBlocks := by
  intro α x Y ha hY hx hx' hr
  obtain ⟨A,D,hvia⟩ := indirect_rows ha hx hx' hr
  let ρ := slopeA x (wave α x)
  let σ := slopeB x (wave α x)
  let a := directDiag α (x+2) ρ + A
  let d := directDiag α x σ + D
  let ν := drift α x a d
  obtain ⟨F⟩ := full_pencil ha hx hx' hY ν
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
  refine ⟨W × W, inferInstance, inferInstance, inferInstance, P.blocks, a, d,
    ⟨F.chart ha hx hx' hr⟩, P.regular, ?_, ?_⟩
  · intro z
    simpa only [Blocks.e₁, mul_one, mul_zero, zero_add, add_zero] using cols z Blocks.e₁
  · intro z
    simpa only [Blocks.e₂, mul_one, mul_zero, zero_add, add_zero] using cols z Blocks.e₂

/-- Every positive depth admits a small branch, and every such branch
has a two-sided, order-two unstable Bloch eigenvalue in the original units. -/
theorem p1 : P1 := of_germ_blocks germ_blocks

end HPTBW.Paper
