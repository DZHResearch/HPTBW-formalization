import HPTBW.Stokes.Existence
import HPTBW.Stokes.Uniqueness

/-!
# Transfer of instability by local branch uniqueness

See `GermBlocks` and `of_germ_blocks`.
-/

open Filter Topology
namespace HPTBW.Paper

theorem extend {α : ℝ} {S T : Stokes} (ha : 0 < α) (hs : Branch α S)
    (ht : Branch α T) (hi : Instability α T) : Instability α S := by
  obtain ⟨a,b,c,d,μ,Λ,hc,hd,h₁,h₂,h₃,r,hr,h⟩ := hi
  obtain ⟨s,hs',heq⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (local_unique ha hs ht))
  refine ⟨a,b,c,d,μ,Λ,hc,hd,h₁,h₂,h₃,min r s,lt_min hr hs',?_⟩
  intro e hp he
  obtain ⟨hz,hpos,v,hv,hn,hw⟩ := h e hp (lt_min_iff.mp he).1
  obtain ⟨hη,hu,hspeed⟩ := heq (y := e)
    (by simpa [Real.dist_eq] using (lt_min_iff.mp he).2) (abs_pos.mp hp)
  refine ⟨hz,hpos,v,hv,hn,?_⟩
  rw [← hw]
  funext j
  simp only [linearized,hη,hu,hspeed]

def GermBlocks : Prop := ∀ (α x : ℝ) (Y : ℂ → Data.Jet W), 0 < α → Germ α Y →
  0 < x → x < 1/2 → wave α x + wave α (x+2) = 2 → HasBlocks α x (stokes α Y)

theorem of_germ_blocks (hb : GermBlocks) : P1 := by
  intro α ha
  obtain ⟨Y,hY⟩ := symmetric_germ ha
  have ht := Germ.branch hY ha
  obtain ⟨x,hx,hx',he,_⟩ := resonance ha
  refine ⟨⟨_,ht⟩, fun S hs => extend ha hs ht ?_⟩
  exact instability_of_blocks ha hx hx' he (hb α x Y ha hY hx hx' he)
end HPTBW.Paper
