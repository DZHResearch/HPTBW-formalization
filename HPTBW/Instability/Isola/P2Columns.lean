import HPTBW.Instability.Isola.P2Symbols
import HPTBW.Instability.Isola.P2Kernel
import HPTBW.Instability.Quadratic.Growth

/-!
# Initial values of the two columns

See `rs` and `initial`.
-/

noncomputable section
open Filter Topology
namespace HPTBW.Paper.Moving.Symbols
open FullPencil Island
variable {α x : ℝ} {Y : ℂ → Data.Jet W} (S : Symbols α x)
  (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2)
  (hr : wave α x + wave α (x+2) = 2) (hY : Germ α Y) (F : FullPencil α x 0 Y)
private theorem coupling_sum (α x q ρ σ : ℝ) :
    directOff α q ρ σ + indirect q ρ (midResponse α x σ) =
      modeCoupling x (wave α x) (scaledK α (x+1)) (harmonicE α)
        (harmonicE α - 1/4) q ρ σ := by
  dsimp only [directOff, indirect, midResponse, modeCoupling]
  ring


include hx in
theorem rs (v : Two) :
    let P := (S.family ha hx hx' hr hY F).P
    P.R (P.S v) = v := by
  have h₁ := Complex.ofReal_ne_zero.mpr (show x+2 ≠ 0 by positivity)
  have h₂ := Complex.ofReal_ne_zero.mpr hx.ne'
  exact Prod.ext (mul_inv_cancel_left₀ (neg_ne_zero.mpr h₁) v.1)
    (mul_inv_cancel_left₀ (neg_ne_zero.mpr h₂) v.2)

theorem initial :
    let f := S.family ha hx hx' hr hY F
    ∃ a d : ℝ, ∀ (t : ℝ) (v : Two),
      f.small (0,t) (fullN.comp (V α x)) v =
        (((a+t*(-1+deriv (wave α) (x+2)):ℝ):ℂ)*v.1 + (physicalN α x:ℂ)*v.2,
         (physicalM α x:ℂ)*v.1 + ((d+t*(-1-deriv (wave α) x):ℝ):ℂ)*v.2) := by
  intro f
  obtain ⟨A,D,hvia⟩ := indirect_rows ha hx hx' hr
  let ρ := slopeA x (wave α x)
  let σ := slopeB x (wave α x)
  let a := directDiag α (x+2) ρ + A
  let d := directDiag α x σ + D
  have hn : physicalN α x = directOff α (x+2) ρ σ +
      indirect (x+2) ρ (midResponse α x σ) := (coupling_sum α x (x+2) ρ σ).symm
  have hm : physicalM α x = directOff α x σ ρ +
      indirect x σ (midResponse α x ρ) := (coupling_sum α x x σ ρ).symm

  refine ⟨a,d,?_⟩
  intro t v
  obtain ⟨Ft⟩ := full_pencil ha hx hx' hY t
  let u := -(f.W (fullN (V α x v)))
  have hu : ∀ j : ℤ, ((x-j:ℝ):ℂ)⁻¹ • pencil α x j (pairAt u j) =
      pairAt (fullN (V α x v)) j := by
    have h : f.P.T u = fullN (V α x v) := by
      rw [show u = -_ from rfl, map_neg,(f.W_spec _).2,neg_neg,f.P.Q_apply]
      have hj : f.P.J (fullN (V α x v)) = 0 := f.P.jnv v
      rw [hj,map_zero,sub_zero]
    intro j
    rw [← F.base]
    exact congrArg (fun w => pairAt w j) h
  have h0 : Island.Family.atScale (0,t) = 0 := by simp [Island.Family.atScale]
  have hz : f.R (fullN (V α x v)) = 0 := by
    change f.P.R (f.P.J (f.P.N (f.P.V v))) = 0
    rw [f.P.jnv,map_zero]
  have he : f.small (0,t) (fullN.comp (V α x)) v =
      rows x (J α x (Ft.M (0,0) (V α x v) - fullN u)) := by
    rw [← S.rowZero ha hx hx' hY t Ft]
    change f.small (0,t) (fullN.comp (V α x)) v =
      f.R (((t:ℂ) • f.D 0 + f.M 0) (f.P.V v) - f.P.N u)
    simp only [Island.Family.small,Island.Family.step,h0,Island.Family.U,Prod.fst_zero,
      Prod.snd_zero,zero_smul,add_zero,ContinuousLinearMap.comp_apply,add_apply,smul_apply,
      hz,map_zero,u,map_neg,sub_neg_eq_add,add_assoc]
  rw [he,map_sub,map_sub,Ft.direct ha hx hr,hvia v u hu,hn,hm]
  apply Prod.ext <;> simp only [Prod.fst_sub,Prod.snd_sub,a,d,ρ,σ,Complex.ofReal_add] <;> ring

end HPTBW.Paper.Moving.Symbols
