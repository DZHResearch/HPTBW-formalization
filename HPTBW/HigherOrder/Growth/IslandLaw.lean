import HPTBW.HigherOrder.Operator.SchurSlope
import HPTBW.HigherOrder.Coupling.LeadingExtract
import HPTBW.HigherOrder.Operator.AllOpPhysical
import HPTBW.HigherOrder.Center.CenterMaximum

/-!
# From the coupling limit to a physical spectral window

See `PhysicalWindow` and `island`.
-/

noncomputable section
namespace HPTBW.AllOp
open Filter Topology Paper Five
open scoped ComplexConjugate
set_option maxHeartbeats 1200000
variable {p : ℕ} {a x : ℝ} {Y : YType}

def scalar (l : Col p a x Y 0) (r : Col p a x Y (-(p:ℤ))) :=
  Center.det (block l 0) (block r (-(p:ℤ))) (block l (-(p:ℤ)))

theorem scalar_iff (ha : 0 < a) (hx : 0 < x) (hY : Germ a Y)
    (l : Col p a x Y 0) (r : Col p a x Y (-(p:ℤ))) :
    ∀ᶠ u : RealPt in 𝓝 0, scalar l r (u.2.2,u.1,u.2.1) = 0 ↔ determinant l r (embed u) = 0 := by
  filter_upwards [symmetry ha hx hY l r (.inl rfl) (.inr rfl),regular_q ha hx p] with u he hn
  have h0 : Q x u 0 ≠ 0 := fun h => (hn _ h).2 (.inl rfl)
  have hp : Q x u (-(p:ℤ)) ≠ 0 := fun h => (hn _ h).2 (.inr rfl)
  change reduced l 0 (embed u) * reduced r (-(p:ℤ)) (embed u) -
    reduced l (-(p:ℤ)) (embed u)^2 = 0 ↔ _
  rw [sq,show reduced l (-(p:ℤ)) (embed u) * reduced l (-(p:ℤ)) (embed u) =
      reduced l (-(p:ℤ)) (embed u) * reduced r 0 (embed u) from congrArg (_ * ·) he,
    reduced_eq,reduced_eq,reduced_eq,reduced_eq,div_mul_div_comm,div_mul_div_comm,
    mul_comm (Q x u (-(p:ℤ))),← sub_div,div_eq_zero_iff]
  exact or_iff_left (mul_ne_zero h0 hp)

def coefficient (p : ℕ) (a x : ℝ) := Real.sqrt (1 / (-(slope a x x * slope a x (x+p))))

def betaAt (l : Col p a x Y 0) (z y : ℂ → ℂ) :=
  Center.beta (Center.shift z y (block l (-(p:ℤ))))

theorem beta_limit (ha : 0 < a) (hp : 4 ≤ p) (hY : Germ a Y)
    (l : Col p a (General.loc p a) Y 0) (r : Col p a (General.loc p a) Y (-(p:ℤ)))
    {z y : ℂ → ℂ} (hj : Center.Joint (block l 0) (block r (-(p:ℤ))) z y) :
    Tendsto (fun e => betaAt l z y e / e^p) (𝓝[≠] 0)
      (𝓝 (General.force (General.Leading.physical p a) p)) := by
  have hp' : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hx := (General.loc_spec hp' ha).1
  have hL := block_real ha hx hY l l (.inl rfl) (.inl rfl)
  have hR := block_real ha hx hY r r (.inr rfl) (.inr rfl)
  have hB := block_real ha hx hY l r (.inl rfl) (.inr rfl)
  have hr := hj.real hL hR
  let c : General.Leading.Path := {
    X := fun t => y t.1
    Z := fun t => z t.1
    aX := hj.ay.comp (f := fun t : Two => t.1) ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _)
    aZ := hj.az.comp (f := fun t : Two => t.1) ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _)
    x0 := hj.y0
    z0 := hj.z0
    realX := hr.mono fun _ h => (Complex.conj_eq_iff_re.mp h.2).symm }
  apply c.coupling_limit l ha hp hY
  have ht : Tendsto (fun e : ℝ => ((0:ℂ),e,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
  filter_upwards [ht.eventually (hj.reflects_shift hL hR hB)] with e h
  have hc : conj (Center.shift z y (block l (-(p:ℤ))) (0,e,0)) =
      Center.shift z y (block l (-(p:ℤ))) (0,e,0) := by
    simpa [Morse.rp] using h.symm
  unfold betaAt Center.beta
  rw [Complex.conj_eq_iff_re.mp hc]
  simp only [General.Leading.Path.residual,General.Leading.Path.qi,General.Leading.Path.atPt,
    c,Center.shift,Function.comp_apply,Center.offset,zero_add,block,reduced,
    Complex.ofReal_add,Complex.ofReal_natCast,Int.cast_neg,Int.cast_natCast,sub_neg_eq_add]
  ring

def PhysicalWindow (a x : ℝ) (S : Physical.Family) (f : Center.Entry) (Y : YType) : Prop :=
  ∀ᶠ u : RealPt in 𝓝 0,
    Zone (zoneMu (-(x+u.2.1))) ∧
    (f (u.2.2,u.1,u.2.1) = 0 ↔ Physical.Eigen a (S.c u.1) (S.η u.1) (S.u u.1)
      (zoneMu (-(x+u.2.1))) (lam a x Y (embed u)))

theorem island (ha : 0 < a) (hp : 4 ≤ p) :
    let x := General.loc p a
    (∃ S, Physical.Stokes a S) ∧ 0 < coefficient p a x ∧
    ∃ (Y : YType) (_ : Germ a Y) (l : Col p a x Y 0) (r : Col p a x Y (-(p:ℤ)))
        (z y : ℂ → ℂ) (G : ℝ → ℝ),
      Center.Joint (block l 0) (block r (-(p:ℤ))) z y ∧
      Tendsto G (𝓝 0) (𝓝 (coefficient p a x)) ∧
      Center.Attains (scalar l r) (fun e => |betaAt l z y e| * G e) ∧
      ∀ S, Physical.Stokes a S → PhysicalWindow a x S (scalar l r) Y := by
  intro x
  have hp' : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
  obtain ⟨hx,he⟩ := General.loc_spec hp' ha
  obtain ⟨hs,Y,hY,l,r,h⟩ := physical_reduction ha hp'
  have s := crossing ha hx hp' he l r
  obtain ⟨z,y,hj,G,hG,hM⟩ := s.attained
    (block_real ha hx hY l l (.inl rfl) (.inl rfl))
    (block_real ha hx hY r r (.inr rfl) (.inr rfl))
    (block_real ha hx hY l r (.inl rfl) (.inr rfl))
  refine ⟨hs,Real.sqrt_pos.mpr (one_div_pos.mpr (neg_pos.mpr s.sign)),
    Y,hY,l,r,z,y,G,hj,hG,hM,?_⟩
  intro S hS
  filter_upwards [h S hS,scalar_iff ha hx hY l r] with u hu h'
  exact ⟨hu.1,h'.trans hu.2.1⟩

end HPTBW.AllOp
