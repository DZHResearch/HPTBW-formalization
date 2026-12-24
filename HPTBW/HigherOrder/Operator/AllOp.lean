import HPTBW.HigherOrder.Operator.AllOpSchur
import HPTBW.HigherOrder.Operator.AllOpResidual
import HPTBW.Physical

/-! Full local Bloch spectral equivalence for every integer separation.
The real detuning and complex spectral shift vary independently. -/
noncomputable section
open Filter Topology
namespace HPTBW.AllOp
open Paper Five

theorem reduction {a x : ℝ} {p : ℕ} {Y : YType}
    (ha : 0 < a) (hx : 0 < x) (hp : 1 < (p:ℝ))
    (hr : wave a x + wave a (x+p) = p) (hY : Germ a Y) :
    ∃ l : Col p a x Y 0, ∃ r : Col p a x Y (-(p:ℤ)),
      ∀ᶠ u : RealPt in 𝓝 0, determinant l r (embed u) = 0 ↔
        Paper.Eigen a (stokes a Y) u.1 (-(x+u.2.1)) (lam a x Y (embed u)) := by
  obtain ⟨F⟩ := pencil_exists ha hx hp hr hY
  obtain ⟨l,hl⟩ := column F 0 (Or.inl rfl)
  obtain ⟨r,hr'⟩ := column F (-(p:ℤ)) (Or.inr rfl)
  refine ⟨l,r,?_⟩
  have hu : ∀ᶠ u : Point in 𝓝 0, IsUnit (border p (F.T u)) :=
    (border_an F.an p).continuousAt.eventually (Units.isOpen.eventually_mem F.unit)
  have hc : ContinuousAt (C Y) 0 :=
    continuousAt_const.add (continuousAt_id.mul hY.1.continuousAt.fst)
  have hc' := hc.eventually_ne (show C Y 0 ≠ 0 by simp [C])
  have hfreq : Continuous (freq a x) := by unfold freq; fun_prop
  have hf := hfreq.continuousAt.eventually_ne (show freq a x 0 ≠ 0 by
    simpa only [freq,Prod.snd_zero,add_zero] using
      Complex.ofReal_ne_zero.mpr (add_pos hx (wave_pos ha hx)).ne')
  have hfst : Tendsto (fun u : RealPt => u.1) (𝓝 0) (𝓝 0) :=
    continuous_fst.continuousAt.tendsto
  have hcoe : Tendsto (fun e : ℝ => (e:ℂ)) (𝓝 0) (𝓝 (0:ℂ)) := by
    simpa using Complex.continuous_ofReal.tendsto (0:ℝ)
  filter_upwards [F.eqn,embed_lim.eventually hu,embed_lim.eventually hl,embed_lim.eventually hr',
    embed_lim.eventually hf,hfst.eventually (hcoe.eventually hc'),hfst.eventually hY.2.2.2,
    hfst.eventually (hY.branch ha).2.2.2.2] with u hF hU hL hR hν hC hy hS
  have he := identify ha hy hC hF
  have hspeed : speedN a Y (embed u) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (carrier_c₀_pos ha).ne') hC
  have hne : lam a x Y (embed u) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (scale_pos ha).ne')) hC) hν
  simp only [determinant,entry,hL.2,hR.2]
  constructor
  · intro h
    exact eigen_of_zero hspeed he (schur_zero hp hL.1 hR.1 h)
  · intro h
    by_contra hn
    exact obstruction ha hS hspeed hne h he (schur_ne hU hL.1 hR.1 hn)

end HPTBW.AllOp
