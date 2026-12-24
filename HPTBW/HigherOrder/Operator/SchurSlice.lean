import HPTBW.HigherOrder.Operator.SchurSym
import HPTBW.HigherOrder.Center.CenterCrossing
import HPTBW.HigherOrder.Center.CenterReflection
import HPTBW.Instability.SixthOrder.SixJac

/-!
# Real slices of the reduced block

See `flat` and `flat_block`.
-/
noncomputable section
namespace HPTBW.AllOp
open Filter Topology Paper Five Morse
set_option maxHeartbeats 1200000

variable {p : ℕ} {a x : ℝ} {Y : YType} {k : ℤ}
def block (c : Col p a x Y k) (j : ℤ) (u : Morse.X) :=
  reduced c j (u.2.1,u.2.2,u.1)

theorem block_an (c : Col p a x Y k) {j : ℤ} (hj : 0 < x-j) : AnalyticAt ℂ (block c j) 0 := by
  let f : X → Point := fun u => (u.2.1,u.2.2,u.1)
  have hs : AnalyticAt ℂ (fun u : X => u.2) 0 :=
    (ContinuousLinearMap.snd ℂ ℂ P).analyticAt _
  have h1 : AnalyticAt ℂ (fun u : X => u.1) 0 :=
    (ContinuousLinearMap.fst ℂ ℂ P).analyticAt _
  have h2 : AnalyticAt ℂ (fun u : X => u.2.1) 0 :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp hs
  have h3 : AnalyticAt ℂ (fun u : X => u.2.2) 0 :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp hs
  have hf : AnalyticAt ℂ f 0 := h2.prod (h3.prod h1)
  let L : W →L[ℂ] ℂ := (wt j : ℂ)⁻¹ • lp.evalCLM ℂ (fun _ : ℤ => ℂ) 1 j
  have he : ∀ v : W, unpack v j = L v := by
    intro v
    change v j / (wt j:ℂ) = (wt j:ℂ)⁻¹ * v j
    rw [div_eq_mul_inv,mul_comm]
  have hr : AnalyticAt ℂ (fun u => c.R (f u)) 0 := (show AnalyticAt ℂ c.R (f 0) from c.aR).comp hf
  unfold block reduced entry
  simp only [he]
  exact (((L.analyticAt _).comp hr).mul analyticAt_const).div
    ((analyticAt_const.add h3).sub analyticAt_const)
    (by simpa only [Prod.snd_zero,add_zero,Complex.ofReal_sub,Complex.ofReal_intCast]
      using Complex.ofReal_ne_zero.mpr hj.ne')

theorem block_real (ha : 0 < a) (hx : 0 < x) (hy : Germ a Y)
    {l : ℤ} (A : Col p a x Y k) (B : Col p a x Y l)
    (hk : k = 0 ∨ k = -(p:ℤ)) (hl : l = 0 ∨ l = -(p:ℤ)) :
    Center.RealGerm (block A l) := by
  have h : 0 < x-l := by rcases hl with rfl|rfl <;> push_cast <;> linarith
  exact Center.realGerm (block_an A h) (real_reduced ha hx hy A B hk hl)

def flat (a x q z y : ℝ) := scaledK a (q+y) - (1-(x+wave a x+z)/(q+y))^2

theorem flat_block (ha : 0 < a) (c : Col p a x Y k) {j : ℤ} (hj : 0 < x-j)
    (hr : j = 0 ∨ j = -(p:ℤ)) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 0, block c j (w.1,0,w.2) =
      if j = k then (flat a x (x-j) w.1 w.2:ℂ) else 0 := by
  let f : ℝ × ℝ → RealPt := fun w => (0,w.2,w.1)
  have hf : Tendsto f (𝓝 0) (𝓝 0) := by
    have hh : Continuous f := by unfold f; fun_prop
    simpa [f] using! hh.tendsto 0
  have hq : ContinuousAt (fun w => q x (f w) j) 0 := by unfold q f; fun_prop
  filter_upwards [hf.eventually c.eqn,hq.eventually_ne (by simpa [q,f] using hj.ne' :
    q x (f 0) j ≠ 0)] with w h hn
  obtain ⟨h1,h2,h3⟩ := h j
  rw [ite_eq_left hr] at h3
  set u := f w
  have hz : ep (embed u) = (0,0) := by simp [ep,embed,u,f]
  have hw := Complex.ofReal_ne_zero.mpr (weight_pos j).ne'
  have hq' := Complex.ofReal_ne_zero.mpr hn
  have hd : Q x u j ≠ 0 := div_ne_zero hq' hw
  change reduced c j (embed u) = _
  rw [reduced_eq,h2]
  have he : eta Y (ep (embed u)) = 0 := by simp [hz,eta]
  have hv : velN Y (ep (embed u)) = 0 := by simp [hz,velN]
  have ht : tau Y (ep (embed u)) = 1 := by simp [hz,tau,C]
  simp only [he,hv,map_zero,zero_apply,show unpack 0 j = 0 by simp [unpack],
    add_zero,mul_zero,h3] at h1 ⊢
  have er := (eq_div_iff hd).mpr ((mul_comm _ _).trans (eq_neg_of_add_eq_zero_right h1))
  rw [er]
  split
  · next hk =>
    simp only [ite_eq_left hk,mul_one,K,ht,one_mul,U,Q]
    have hf' : freq a x (embed u) = ((x+wave a x+w.1:ℝ):ℂ) := by
      simp [freq,u,f,embed]
    have hq'' : x-j+w.2 = q x u j := by unfold q u f; ring
    rw [hf',flat,scaledK,hq'']
    simp only [Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow,
      Complex.ofReal_mul]
    have ht := Complex.ofReal_ne_zero.mpr (tanh_pos ha).ne'
    field_simp
    ring
  · next hk => simp [hk]

end HPTBW.AllOp
