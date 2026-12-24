import HPTBW.HigherOrder.Morse.MorseFactor

/-! Holomorphic Morse coordinates with two free parameters. The
coordinate is normalized by the positive square root at the collision. -/
noncomputable section
namespace HPTBW.Morse
open Filter Topology
set_option maxHeartbeats 1000000

def coord (m : P → ℂ) (R : X → ℂ) (x : X) := (x.1 - m x.2)*R x
def value (f : X → ℂ) (m : P → ℂ) (p : P) := f (m p,p)

structure Normal (f : X → ℂ) (k : ℝ) (m : P → ℂ) (H R ψ : X → ℂ) : Prop where
  ap : AnalyticAt ℂ m 0
  center : m 0 = 0
  crit : ∀ᶠ p in 𝓝 (0:P), dz f (m p,p) = 0
  unique : ∀ᶠ x in 𝓝 (0:X), dz f x = 0 → x.1 = m x.2
  av : AnalyticAt ℂ (value f m) 0
  collision : value f m 0 = 0
  ah : AnalyticAt ℂ H 0
  h0 : H 0 = (k:ℂ)
  fact : ∀ᶠ u in 𝓝 (0:X), f u = value f m u.2 - (u.1-m u.2)^2*H u
  ar : AnalyticAt ℂ R 0
  r0 : R 0 = Real.sqrt k
  sq : ∀ᶠ u in 𝓝 (0:X), R u ^ 2 = H u
  ac : AnalyticAt ℂ (coord m R) 0
  c0 : coord m R 0 = 0
  dc : dz (coord m R) 0 = Real.sqrt k
  inv : Inverse (coord m R) ψ
  form : ∀ᶠ u in 𝓝 (0:X), f u = value f m u.2 - coord m R u ^ 2
  roots : ∀ᶠ u in 𝓝 (0:X), f (ψ u,u.2) = value f m u.2 - u.1 ^ 2

theorem normal {f : X → ℂ} {k : ℝ} (ha : AnalyticAt ℂ f 0) (h0 : f 0 = 0)
    (h1 : dz f 0 = 0) (h2 : dz (dz f) 0 = -2*(k:ℂ)) (hk : 0 < k) :
    ∃ m H R ψ, Normal f k m H R ψ := by
  have hn : dz (dz f) 0 ≠ 0 := by
    rw [h2]
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hk.ne')
  obtain ⟨m,hm,hm0,hc,hu⟩ := critical ha h1 hn
  obtain ⟨H,hH,hH0,hq⟩ := factor ha hm hm0 hc h2
  obtain ⟨r,hr,hr0,hrs⟩ := sqrt_germ hk
  let L := fun x => H x - (k:ℂ)
  have hL : AnalyticAt ℂ L 0 := hH.sub analyticAt_const
  have hL0 : L 0 = 0 := sub_eq_zero.mpr hH0
  let R := r ∘ L
  have aR : AnalyticAt ℂ R 0 := (show AnalyticAt ℂ r (L 0) by rwa [hL0]).comp hL
  have hR : R 0 = Real.sqrt k := by rw [show R 0 = r (L 0) from rfl,hL0,hr0]
  have hs : ∀ᶠ u in 𝓝 (0:X), R u ^ 2 = H u := by
    have ht := hL.continuousAt.tendsto
    rw [hL0] at ht
    filter_upwards [ht.eventually hrs] with u he
    change r (L u) ^ 2 = _
    rw [he]; unfold L; ring
  have am : AnalyticAt ℂ (fun x : X => m x.2) 0 :=
    hm.comp (f := fun x : X => x.2) ((ContinuousLinearMap.snd ℂ ℂ P).analyticAt _)
  have ac : AnalyticAt ℂ (coord m R) 0 :=
    (((ContinuousLinearMap.fst ℂ ℂ P).analyticAt _).sub am).mul aR
  have c0 : coord m R 0 = 0 := by simp [coord,hm0]
  have dc : dz (coord m R) 0 = Real.sqrt k := by
    have hd := ((hasDerivAt_id' (0:ℂ)).sub_const (m 0)).mul (dz_slice (z := 0) (p := 0) aR)
    have eq := (dz_slice (z := 0) (p := 0) ac).unique hd
    rw [← hR]
    simpa only [hm0,sub_zero,zero_mul,one_mul,add_zero] using! eq
  obtain ⟨ψ,hψ⟩ := inverse ac c0 (dc ▸ Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hk).ne')
  have hf : ∀ᶠ u in 𝓝 (0:X), f u = value f m u.2 - coord m R u ^ 2 := by
    filter_upwards [hq,hs] with u he he'
    rw [coord,mul_pow,he']
    exact he
  have av : AnalyticAt ℂ (value f m) 0 :=
    (show AnalyticAt ℂ f (m 0,0) by rw [hm0]; exact ha).comp
      (f := fun p => (m p,p)) (hm.prod analyticAt_id)
  refine ⟨m,H,R,ψ,hm,hm0,hc,hu,av,?_,hH,hH0,hq,aR,hR,hs,ac,c0,dc,hψ,hf,?_⟩
  · rw [value,hm0]; exact h0
  have ht : Tendsto (fun u : X => (ψ u,u.2)) (𝓝 0) (𝓝 0) := by
    have h := hψ.an.continuousAt.tendsto
    rw [hψ.zero] at h
    exact h.prodMk_nhds (continuousAt_snd (p := (0:X))).tendsto
  filter_upwards [hψ.right,ht.eventually hf] with u he he'
  rw [he',he]

end HPTBW.Morse
