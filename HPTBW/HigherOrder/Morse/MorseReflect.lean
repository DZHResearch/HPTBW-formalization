import HPTBW.HigherOrder.Morse.MorseReal

/-!
# Reality of the inverse Morse coordinate

See `real_coord` and `real_inverse`.
-/

noncomputable section
namespace HPTBW.Morse.Normal
open Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 900000

variable {f : X → ℂ} {k : ℝ} {m : P → ℂ} {H R ψ : X → ℂ}
  (s : Normal f k m H R ψ) (ha : AnalyticAt ℂ f 0) (hc : Reflects f) (hk : 0 < k)
include s

theorem inv_lim : Tendsto (fun u : Z => (ψ (lift u),u.2)) (𝓝 0) (𝓝 0) := by
  have h := s.inv.an.continuousAt.tendsto.comp lift_lim
  rw [s.inv.zero] at h
  exact h.prodMk_nhds (continuousAt_snd (p := (0:Z))).tendsto

include ha hc hk in
theorem real_coord : Reflects (coord m R) := by
  have hR := s.ar.continuousAt.tendsto
  rw [s.r0] at hR
  have hh := (hR.comp mirror_lim).add (Complex.conjCLE.continuous.continuousAt.tendsto.comp (hR.comp lift_lim))
  have hn : (Real.sqrt k:ℂ) + conj (Real.sqrt k:ℂ) ≠ 0 := by
    rw [Complex.conj_ofReal,← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (add_pos (Real.sqrt_pos.mpr hk) (Real.sqrt_pos.mpr hk)).ne'
  have hs : Tendsto (fun u : Z => u.2) (𝓝 0) (𝓝 0) := continuousAt_snd
  filter_upwards [lift_lim.eventually s.form,mirror_lim.eventually s.form,hc,
    hs.eventually (s.real_m ha hc),hs.eventually (s.real_value ha hc),hh.eventually_ne hn]
      with ⟨z,p⟩ h₁ h₂ h₃ hm hv hn'
  change f (z,rp p) = value f m (rp p) - coord m R (z,rp p)^2 at h₁
  change f (conj z,rp p) = value f m (rp p) - coord m R (conj z,rp p)^2 at h₂
  change f (conj z,rp p) = conj (f (z,rp p)) at h₃
  rw [h₁,h₂,map_sub,map_pow,hv,sub_right_inj] at h₃
  change coord m R (conj z,rp p) = conj (coord m R (z,rp p))
  simp only [coord,map_mul,map_sub,hm] at h₃ ⊢
  by_cases h : conj z - m (rp p) = 0
  · rw [h,zero_mul,zero_mul]
  rw [mul_pow,mul_pow] at h₃
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ (pow_ne_zero _ h) h₃) with h'|h'
  · rw [h']
  · exact (hn' (eq_neg_iff_add_eq_zero.mp h')).elim

include ha hc hk in
theorem real_inverse : Reflects ψ := by
  filter_upwards [s.inv_lim.eventually (s.real_coord ha hc hk),lift_lim.eventually s.inv.right,
    (mirror_lim.comp s.inv_lim).eventually s.inv.left] with ⟨z,p⟩ h h₁ h₂
  change coord m R (conj (ψ (z,rp p)),rp p) = conj (coord m R (ψ (z,rp p),rp p)) at h
  change coord m R (ψ (z,rp p),rp p) = z at h₁
  change ψ (coord m R (conj (ψ (z,rp p)),rp p),rp p) = conj (ψ (z,rp p)) at h₂
  rw [h,h₁] at h₂
  exact h₂

end HPTBW.Morse.Normal
