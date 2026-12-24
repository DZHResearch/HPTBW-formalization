import HPTBW.HigherOrder.Morse.MorseWeight
/-! Both local frequencies are accounted for. The positive imaginary
part is attained, including the neutral case and the double root. -/
noncomputable section
namespace HPTBW.Morse
open Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1200000

def lower (f : X → ℂ) (m : P → ℂ) (ψ : X → ℂ) (p : Y) :=
  ψ (-branch (height f m p),rp p)

namespace Normal
variable {f : X → ℂ} {k : ℝ} {m : P → ℂ} {H R ψ : X → ℂ}
  (s : Normal f k m H R ψ) (ha : AnalyticAt ℂ f 0) (hc : Reflects f) (hk : 0 < k)
include s

theorem branch_lim :
    Tendsto (fun p => branch (height f m p)) (𝓝 0) (𝓝 0) := by
  have h := s.height_cont.self_of_nhds.tendsto
  rw [s.height_zero] at h
  have ht := (branch_cont.tendsto 0).comp h
  rw [branch_zero] at ht
  exact ht

theorem lower_lim : Tendsto (lower f m ψ) (𝓝 0) (𝓝 0) := by
  have h := s.inv.an.continuousAt.tendsto
  rw [s.inv.zero] at h
  have ht := s.branch_lim.neg
  rw [neg_zero] at ht
  exact h.comp (ht.prodMk_nhds rp_lim)

include ha hc in
theorem branch_value : ∀ᶠ p in 𝓝 (0:Y), branch (height f m p)^2 = value f m (rp p) := by
  filter_upwards [s.real_value ha hc] with p hp
  rw [branch_sq]
  exact Complex.conj_eq_iff_re.mp hp

include ha hc in
theorem two_roots : ∀ᶠ p in 𝓝 (0:Y),
    f (upper f m ψ p,rp p) = 0 ∧ f (lower f m ψ p,rp p) = 0 := by
  have ht := s.branch_lim.neg
  rw [neg_zero] at ht
  filter_upwards [s.branch_value ha hc,s.target_lim.eventually s.roots,
    (ht.prodMk_nhds rp_lim).eventually s.roots] with p h h₁ h₂
  change f (upper f m ψ p,rp p) = value f m (rp p) - branch (height f m p)^2 at h₁
  change f (lower f m ψ p,rp p) = value f m (rp p) - (-branch (height f m p))^2 at h₂
  rw [h₁,h₂,neg_sq,h,sub_self]
  exact ⟨rfl,rfl⟩

include ha hc in
theorem exhaust : ∀ᶠ u in 𝓝 (0:Z),
    f (lift u) = 0 ↔ u.1 = upper f m ψ u.2 ∨ u.1 = lower f m ψ u.2 := by
  have ht : Tendsto (fun u : Z => u.2) (𝓝 0) (𝓝 0) := continuousAt_snd
  filter_upwards [ht.eventually (s.branch_value ha hc),ht.eventually (s.two_roots ha hc),
      lift_lim.eventually s.inv.left,lift_lim.eventually s.form] with ⟨z,p⟩ hs hh he hf
  change f (z,rp p) = 0 ↔ z = upper f m ψ p ∨ z = lower f m ψ p
  change f (z,rp p) = value f m (rp p) - coord m R (z,rp p)^2 at hf
  change ψ (coord m R (z,rp p),rp p) = z at he
  constructor
  · intro h
    rw [hf,sub_eq_zero,← hs,eq_comm,sq_eq_sq_iff_eq_or_eq_neg] at h
    rcases h with h|h
    · rw [h] at he; exact Or.inl he.symm
    · rw [h] at he; exact Or.inr he.symm
  · rintro (rfl|rfl)
    · exact hh.1
    · exact hh.2

include ha hc hk in
theorem imaginary : ∀ᶠ p in 𝓝 (0:Y),
    (upper f m ψ p).im = Real.sqrt (-(height f m p)*weight f m R ψ p) ∧
    (lower f m ψ p).im = -(upper f m ψ p).im := by
  have ht := s.branch_lim.neg
  rw [neg_zero] at ht
  filter_upwards [(s.branch_lim.prodMk_nhds tendsto_id).eventually (s.real_inverse ha hc hk),
      (ht.prodMk_nhds tendsto_id).eventually (s.real_inverse ha hc hk),
      s.target_lim.eventually s.inv.right,s.upper_ne hk,s.amp_pos hk,s.real_m ha hc]
      with p h₁ h₂ hi hn hp hm
  let a := height f m p
  change ψ (conj (branch a),rp p) = conj (upper f m ψ p) at h₁
  change ψ (conj (-branch a),rp p) = conj (lower f m ψ p) at h₂
  change (upper f m ψ p).im = Real.sqrt (-a*weight f m R ψ p) ∧ _
  rcases le_total 0 a with h|h
  · have he : conj (branch a) = branch a := by
      simp [branch,Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr h)]
    rw [he] at h₁
    rw [map_neg,he] at h₂
    have hu := Complex.conj_eq_iff_im.mp (show conj (upper f m ψ p) = upper f m ψ p from h₁.symm)
    have hl := Complex.conj_eq_iff_im.mp (show conj (lower f m ψ p) = lower f m ψ p from h₂.symm)
    rw [hu,hl,neg_zero,weight,Real.sqrt_eq_zero_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (sq_nonneg _))]
    exact ⟨rfl,rfl⟩
  · have he : conj (branch a) = -branch a := by
      simp [branch,Real.sqrt_eq_zero_of_nonpos h]
    rw [he] at h₁
    change lower f m ψ p = conj (upper f m ψ p) at h₁
    refine ⟨?_,by rw [h₁,Complex.conj_im]⟩
    change (upper f m ψ p-m (rp p))*R (upper f m ψ p,rp p) = branch a at hi
    have heq := (eq_div_iff hn).mpr hi
    have hi' := congrArg Complex.im heq
    rw [Complex.sub_im,Complex.conj_eq_iff_im.mp hm,sub_zero,div_eq_mul_inv,branch,
      Real.sqrt_eq_zero_of_nonpos h,Complex.ofReal_zero,zero_add,Complex.mul_im] at hi'
    rw [hi',weight,Real.sqrt_mul (neg_nonneg.mpr h),Real.sqrt_sq hp.le]
    simp [amp]

include ha hc hk in
theorem hit : ∀ᶠ p in 𝓝 (0:Y), f (upper f m ψ p,rp p) = 0 ∧
    (upper f m ψ p).im = Real.sqrt (-(height f m p)*weight f m R ψ p) := by
  filter_upwards [s.two_roots ha hc,s.imaginary ha hc hk] with _ h h'
  exact ⟨h.1,h'.1⟩

include ha hc hk in
theorem bound : ∀ᶠ u in 𝓝 (0:Z), f (lift u) = 0 →
    u.1.im ≤ Real.sqrt (-(height f m u.2)*weight f m R ψ u.2) := by
  have ht : Tendsto (fun u : Z => u.2) (𝓝 0) (𝓝 0) := continuousAt_snd
  filter_upwards [s.exhaust ha hc,ht.eventually (s.imaginary ha hc hk)] with u he hi h
  rcases he.mp h with h|h
  · rw [h,hi.1]
  · rw [h,hi.2,hi.1]
    exact neg_le_self (Real.sqrt_nonneg _)

end Normal
end HPTBW.Morse
