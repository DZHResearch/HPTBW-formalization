import HPTBW.Depth.NeutralRoots

/-! A transverse crossing persists as two real branches. No division by the
Bloch detuning or prior bound on the ratio of the two coordinates is needed. -/
noncomputable section
namespace HPTBW.Depth.Neutral
open Filter Topology
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure LinearEntry (F : V → ℂ) (a b : ℝ) : Prop where
  data : ∃ A B : V → ℂ, Regular A ∧ Regular B ∧ A 0 = a ∧ B 0 = b ∧
    ∀ᶠ u in 𝓝 (0:V), F u = u.2 * A u + (u.1.2:ℂ) * B u

def TwoReal (H : V → ℂ) : Prop :=
  ∃ l r : Plane → ℝ, AnalyticAt ℝ l 0 ∧ AnalyticAt ℝ r 0 ∧ l 0 = 0 ∧ r 0 = 0 ∧
    (∀ᶠ e in 𝓝 (0:ℝ), l (e,0) = 0) ∧
    (∀ᶠ p in 𝓝 (0:Plane), l p = r p ↔ p.2 = 0) ∧
    ∀ᶠ u in 𝓝 (0:V), H u = 0 ↔ u.2 = (l u.1:ℂ) ∨ u.2 = (r u.1:ℂ)

private theorem quadratic {a b c s z : ℂ} {t : ℝ} (ha : a ≠ 0)
    (hs : s^2 = b*b-4*a*c) :
    a*z^2 + b*t*z + c*(t:ℂ)^2 = 0 ↔
    z = t • ((s-b)/(2*a)) ∨ z = t • ((0-s-b)/(2*a)) := by
  have h : (z - (t:ℂ)*((s-b)/(2*a))) * (z - (t:ℂ)*((0-s-b)/(2*a))) =
      (a*z^2 + b*t*z + c*(t:ℂ)^2) / a := by
    field_simp
    ring_nf
    rw [hs]
    ring
  rw [Complex.real_smul,Complex.real_smul,← sub_eq_zero (a:=z),← sub_eq_zero (a:=z),
    ← mul_eq_zero,h,div_eq_zero_iff]
  simp [ha]

theorem branches {P Q S H : V → ℂ} (hP : Regular P) (hQ : Regular Q) (hS : Regular S)
    (hp : P 0 ≠ 0) {k : ℝ} (hk : 0 < k) (hd : Q 0 * Q 0 - 4 * P 0 * S 0 = k)
    (he : ∀ᶠ u in 𝓝 (0:V), H u = P u * u.2^2 + Q u * u.1.2 * u.2 + S u * (u.1.2:ℂ)^2) :
    TwoReal H := by
  have hdisc : Regular (fun u => Q u * Q u - 4 * P u * S u) := by
    simpa using (hQ.mul hQ).sub (((constant 4).mul hP).mul hS)
  obtain ⟨s,hs,hs0,h2⟩ := hdisc.root hk hd
  have hden : Regular (fun u => 2 * P u) := by simpa using (constant 2).mul hP
  have hn : 2 * P 0 ≠ 0 := mul_ne_zero (by norm_num) hp
  let L := fun u => (s u - Q u)/(2*P u)
  let R := fun u => (0 - s u - Q u)/(2*P u)
  have hL : Regular L := (hs.sub hQ).div hden hn
  have hR : Regular R := by
    have h0 : Regular (fun _ => 0) := by simpa using constant 0
    exact ((h0.sub hs).sub hQ).div hden hn
  obtain ⟨l,al,hl0,el,hl⟩ := hL.solve
  obtain ⟨r,ar,hr0,er,hr⟩ := hR.solve
  refine ⟨l,r,al,ar,hl0,hr0,?_,?_,?_⟩
  · have ht : Tendsto (fun e : ℝ => (e,(0:ℝ))) (𝓝 0) (𝓝 0) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually el] with e he'
    simpa using he'
  · have ht : Tendsto (fun p => (p,(l p : ℂ))) (𝓝 (0:Plane)) (𝓝 0) := by
      have h := al.continuousAt.tendsto
      rw [hl0] at h
      exact realPt_lim.comp (tendsto_id.prodMk_nhds h)
    have hn' : s 0 ≠ 0 := by rw [hs0]; exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hk).ne'
    filter_upwards [el,er,ht.eventually (hs.an.continuousAt.eventually_ne hn'),
      ht.eventually (hP.an.continuousAt.eventually_ne hp)] with p h₁ h₂ hn' hp'
    constructor
    · intro eq
      by_contra ht'
      rw [← eq] at h₂
      have h := h₁.symm.trans h₂
      rw [Complex.real_smul,Complex.real_smul] at h
      have h' := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ht') h
      have h'' := (div_left_inj₀ (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hp')).mp h'
      apply hn'
      exact (mul_eq_zero.mp (show (2:ℂ) * s (p,l p) = 0 by linear_combination h'')).resolve_left
        (by norm_num)
    · intro ht'
      apply Complex.ofReal_injective
      rw [h₁,h₂,ht',zero_smul,zero_smul]
  filter_upwards [he,h2,hP.an.continuousAt.eventually_ne hp,hl,hr] with u hu hsq hp hl hr
  rw [hu,quadratic hp hsq]
  exact or_congr hl hr

theorem transverse {A D B C : V → ℂ} {a d v w : ℝ}
    (hA : LinearEntry A a (-a*v)) (hD : LinearEntry D d (-d*w))
    (hB : LinearEntry B 0 0) (hC : LinearEntry C 0 0)
    (had : a*d < 0) (hvw : v ≠ w) :
    TwoReal (fun u => A u * D u - B u * C u) := by
  obtain ⟨i,j,hi,hj,i0,j0,eA⟩ := hA.data
  obtain ⟨l,m,hl,hm,l0,m0,eD⟩ := hD.data
  obtain ⟨b,c,hb,hc,b0,c0,eB⟩ := hB.data
  obtain ⟨r,s,hr,hs,r0,s0,eC⟩ := hC.data
  have hp := (hi.mul hl).sub (hb.mul hr)
  have hq := ((hi.mul hm).add (hj.mul hl)).sub ((hb.mul hs).add (hc.mul hr))
  have hu := (hj.mul hm).sub (hc.mul hs)
  apply branches hp hq hu _ (sq_pos_of_ne_zero (mul_ne_zero had.ne (sub_ne_zero.mpr hvw))) _ _
  all_goals first
    | (filter_upwards [eA,eD,eB,eC] with u h₁ h₂ h₃ h₄; rw [h₁,h₂,h₃,h₄]; ring)
    | (simp only [i0,j0,l0,m0,b0,c0,r0,s0,Complex.ofReal_zero,zero_mul,sub_zero]
       exact_mod_cast had.ne)
    | (simp only [i0,j0,l0,m0,b0,c0,r0,s0]; push_cast; ring)

end HPTBW.Depth.Neutral
