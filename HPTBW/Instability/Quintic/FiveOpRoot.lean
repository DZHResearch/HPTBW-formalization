import HPTBW.Instability.Quintic.FiveOp
import HPTBW.Instability.Quintic.FiveGoal
import HPTBW.Instability.Quintic.FiveJetFactor
import HPTBW.Instability.Quintic.FiveWaveJet

/-! Extract exactly five powers from each entry, then apply the complex
implicit function theorem at the two opposite simple limiting roots. -/
noncomputable section
open Filter Topology
namespace HPTBW.Five
open Paper

variable {a : ℝ} {Y : YType} {c : Center}

private def reduced (l : Col a Y c (-1)) (r : Col a Y c (-4)) (p : Two) :=
  tail 5 (entry l (-1)) p * tail 5 (entry r (-4)) p -
  tail 5 (entry l (-4)) p * tail 5 (entry r (-1)) p

private theorem reduced_an (l : Col a Y c (-1)) (r : Col a Y c (-4)) (z : ℂ) :
    AnalyticAt ℂ (reduced l r) (0,z) := by
  have h {k : ℤ} (v : Col a Y c k) (j : ℤ) :
      AnalyticAt ℂ (tail 5 (entry v j)) (0,z) :=
    tail_analytic 5 (unpack_an _ (v.aR z))
  exact ((h l (-1)).mul (h r (-4))).sub ((h l (-4)).mul (h r (-1)))

private theorem reduced_eq {l : Col a Y c (-1)} {r : Col a Y c (-4)}
    (hl : Match5 l) (hr : Match5 r) (z : ℂ) :
    reduced l r (0,z) = (P3.product a:ℂ)*z^2 - (P3.b5 a:ℂ)^2 := by
  have L : (-1:ℤ) = -1 ∨ (-1:ℤ) = -4 := Or.inl rfl
  have R : (-4:ℤ) = -1 ∨ (-4:ℤ) = -4 := Or.inr rfl
  simp only [reduced,tail_zero,hl z _ L 5 le_rfl,hl z _ R 5 le_rfl,hr z _ L 5 le_rfl,
    hr z _ R 5 le_rfl,← slopes,Complex.ofReal_mul]
  norm_num
  ring

private theorem reduced_factor {l : Col a Y c (-1)} {r : Col a Y c (-4)}
    (hl : Match5 l) (hr : Match5 r) (p : Two) :
    determinant l r p = p.1^10 * reduced l r p := by
  have he {k : ℤ} {v : Col a Y c k} (h : Match5 v) (j : ℤ) (hj : j = -1 ∨ j = -4) :
      entry v j p = p.1 ^ 5 * tail 5 (entry v j) p := by
    apply jet_factor (n := 5)
    intro z n hn
    rw [h z j hj n hn.le,ite_eq_right hn.ne]
  rw [determinant,he hl _ (Or.inl rfl),he hr _ (Or.inr rfl),
    he hl _ (Or.inr rfl),he hr _ (Or.inl rfl),reduced]
  ring

set_option maxHeartbeats 300000 in
private theorem rootAux (ha : 0 < a) (hx : 1/2 < P3.loc a) (b : ℝ) (hb : 0 < b) (hbe : b = P3.b5 a)
    (hY : Germ a Y) (hc : Both a c) (σ : ℂ) (hσ : σ^2 = 1) :
    ∃ r : ℝ → ℂ, Tendsto r (𝓝 0) (𝓝 (Complex.I * (P3.amplitude a b:ℂ))) ∧
      ∀ᶠ e in 𝓝 (0:ℝ), Eigen a (stokes a Y) e (mu a c e) (lam a Y c (e,σ * r e)) := by
  obtain ⟨l,r,hh⟩ := realize ha hx hY c
  obtain ⟨hl,hr⟩ := hc Y hY l r
  let w := Complex.I * (P3.amplitude a b:ℂ)
  let t (p : Two) := (p.1,σ*p.2)
  have ht : AnalyticAt ℂ t (0,w) :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).prod
      (analyticAt_const.mul ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _))
  have h0 (z : ℂ) : (reduced l r ∘ t) (0,z) = (P3.product a:ℂ)*z^2 - (b:ℂ)^2 := by
    change reduced l r (0,σ*z) = _
    rw [reduced_eq hl hr,mul_pow,hσ,one_mul,← hbe]
  have ht0 : AnalyticAt ℂ (reduced l r) (t (0,w)) := reduced_an l r (σ*w)
  have ht1 : AnalyticAt ℂ (reduced l r ∘ t) (0,w) := ht0.comp ht
  obtain ⟨s,hs,hs0,hs'⟩ := (P3.split (a := a) (b := b) ha hb).2 (reduced l r ∘ t) ht1 h0
  have ht' : Tendsto (fun e : ℝ => (e:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto (0:ℝ)
  have hlim : Tendsto (fun e : ℝ => s e) (𝓝 0) (𝓝 w) := by
    rw [show w = s 0 from hs0.symm]
    exact hs.tendsto.comp ht'
  refine ⟨fun e : ℝ => s e,hlim,?_⟩
  have hp : Tendsto (fun e : ℝ => (e,σ*s e)) (𝓝 0) (𝓝 (0,σ*w)) :=
    tendsto_id.prodMk_nhds (tendsto_const_nhds.mul hlim)
  filter_upwards [hp.eventually (hh (σ*w)),ht'.eventually hs'] with e he hs''
  have heq : reduced l r (e,σ*s e) = 0 := hs''.1
  exact he ((reduced_factor hl hr _).trans (mul_eq_zero_of_right _ heq))

set_option maxHeartbeats 300000 in
theorem two_roots (hY : Germ starA Y) (hc : Both starA c) :
    ∃ r : ℝ → ℂ, Tendsto r (𝓝 0) (𝓝 (Complex.I * (P3.amplitude starA (P3.b5 starA):ℂ))) ∧
      ∀ᶠ e in 𝓝 (0:ℝ), Eigen starA (stokes starA Y) e (mu starA c e)
        (lam starA Y c (e, if 0 < e then r e else -r e)) := by
  obtain ⟨p,hp,hep⟩ := rootAux (a := starA) (Y := Y) (c := c) star_pos star_half (P3.b5 starA) star_fifth rfl hY hc 1 (by norm_num)
  obtain ⟨n,hn,hen⟩ := rootAux (a := starA) (Y := Y) (c := c) star_pos star_half (P3.b5 starA) star_fifth rfl hY hc (-1) (by norm_num)
  refine ⟨fun e => if 0 < e then p e else n e,?_,?_⟩
  · rw [tendsto_def] at hp hn ⊢
    intro s hs
    filter_upwards [hp s hs,hn s hs] with e ep en
    change p e ∈ s at ep
    change n e ∈ s at en
    change (if 0 < e then p e else n e) ∈ s
    split <;> assumption
  · filter_upwards [hep,hen] with e ep en
    by_cases h : 0 < e
    · simpa only [h,ite_true,ite_false,one_mul,neg_one_mul] using ep
    · simpa only [h,ite_true,ite_false,one_mul,neg_one_mul] using en

end HPTBW.Five
