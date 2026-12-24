import HPTBW.HigherOrder.Peak.PhysicalPeak

/-! Convert the exact peak to a two-sided asymptotic at any order p,
including when the displayed coefficient vanishes. -/
noncomputable section
namespace HPTBW.AllOp
open Filter Topology Set Paper Asymptotics

def maximumGrowth (a x : ℝ) (S : Physical.Family) (δ r e : ℝ) :=
  sSup (localGrowth a x S δ r e)

theorem physical_rate {a x δ r B K : ℝ} {S : Physical.Family} {p : ℕ}
    {b G : ℝ → ℝ}
    (hlim : Tendsto (fun e => b e / e^p) (𝓝[≠] 0) (𝓝 B))
    (hG : Tendsto G (𝓝 0) (𝓝 K))
    (hS : Physical.Stokes a S)
    (hp : ∀ᶠ e in 𝓝 (0:ℝ), IsGreatest (localGrowth a x S δ r e)
      (a*S.c e*(|b e| * G e))) :
    (∀ᶠ e in 𝓝 (0:ℝ), IsGreatest (localGrowth a x S δ r e) (maximumGrowth a x S δ r e)) ∧
    Tendsto (fun e => maximumGrowth a x S δ r e / |e|^p) (𝓝[≠] 0)
      (𝓝 (a*c₀ a*(|B| * K))) ∧
    maximumGrowth a x S δ r =O[𝓝[≠] (0:ℝ)] (fun e => |e|^p) := by
  have hc := hS.2.1.tendsto
  rw [hS.1] at hc
  have h : Tendsto (fun e => maximumGrowth a x S δ r e / |e|^p) (𝓝[≠] 0)
      (𝓝 (a*c₀ a*(|B| * K))) := by
    apply (((hc.mono_left nhdsWithin_le_nhds).const_mul a).mul
      (hlim.abs.mul (hG.mono_left nhdsWithin_le_nhds))).congr'
    filter_upwards [hp.filter_mono nhdsWithin_le_nhds] with e he
    simp only [maximumGrowth,he.csSup_eq,abs_div,abs_pow,div_mul_eq_mul_div,mul_div_assoc]
  refine ⟨hp.mono fun e he => by rw [maximumGrowth,he.csSup_eq]; exact he,h,?_⟩
  let L := a*c₀ a*(|B| * K)
  apply IsBigO.of_bound (‖L‖+1)
  have h₁ : ‖L‖ < ‖L‖ + 1 := lt_add_one _
  filter_upwards [h.norm.eventually (gt_mem_nhds h₁),eventually_mem_nhdsWithin]
    with e he hn
  rw [norm_div] at he
  exact ((div_lt_iff₀ (norm_pos_iff.mpr (pow_ne_zero p
    (abs_ne_zero.mpr (show e ≠ 0 from hn))))).mp he).le

end HPTBW.AllOp
