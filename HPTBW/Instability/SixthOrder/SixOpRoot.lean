import HPTBW.Instability.SixthOrder.SixOp
import HPTBW.Instability.SixthOrder.SixGoal
import HPTBW.Instability.Quintic.FiveJetFactor
import HPTBW.Instability.Quintic.FiveWaveJet

/-! Extract exactly six powers from each entry, then apply the complex
implicit function theorem at the simple limiting root with positive imaginary part. -/
noncomputable section
open Filter Topology
namespace HPTBW.Six
open Paper
open Five (YType tail tail_analytic unpack_an tail_zero jet_factor)

variable {a : ℝ} {Y : YType} {c : Center}

private def reduced (l : Col a Y c (-1)) (r : Col a Y c (-5)) (p : Two) :=
  tail 6 (entry l (-1)) p * tail 6 (entry r (-5)) p -
  tail 6 (entry l (-5)) p * tail 6 (entry r (-1)) p

private theorem reduced_an (l : Col a Y c (-1)) (r : Col a Y c (-5)) (z : ℂ) :
    AnalyticAt ℂ (reduced l r) (0,z) := by
  have h {k : ℤ} (v : Col a Y c k) (j : ℤ) :
      AnalyticAt ℂ (tail 6 (entry v j)) (0,z) :=
    tail_analytic 6 (unpack_an _ (v.aR z))
  exact ((h l (-1)).mul (h r (-5))).sub ((h l (-5)).mul (h r (-1)))

private theorem reduced_eq {l : Col a Y c (-1)} {r : Col a Y c (-5)}
    (hl : Match6 l) (hr : Match6 r) (z : ℂ) :
    reduced l r (0,z) = (P4.product a:ℂ)*z^2 - (P4.b6 a:ℂ)^2 := by
  have L : (-1:ℤ) = -1 ∨ (-1:ℤ) = -5 := Or.inl rfl
  have R : (-5:ℤ) = -1 ∨ (-5:ℤ) = -5 := Or.inr rfl
  simp only [reduced,tail_zero,hl z _ L 6 le_rfl,hl z _ R 6 le_rfl,hr z _ L 6 le_rfl,
    hr z _ R 6 le_rfl,← slopes,Complex.ofReal_mul]
  norm_num
  ring

private theorem reduced_factor {l : Col a Y c (-1)} {r : Col a Y c (-5)}
    (hl : Match6 l) (hr : Match6 r) (p : Two) :
    determinant l r p = p.1^12 * reduced l r p := by
  have he {k : ℤ} {v : Col a Y c k} (h : Match6 v) (j : ℤ) (hj : j = -1 ∨ j = -5) :
      entry v j p = p.1 ^ 6 * tail 6 (entry v j) p := by
    apply jet_factor (n := 6)
    intro z n hn
    rw [h z j hj n hn.le,ite_eq_right hn.ne]
  rw [determinant,he hl _ (Or.inl rfl),he hr _ (Or.inr rfl),
    he hl _ (Or.inr rfl),he hr _ (Or.inl rfl),reduced]
  ring

set_option maxHeartbeats 400000 in
theorem unstable_root (hY : Germ starA Y) (hc : Both starA c) :
    ∃ r : ℝ → ℂ, Tendsto r (𝓝 0) (𝓝 (Complex.I * (P4.amplitude starA (P4.b6 starA):ℂ))) ∧
      ∀ᶠ e in 𝓝 (0:ℝ), Eigen starA (stokes starA Y) e (mu starA c e)
        (lam starA Y c (e,r e)) := by
  obtain ⟨l,r,hh⟩ := realize star_pos star_half hY c
  obtain ⟨hl,hr⟩ := hc Y hY l r
  let w := Complex.I * (P4.amplitude starA (P4.b6 starA):ℂ)
  obtain ⟨s,hs,hs0,hs'⟩ := (P4.split star_pos star_sixth).2
    (reduced l r) (reduced_an l r w) (fun _ => reduced_eq hl hr _)
  have ht : Tendsto (fun e : ℝ => (e:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto (0:ℝ)
  have hlim : Tendsto (fun e : ℝ => s e) (𝓝 0) (𝓝 w) := by
    rw [show w = s 0 from hs0.symm]
    exact hs.tendsto.comp ht
  refine ⟨fun e : ℝ => s e,hlim,?_⟩
  have hp : Tendsto (fun e : ℝ => (e,s e)) (𝓝 0) (𝓝 (0,w)) :=
    tendsto_id.prodMk_nhds hlim
  filter_upwards [hp.eventually (hh w),ht.eventually hs'] with e he hs''
  have heq : reduced l r (e,s e) = 0 := hs''.1
  exact he ((reduced_factor hl hr _).trans (mul_eq_zero_of_right _ heq))

end HPTBW.Six
