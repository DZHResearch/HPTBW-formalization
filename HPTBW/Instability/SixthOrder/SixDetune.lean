import HPTBW.Instability.SixthOrder.SixGoal
import HPTBW.Instability.Quintic.FiveJetFactor
import HPTBW.Instability.Quintic.FiveWaveJet

/-! At the sextic center the residuals are O(|e|⁷). -/
noncomputable section
open Filter Topology Asymptotics
namespace HPTBW.Six
open HPTBW.Five
open Paper

variable {a : ℝ} {Y : YType} {c : Center} {k : ℤ} {v : Col a Y c k}

def Detuned (a : ℝ) (c : Center) : Prop :=
  ∀ Y : YType, Germ a Y → ∀ l : Col a Y c (-1), ∀ r : Col a Y c (-5),
  ((fun e : ℝ => entry l (-1) (e,0)) =O[𝓝 0] (fun e : ℝ => |e|^7)) ∧
  ((fun e : ℝ => entry r (-5) (e,0)) =O[𝓝 0] (fun e : ℝ => |e|^7)) ∧
  ((fun e : ℝ => entry l (-5) (e,0) - (e:ℂ)^6 * (P4.b6 a:ℂ)) =O[𝓝 0] (fun e : ℝ => |e|^7)) ∧
  ((fun e : ℝ => entry r (-1) (e,0) - (e:ℂ)^6 * (P4.b6 a:ℂ)) =O[𝓝 0] (fun e : ℝ => |e|^7))

theorem match_remainder (hv : Match6 v) (j : ℤ) (hj : j = -1 ∨ j = -5) (p : Two) :
    entry v j p - p.1^6 * (if j=k then (driftA a j:ℂ)*p.2 else (P4.b6 a:ℂ)) =
      p.1^7 * tail 7 (entry v j) p := by
  have h0 : ∀ z, ∀ n < 6, jet n (entry v j) z = 0 := by
    intro z n hn
    rw [hv z j hj n hn.le,ite_eq_right hn.ne]
  have h6 := hv p.2 j hj 6 le_rfl
  rw [ite_eq_left rfl] at h6
  have h7 : p.1 * tail 7 (entry v j) p = tail 6 (entry v j) p - jet 6 (entry v j) p.2 := by
    have h := sub_smul_dslope (fun e : ℂ => tail 6 (entry v j) (e,p.2)) 0 p.1
    rw [sub_zero,smul_eq_mul] at h
    exact h
  rw [jet_factor h0 p,smul_eq_mul,← h6,← mul_sub,← h7]
  ring

theorem match_bound (hv : Match6 v) (j : ℤ) (hj : j = -1 ∨ j = -5) :
    (fun e : ℝ => entry v j (e,0) - (e:ℂ)^6 * (if j=k then 0 else (P4.b6 a:ℂ))) =O[𝓝 0]
      (fun e : ℝ => |e|^7) := by
  have hf : AnalyticAt ℂ (tail 7 (entry v j)) (0,0) :=
    tail_analytic 7 (unpack_an j (v.aR 0))
  have ht : Tendsto (fun e : ℝ => ((e:ℂ), (0:ℂ))) (𝓝 0) (𝓝 ((0,0):Two)) :=
    (by simpa using Complex.continuous_ofReal.tendsto (0:ℝ) :
      Tendsto (fun e : ℝ => (e:ℂ)) (𝓝 0) (𝓝 0)).prodMk_nhds tendsto_const_nhds
  let M := ‖tail 7 (entry v j) (0,0)‖ + 1
  have hm : ‖tail 7 (entry v j) (0,0)‖ < M := lt_add_one _
  apply IsBigO.of_bound M
  filter_upwards [(hf.continuousAt.tendsto.comp ht).norm.eventually (gt_mem_nhds hm)] with e he
  have eq := match_remainder hv j hj ((e:ℂ),0)
  simp only [mul_zero] at eq
  rw [eq,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ |e|^7),mul_comm M]
  exact mul_le_mul_of_nonneg_left (le_of_lt he) (by positivity)

theorem detuned (hb : Both a c) : Detuned a c := by
  intro Y hY l r
  obtain ⟨hl,hr⟩ := hb Y hY l r
  refine ⟨?_,?_,?_,?_⟩
  · simpa using match_bound hl (-1) (.inl rfl)
  · simpa using match_bound hr (-5) (.inr rfl)
  · simpa using match_bound hl (-5) (.inr rfl)
  · simpa using match_bound hr (-1) (.inl rfl)

theorem Detuned.diagonal (hd : Detuned a c) (hY : Germ a Y)
    (l : Col a Y c (-1)) (r : Col a Y c (-5)) :
    ((fun e : ℝ => entry l (-1) (e,0)) =o[𝓝 0] (fun e : ℝ => |e|^6)) ∧
    ((fun e : ℝ => entry r (-5) (e,0)) =o[𝓝 0] (fun e : ℝ => |e|^6)) := by
  have h : (fun e : ℝ => |e|^7) =o[𝓝 0] (fun e : ℝ => |e|^6) := by
    simpa only [Real.norm_eq_abs] using
      (isLittleO_norm_pow_norm_pow (E' := ℝ) (by decide : 6 < 7))
  obtain ⟨hl,hr,_⟩ := hd Y hY l r
  exact ⟨hl.trans_isLittleO h,hr.trans_isLittleO h⟩

end HPTBW.Six
