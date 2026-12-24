import HPTBW.Instability.Quadratic.Assembly
import HPTBW.Stokes.RealGerm
import HPTBW.Stokes.Steady

/-!
# Local Stokes branches from a solution germ

See `existence` and `of_realization`.
-/

open Filter Topology
namespace HPTBW.Paper

def Germ (α : ℝ) (Y : ℂ → Data.Jet W) : Prop :=
  AnalyticAt ℂ Y 0 ∧ Y 0 = 0 ∧
  (∀ᶠ e in 𝓝 (0:ℂ), Y e = e • (profileData α).G (Y e)) ∧
  ∀ᶠ (e : ℝ) in 𝓝 (0:ℝ), SymJet (Y e)

set_option maxHeartbeats 1000000 in
theorem Germ.branch {α : ℝ} {Y : ℂ → Data.Jet W} (h : Germ α Y) (ha : 0 < α) :
    Branch α (stokes α Y) := by
  obtain ⟨hy,_,he,hs⟩ := h
  have ht : Tendsto (fun e : ℝ => (e:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto (0:ℝ)
  have hc : ContinuousAt (fun e : ℝ => Y e) 0 := by
    simpa [ContinuousAt, Function.comp_def] using hy.continuousAt.tendsto.comp ht
  refine ⟨by simp [stokes,speed], ?_, ?_, ?_, ?_⟩
  · change ContinuousAt (fun e : ℝ => speed α e (Y e)) 0
    unfold speed
    fun_prop
  · apply unpack_small (f := fun e : ℝ => pr α e (Y e))
    have hp : ContinuousAt (fun e : ℝ => pr α e (Y e)) 0 := by
      unfold pr Data.surface
      fun_prop
    simpa [pr,Data.surface] using hp.tendsto
  · apply unpack_small (f := fun e : ℝ => vel α e (Y e))
    have hp : ContinuousAt (fun e : ℝ => vel α e (Y e)) 0 := by
      unfold vel Data.flow
      have h₁ : ContinuousAt (fun _ : ℝ => (c₀ α:ℂ)) 0 := continuousAt_const
      have h₂ : ContinuousAt (fun _ : ℝ => (profileData α).φ) 0 := continuousAt_const
      exact h₁.smul (Complex.continuous_ofReal.continuousAt.smul (h₂.add hc.snd.snd))
    simpa [vel,Data.flow] using hp.tendsto
  · filter_upwards [hs,ht.eventually he] with e h₁ h₂
    exact steady_germ ha h₁ h₂

theorem existence : Existence := by
  intro α ha
  obtain ⟨Y,hY⟩ := symmetric_germ ha
  exact ⟨stokes α Y,Germ.branch hY ha⟩

theorem of_realization (h : Realization) : P1 := sufficient existence h
end HPTBW.Paper
