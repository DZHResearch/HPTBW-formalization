import HPTBW.Reduction.AnalyticDet
import HPTBW.Reduction.AnalyticSplit
import HPTBW.Instability.Quadratic.EvenRoot
import HPTBW.Instability.Quadratic.Growth
import HPTBW.Instability.Quadratic.Mirror
import HPTBW.Instability.Quadratic.QuarticBound

/-! Both branches in equation (2), with one bound for both remainders.
All quantities are in the original Fourier and time normalization. -/
noncomputable section
open Filter Topology
open scoped ComplexConjugate
namespace HPTBW.Paper

private theorem mirror_error (α x δ C e : ℝ) (z : ℂ) :
    ‖-conj z - (freq α x + (e:ℂ)^2 * (shift α δ - C))‖ =
      ‖z - (freq α x + (e:ℂ)^2 * (shift α δ + C))‖ := by
  have h : -conj z - (freq α x + (e:ℂ)^2 * (shift α δ - C)) =
      -conj (z - (freq α x + (e:ℂ)^2 * (shift α δ + C))) := by
    simp [freq,shift]
    ring
  rw [h,norm_neg,Complex.norm_conj]

private theorem analytic_curve (α x : ℝ) {r : ℂ → ℂ} (h : AnalyticAt ℂ r 0) :
    AnalyticAt ℝ (fun e : ℝ => freq α x + (e:ℂ)^2 * shift α (r e)) 0 := by
  have hi : AnalyticAt ℝ (fun e : ℝ => (e:ℂ)) 0 := Complex.ofRealCLM.analyticAt _
  have hr : AnalyticAt ℝ r ((0:ℝ):ℂ) := by
    rw [Complex.ofReal_zero]
    exact h.restrictScalars
  exact analyticAt_const.add ((hi.fun_pow 2).mul
    ((analyticAt_const (v := -Complex.I * (scale α:ℂ))).mul (hr.comp hi)))

set_option maxHeartbeats 1200000 in
/-- For each depth choose two real-analytic curves and a common fourth-order
bound before quantifying over the small Stokes branches. -/
theorem spectral_pair {α : ℝ} (ha : 0 < α) :
    ∃ (x ν δ K : ℝ) (Λp Λm : ℝ → ℂ),
      0 < x ∧ x < 1/2 ∧ wave α x + wave α (x+2) = 2 ∧
      Collision α (-x) (freq α x) ∧ 0 < growth α x ∧ 0 < K ∧
      AnalyticAt ℝ Λp 0 ∧ AnalyticAt ℝ Λm 0 ∧
      Λp 0 = freq α x ∧ Λm 0 = freq α x ∧
      (∀ e, Λm e = -conj (Λp e)) ∧
      (∀ᶠ (e : ℝ) in 𝓝 0,
        Λp (-e) = Λp e ∧ Λm (-e) = Λm e ∧
        ‖Λp e - (freq α x + (e:ℂ)^2 * (shift α δ + growth α x))‖ ≤ K * |e|^4 ∧
        ‖Λm e - (freq α x + (e:ℂ)^2 * (shift α δ - growth α x))‖ ≤ K * |e|^4) ∧
      ∀ S, Branch α S → ∀ᶠ (e : ℝ) in 𝓝[≠] 0,
        Zone (-x+ν*e^2) ∧ 0 < (Λp e).re ∧ (Λm e).re < 0 ∧
        Eigen α S e (-x+ν*e^2) (Λp e) ∧ Eigen α S e (-x+ν*e^2) (Λm e) := by
  obtain ⟨x,hx,hx',he,hu,hl,hr⟩ := resonance ha
  obtain ⟨hc,hc'⟩ := growth_eq ha hx he hu hl hr
  obtain ⟨y,hy,_,hey,_,_,_,_,hs⟩ := physical_signs ha
  have eq := resonance_unique ha hx hy he hey
  subst y
  obtain ⟨Y,hY⟩ := symmetric_germ ha
  obtain ⟨a,d,F,hF,hn,hm⟩ := realized_columns ha hY hx hx' he
  let ν := drift α x a d
  let δ := a + ν * (-1 + deriv (wave α) (x+2))
  let P := F.data ha hx hx' he
  have hm' : ∀ z : ℂ, P.blocks.reduced (0,z) Blocks.e₂ = ((physicalN α x:ℂ),δ-z) := by
    intro z
    rw [hm, ← drift_eq ha hx]
  obtain ⟨r,han,h0,hrow,huniq⟩ := P.blocks.analytic_split δ _ _ hs (P.regular _) hn hm'
    (F.analytic_det ha hx hx' he _ (hF _))
  rw [← h0] at huniq
  have hboth := F.even_curve ha hx hx' he hY r han.continuousAt hrow huniq
  have hev := hboth.mono fun _ h => h.1
  obtain ⟨K,hK,hbound⟩ := fourth_bound α han hev
  let Λp := fun e : ℝ => freq α x + (e:ℂ)^2 * shift α (r e)
  let Λm := fun e : ℝ => -conj (Λp e)
  have hp : AnalyticAt ℝ Λp 0 := analytic_curve α x han
  have hneg : AnalyticAt ℝ Λm 0 :=
    (((Complex.conjCLE : ℂ →L[ℝ] ℂ).analyticAt _).comp hp).neg
  have hcoef : shift α (r 0) = shift α δ + growth α x := by
    rw [h0,hc']
    simp [shift, Blocks.root]
    ring_nf
    simp [Complex.I_sq]
  refine ⟨x,ν,δ,K,Λp,Λm,hx,hx',he,collision ha hx hx' he,hc,hK,hp,hneg,
    by simp [Λp], by simp [Λm,Λp,freq], fun _ => rfl, ?_, ?_⟩
  · filter_upwards [eventually_nhdsWithin_iff.mp hev, hbound] with e h hB
    have heven : Λp (-e) = Λp e := by
      by_cases hz : e = 0
      · simp [hz]
      simp only [Λp,Complex.ofReal_neg,neg_sq,← h hz]
    have herr : ‖Λp e - (freq α x + (e:ℂ)^2 * (shift α δ + growth α x))‖ ≤ K * |e|^4 := by
      rw [← hcoef]
      simpa only [Λp,add_sub_add_left_eq_sub] using hB
    exact ⟨heven, by simp only [Λm,heven], herr, (mirror_error α x δ (growth α x) e (Λp e)).le.trans herr⟩
  intro S hS
  have hμ : Tendsto (fun e : ℝ => -x+ν*e^2) (𝓝 0) (𝓝 (-x)) := by
    have h : Continuous (fun e : ℝ => -x+ν*e^2) := by fun_prop
    simpa using h.tendsto 0
  have hz := hμ.eventually (Ioo_mem_nhds (show -(1/2) < -x by linarith)
    (show -x < 1/2 by linarith))
  have ht : Tendsto (fun e : ℝ => (e:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto (0:ℝ)
  have hf : Tendsto (fun e : ℝ => shift α (r e)) (𝓝 0) (𝓝 (shift α (r 0))) :=
    (han.continuousAt.tendsto.comp ht).const_mul _
  have hpos : 0 < (shift α (r 0)).re := by rw [hcoef]; simpa [shift] using hc
  have hg := (Complex.continuous_re.continuousAt.tendsto.comp hf).eventually (lt_mem_nhds hpos)
  filter_upwards [hboth,local_unique ha hS (Germ.branch hY ha),
    (hz.and hg).filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with e h hS' hh he'
  have hplus : 0 < (Λp e).re := by
    unfold Λp
    rw [← Complex.ofReal_pow]
    have hbase : (freq α x).re = 0 := by simp [freq]
    simp only [Complex.add_re,hbase,zero_add,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_pos (sq_pos_of_ne_zero (show e ≠ 0 from he')) hh.2
  have hspec : Eigen α S e (-x+ν*e^2) (Λp e) := by
    obtain ⟨v,hv,hnv,hw⟩ := h.2
    obtain ⟨hη,hu',hspeed⟩ := hS'
    refine ⟨v,hv,hnv,?_⟩
    change _ = (freq α x + (e:ℂ)^2 * shift α (r e)) • v
    rw [← hw]
    funext j
    simp only [linearized,hη,hu',hspeed,ν]
  exact ⟨⟨hh.1.1.le,hh.1.2⟩,hplus,by simpa [Λm] using hplus,hspec,hspec.mirror⟩

end HPTBW.Paper
