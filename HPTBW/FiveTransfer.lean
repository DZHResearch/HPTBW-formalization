import HPTBW.SixTransfer
import HPTBW.FiveMain
/-! Compare the actual quintic center from FiveMatch against
any analytic joint center of a transverse Schur crossing. -/
noncomputable section
namespace HPTBW.Center
open Filter Topology Morse
set_option maxHeartbeats 1200000

def along5 (c : Five.Center) (e : ℝ) : X := (Five.dw c e,e,Five.dx c e)

theorem Joint.beta_transferAlong5 {A D C : Entry} {a d v w : ℝ} {z y : ℂ → ℂ}
    (h : Joint A D z y) (s : Crossing A D C a d v w) {c : Five.Center} {B : ℝ} {n : ℕ}
    (hA : Tendsto (fun e => A (along5 c e) / (e:ℂ)^n) (𝓝[≠] 0) (𝓝 0))
    (hD : Tendsto (fun e => D (along5 c e) / (e:ℂ)^n) (𝓝[≠] 0) (𝓝 0))
    (hC : Tendsto (fun e => C (along5 c e) / (e:ℂ)^n) (𝓝[≠] 0) (𝓝 (B:ℂ))) :
    Tendsto (fun e => beta (shift z y C) e / e^n) (𝓝[≠] 0) (𝓝 B) := by
  let u := fun e : ℝ => ((Five.dw c e:ℂ)-z e,(e:ℂ),(Five.dx c e:ℂ)-y e)
  have hz : ContinuousAt (fun e : ℝ => z e) 0 := by
    have h' : ContinuousAt z ((0:ℝ):ℂ) := by simpa using h.az.continuousAt
    exact h'.comp (f := Complex.ofReal) Complex.continuous_ofReal.continuousAt
  have hy : ContinuousAt (fun e : ℝ => y e) 0 := by
    have h' : ContinuousAt y ((0:ℝ):ℂ) := by simpa using h.ay.continuousAt
    exact h'.comp (f := Complex.ofReal) Complex.continuous_ofReal.continuousAt
  have hu : Tendsto u (𝓝[≠] 0) (𝓝 0) := by
    have hx : Continuous (Five.dx c) := by unfold Five.dx; fun_prop
    have hw : Continuous (Five.dw c) := by unfold Five.dw; fun_prop
    have hh : ContinuousAt u 0 :=
      (((Complex.continuous_ofReal.comp hw).continuousAt).sub hz).prodMk
        (Complex.continuous_ofReal.continuousAt.prodMk
          ((Complex.continuous_ofReal.comp hx).continuousAt.sub hy))
    have h0 : u 0 = 0 := by simp [u,Five.dx,Five.dw,h.z0,h.y0]
    exact (show Tendsto u (𝓝 0) (𝓝 0) by simpa only [h0] using hh.tendsto).mono_left
      nhdsWithin_le_nhds
  have he (f : Entry) (e : ℝ) : shift z y f (u e) = f (along5 c e) := by
    simp [shift,offset,u,along5]
  have hc : ∀ᶠ e in 𝓝 (0:ℂ), shift z y A (0,e,0) = 0 ∧ shift z y D (0,e,0) = 0 := by
    simpa [shift,offset] using h.eqn
  have hl := transfer_center (n := n) (B := (B:ℂ)) (h.crossing s) hu
    (.of_forall (fun _ => rfl)) hc
    (by simp only [he]; exact hA) (by simp only [he]; exact hD) (by simp only [he]; exact hC)
  have hr := Complex.continuous_re.continuousAt.tendsto.comp hl
  simp only [Function.comp_def,Complex.ofReal_re] at hr
  apply hr.congr'
  filter_upwards with e
  rw [← Complex.ofReal_pow,Complex.div_ofReal_re]
  rfl

end HPTBW.Center

namespace HPTBW.Five
open Filter Topology Paper

theorem match_limit {a : ℝ} {Y : YType} {c : Center} {k : ℤ} {v : Col a Y c k}
    (h : Match5 v) (j : ℤ) (hj : j = -1 ∨ j = -4) :
    Tendsto (fun e : ℝ => entry v j (e,0) / (e:ℂ)^5) (𝓝[≠] 0)
      (𝓝 (if j=k then 0 else (P3.b5 a:ℂ))) := by
  have hf : AnalyticAt ℂ (tail 6 (entry v j)) (0,0) :=
    tail_analytic 6 (unpack_an j (v.aR 0))
  have ht : Tendsto (fun e : ℝ => (e:ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun e : ℝ => ((e:ℂ), (0:ℂ))) (𝓝[≠] 0) (𝓝 ((0,0):Two)) :=
    ht.prodMk_nhds tendsto_const_nhds
  let b := if j=k then 0 else (P3.b5 a:ℂ)
  have hl := (tendsto_const_nhds (x := b)).add (ht.mul (hf.continuousAt.tendsto.comp hu))
  rw [zero_mul,add_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_mem_nhdsWithin] with e he
  have hn := Complex.ofReal_ne_zero.mpr (show e ≠ 0 from he)
  have hr := match_remainder h j hj ((e:ℂ),0)
  simp only [mul_zero] at hr
  change entry v j (e,0) - (e:ℂ)^5 * b = (e:ℂ)^6 * tail 6 (entry v j) (e,0) at hr
  change b + e * tail 6 (entry v j) (e,0) = _
  rw [eq_div_iff (pow_ne_zero _ hn)]
  linear_combination -hr

end HPTBW.Five
