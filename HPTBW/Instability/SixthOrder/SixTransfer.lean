import HPTBW.Instability.SixthOrder.SixCompare
import HPTBW.Instability.SixthOrder.SixMain
import HPTBW.HigherOrder.Discriminant.DiscriminantBridge
/-! Compare the actual sixth-order center from SixMatch against
any analytic joint center of a transverse Schur crossing. -/
noncomputable section
namespace HPTBW.Center
open Filter Topology Morse
set_option maxHeartbeats 1200000

theorem Joint.crossing {A D C : Entry} {a d v w : ℝ} {z y : ℂ → ℂ}
    (h : Joint A D z y) (s : Crossing A D C a d v w) :
    Crossing (shift z y A) (shift z y D) (shift z y C) a d v w := by
  refine ⟨h.analytic_shift s.hA,h.analytic_shift s.hD,h.analytic_shift s.hC,
    ?_,?_,?_,(h.dz_shift s.hA).trans s.Az,(h.dz_shift s.hD).trans s.Dz,
    (h.dz_shift s.hC).trans s.Cz,?_,?_,(h.dy_shift s.hC).trans s.Cy,s.sign,s.split⟩
  · simp [shift,h.offset_zero,s.A0]
  · simp [shift,h.offset_zero,s.D0]
  · simp [shift,h.offset_zero,s.C0]
  · rw [h.dy_shift s.hA,h.dz_shift s.hA,s.Ay]
  · rw [h.dy_shift s.hD,h.dz_shift s.hD,s.Dy]

def along (c : Six.Center) (e : ℝ) : X := (Six.dw c e,e,Six.dx c e)

theorem Joint.beta_transfer {A D C : Entry} {a d v w : ℝ} {z y : ℂ → ℂ}
    (h : Joint A D z y) (s : Crossing A D C a d v w) {c : Six.Center} {B : ℝ}
    (hA : Tendsto (fun e => A (along c e) / (e:ℂ)^6) (𝓝[≠] 0) (𝓝 0))
    (hD : Tendsto (fun e => D (along c e) / (e:ℂ)^6) (𝓝[≠] 0) (𝓝 0))
    (hC : Tendsto (fun e => C (along c e) / (e:ℂ)^6) (𝓝[≠] 0) (𝓝 (B:ℂ))) :
    Tendsto (fun e => beta (shift z y C) e / e^6) (𝓝[≠] 0) (𝓝 B) := by
  let u := fun e : ℝ => ((Six.dw c e:ℂ)-z e,(e:ℂ),(Six.dx c e:ℂ)-y e)
  have hz : ContinuousAt (fun e : ℝ => z e) 0 := by
    have h' : ContinuousAt z ((0:ℝ):ℂ) := by simpa using h.az.continuousAt
    exact h'.comp (f := Complex.ofReal) Complex.continuous_ofReal.continuousAt
  have hy : ContinuousAt (fun e : ℝ => y e) 0 := by
    have h' : ContinuousAt y ((0:ℝ):ℂ) := by simpa using h.ay.continuousAt
    exact h'.comp (f := Complex.ofReal) Complex.continuous_ofReal.continuousAt
  have hu : Tendsto u (𝓝[≠] 0) (𝓝 0) := by
    have hx : Continuous (Six.dx c) := by unfold Six.dx; fun_prop
    have hw : Continuous (Six.dw c) := by unfold Six.dw; fun_prop
    have hh : ContinuousAt u 0 :=
      (((Complex.continuous_ofReal.comp hw).continuousAt).sub hz).prodMk
        (Complex.continuous_ofReal.continuousAt.prodMk
          ((Complex.continuous_ofReal.comp hx).continuousAt.sub hy))
    have h0 : u 0 = 0 := by simp [u,Six.dx,Six.dw,h.z0,h.y0]
    exact (show Tendsto u (𝓝 0) (𝓝 0) by simpa only [h0] using hh.tendsto).mono_left
      nhdsWithin_le_nhds
  have he (f : Entry) (e : ℝ) : shift z y f (u e) = f (along c e) := by
    simp [shift,offset,u,along]
  have hc : ∀ᶠ e in 𝓝 (0:ℂ), shift z y A (0,e,0) = 0 ∧ shift z y D (0,e,0) = 0 := by
    simpa [shift,offset] using h.eqn
  have hl := transfer_center (n := 6) (B := (B:ℂ)) (h.crossing s) hu
    (.of_forall (fun _ => rfl)) hc
    (by simp only [he]; exact hA) (by simp only [he]; exact hD) (by simp only [he]; exact hC)
  have hr := Complex.continuous_re.continuousAt.tendsto.comp hl
  simp only [Function.comp_def,Complex.ofReal_re] at hr
  apply hr.congr'
  filter_upwards with e
  rw [← Complex.ofReal_pow,Complex.div_ofReal_re]
  rfl

end HPTBW.Center

namespace HPTBW.Six
open Filter Topology Five Paper

theorem match_limit {a : ℝ} {Y : YType} {c : Center} {k : ℤ} {v : Col a Y c k}
    (h : Match6 v) (j : ℤ) (hj : j = -1 ∨ j = -5) :
    Tendsto (fun e : ℝ => entry v j (e,0) / (e:ℂ)^6) (𝓝[≠] 0)
      (𝓝 (if j=k then 0 else (P4.b6 a:ℂ))) := by
  have hf : AnalyticAt ℂ (tail 7 (entry v j)) (0,0) :=
    tail_analytic 7 (unpack_an j (v.aR 0))
  have ht : Tendsto (fun e : ℝ => (e:ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun e : ℝ => ((e:ℂ), (0:ℂ))) (𝓝[≠] 0) (𝓝 ((0,0):Two)) :=
    ht.prodMk_nhds tendsto_const_nhds
  let b := if j=k then 0 else (P4.b6 a:ℂ)
  have hl := (tendsto_const_nhds (x := b)).add (ht.mul (hf.continuousAt.tendsto.comp hu))
  rw [zero_mul,add_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_mem_nhdsWithin] with e he
  have hn := Complex.ofReal_ne_zero.mpr (show e ≠ 0 from he)
  have hr := match_remainder h j hj ((e:ℂ),0)
  simp only [mul_zero] at hr
  change entry v j (e,0) - (e:ℂ)^6 * b = (e:ℂ)^7 * tail 7 (entry v j) (e,0) at hr
  change b + e * tail 7 (entry v j) (e,0) = _
  rw [eq_div_iff (pow_ne_zero _ hn)]
  linear_combination -hr

end HPTBW.Six
