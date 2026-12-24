import HPTBW.HigherOrder.Coupling.LeadingJets

/-!
# Residual equations for the leading rows

See `residual_an` and `equations`.
-/

noncomputable section
namespace HPTBW.General.Leading.Path
open Five Paper Filter Topology
set_option maxHeartbeats 900000
variable {a x : ℝ} {p : ℕ} {Y : YType} (c : Path) (v : AllOp.Col p a x Y 0)

def H (t : Two) := v.h (c.atPt t)
def V (t : Two) := v.r (c.atPt t)
def residual (i : ℕ) (t : Two) :=
  AllOp.entry v (-(i:ℤ)) (c.atPt t) * (AllOp.weight (-(i:ℤ)):ℂ) / c.qi x i t

theorem ah : AnalyticAt ℂ (c.H v) (0,0) :=
  (show AnalyticAt ℂ v.h (c.atPt (0,0)) by rw [at_zero]; exact v.ah).comp c.an

theorem ar : AnalyticAt ℂ (c.V v) (0,0) :=
  (show AnalyticAt ℂ v.r (c.atPt (0,0)) by rw [at_zero]; exact v.ar).comp c.an

theorem residual_an (hx : 0 < x) (i : ℕ) : AnalyticAt ℂ (c.residual v i) (0,0) := by
  have hr : AnalyticAt ℂ (fun t => v.R (c.atPt t)) (0,0) :=
    (show AnalyticAt ℂ v.R (c.atPt (0,0)) by rw [at_zero]; exact v.aR).comp c.an
  exact ((unpack_an (-(i:ℤ)) hr).mul analyticAt_const).div (c.qi_an x i) (c.qi_ne hx i)

private theorem algebra {q w f k h r a b d l : ℂ} (hq : q ≠ 0) (hw : w ≠ 0)
    (h1 : (f-q)/w*h+q/w*(r+a+b) = 0)
    (h2 : l = k/w*h+(f-q)/w*r+q/w*d) :
    r = h - (f/q*h + a + b) ∧ l*w/q = k/q*h - r + f/q*r + d := by
  constructor
  · field_simp at h1 ⊢
    linear_combination h1
  · rw [h2]
    field_simp
    ring

theorem equations (hx : 0 < x) (i : ℕ) :
    ∀ᶠ e : ℝ in 𝓝 0, let t : Two := (e,0)
    let j := -(i:ℤ)
    (unpack (c.V v t) j = unpack (c.H v t) j -
      (c.U a x i t * unpack (c.H v t) j + unpack (wc (velN Y t) (c.H v t)) j +
        unpack (wc (eta Y t) (c.V v t)) j)) ∧
    (c.residual v i t = c.K a x Y i t * unpack (c.H v t) j - unpack (c.V v t) j +
      c.U a x i t * unpack (c.V v t) j + unpack (wc (velN Y t) (c.V v t)) j) ∧
    (if i = 0 ∨ i = p then unpack (c.H v t) j = if i = 0 then 1 else 0
      else c.residual v i t = 0) := by
  have ht : Tendsto (fun e : ℝ => ((e:ℂ),(0:ℂ))) (𝓝 0) (𝓝 ((0,0):Two)) :=
    (by simpa using Complex.continuous_ofReal.tendsto (0:ℝ) :
      Tendsto (fun e : ℝ => (e:ℂ)) (𝓝 0) (𝓝 0)).prodMk_nhds tendsto_const_nhds
  filter_upwards [c.limit.eventually v.eqn,c.realX,
    ht.eventually ((c.qi_an x i).continuousAt.eventually_ne (c.qi_ne hx i))] with e he hX hn
  let t : Two := (e,0)
  let j := -(i:ℤ)
  have heq : AllOp.embed (c.atReal e) = c.atPt t := by
    simp only [AllOp.embed,atReal,atPt,t,← hX]
  have hq : (AllOp.q x (c.atReal e) j:ℂ) = c.qi x i t := by
    simp only [AllOp.q,atReal,qi,t,j,Int.cast_neg,Int.cast_natCast,sub_neg_eq_add]
    push_cast
    rw [← hX]
    ring
  have hk : c.K a x Y i t =
      (tau Y t * (Real.tanh (a*AllOp.q x (c.atReal e) j):ℂ) / (Real.tanh a:ℂ)) / c.qi x i t := by
    rw [K,Six.shiftedK,Complex.ofReal_tanh,Complex.ofReal_tanh,Complex.ofReal_mul,hq,qi,div_div]
    ring
  have hw := Complex.ofReal_ne_zero.mpr (AllOp.weight_pos j).ne'
  specialize he j
  simp only [AllOp.U,AllOp.Q,AllOp.K,heq,hq,show AllOp.ep (c.atPt t) = t from rfl] at he
  have hh := algebra hn hw he.1 he.2.1
  refine ⟨hh.1,?_,?_⟩
  · rw [hk]
    exact hh.2
  · have hb := he.2.2
    simp only [j,neg_eq_zero,Int.natCast_eq_zero,neg_inj,Int.ofNat_inj] at hb
    split
    · next h => rw [ite_eq_left h] at hb; exact hb
    · next h =>
      rw [ite_eq_right h] at hb
      unfold residual AllOp.entry
      rw [hb,zero_mul,zero_div]

end HPTBW.General.Leading.Path
