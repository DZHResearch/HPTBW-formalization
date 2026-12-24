import HPTBW.HigherOrder.Resonance.ResonanceBranch
import HPTBW.HigherOrder.Coupling.GeneralCorrection
import Mathlib.Tactic.LinearCombination

/-! The exact two-variable germ of the collision in deep water.
Set E=exp(-2a), Z=exp(-2ax). The first frequency m obeys
m = C + D x and m² = A x. Rationalization selects the finite
root even when D vanishes. -/
noncomputable section
namespace HPTBW.General
open Filter Topology Real

private abbrev Plane := ℝ × ℝ
private def T (v : ℝ) := (1-v)/(1+v)
private def A (u : Plane) := T u.2 / T u.1
private def B (p : ℕ) (u : Plane) := T (u.2*u.1^p) / T u.1
private def C (p : ℕ) (u : Plane) := ((p:ℝ)-B p u)/2
private def D (p : ℕ) (u : Plane) := (A u-B p u)/(2*(p:ℝ))
private def L (p : ℕ) (u : Plane) := A u - 2*C p u*D p u
private def disc (p : ℕ) (u : Plane) := L p u ^ 2 - 4 * D p u ^ 2 * C p u ^ 2

def X (p : ℕ) (u : ℝ × ℝ) := 2 * C p u ^ 2 / (L p u + sqrt (disc p u))

private theorem T_an : AnalyticAt ℝ T 0 :=
  (analyticAt_const.sub analyticAt_id).div (analyticAt_const.add analyticAt_id)
    (show (1:ℝ)+0 ≠ 0 by norm_num)

private theorem CDL_an (p : ℕ) : AnalyticAt ℝ (C p) (0,0) ∧
    AnalyticAt ℝ (D p) (0,0) ∧ AnalyticAt ℝ (L p) (0,0) := by
  have h₁ : AnalyticAt ℝ (fun u : Plane => u.1) (0,0) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _
  have h₂ : AnalyticAt ℝ (fun u : Plane => u.2) (0,0) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _
  have hT := T_an.comp (g := T) (f := fun u : Plane => u.1) h₁
  have hA : AnalyticAt ℝ A (0,0) := (T_an.comp (g := T) (f := fun u : Plane => u.2) h₂).div hT
    (show T 0 ≠ 0 by norm_num [T])
  have hZ : AnalyticAt ℝ T ((0:ℝ)*0^p) := by simpa using T_an
  have hB : AnalyticAt ℝ (B p) (0,0) :=
    (hZ.comp (g := T) (f := fun u : Plane => u.2*u.1^p) (h₂.mul (h₁.pow p))).div hT
      (show T 0 ≠ 0 by norm_num [T])
  have hc : AnalyticAt ℝ (C p) (0,0) :=
    (analyticAt_const.sub hB).div analyticAt_const (by norm_num)
  have hd : AnalyticAt ℝ (D p) (0,0) := (hA.sub hB).div_const
  exact ⟨hc,hd,hA.sub ((analyticAt_const.mul hc).mul hd)⟩

theorem X_analytic {p : ℕ} (_hp : 4 ≤ p) : AnalyticAt ℝ (X p) (0,0) := by
  obtain ⟨hc,hd,hl⟩ := CDL_an p
  have hdis : AnalyticAt ℝ (disc p) (0,0) :=
    (hl.pow 2).sub ((analyticAt_const.mul (hd.pow 2)).mul (hc.pow 2))
  have h0 : disc p (0,0) = 1 := by simp [disc,L,D,A,B,T]
  have hs := (sqrt_analytic (show 0 < disc p (0,0) by simp [h0])).comp
    (f := disc p) hdis
  exact (analyticAt_const.mul (hc.pow 2)).div (hl.add hs)
    (show L p (0,0) + sqrt (disc p (0,0)) ≠ 0 by norm_num [h0,L,D,A,B,T])

theorem X_zero {p : ℕ} (_hp : 4 ≤ p) : X p (0,0) = deepX p := by
  simp [X,disc,L,D,C,A,B,T,deepX]
  ring

theorem X_slice {p : ℕ} (_hp : 4 ≤ p) :
    ∀ᶠ e in 𝓝 (0:ℝ), X p (e,0) = (p*((1-e)/(1+e))-1)^2/(4*((1-e)/(1+e))) := by
  filter_upwards [T_an.continuousAt.eventually (lt_mem_nhds (show 0 < T 0 by norm_num [T]))]
    with e he
  change X p (e,0) = (p*T e-1)^2/(4*T e)
  have hA : A (e,0) = 1 / T e := by simp [A, show T 0 = 1 by norm_num [T]]
  have hB : B p (e,0) = 1 / T e := by simp [B,show T 0 = 1 by norm_num [T]]
  have hD : D p (e,0) = 0 := by simp [D,hA,hB]
  have hL : L p (e,0) = 1/T e := by simp [L,hD,hA]
  simp only [X,disc,hL,hD,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,sub_zero,
    sqrt_sq (one_div_pos.mpr he).le,C,hB]
  field_simp
  ring

private theorem physical_quadratic {a : ℝ} {p : ℕ} (hp : 1 < (p:ℝ)) (ha : 0 < a) :
    let u := (small a, small (a * loc p a))
    let x := loc p a
    x * (L p u - D p u ^ 2 * x) = C p u ^ 2 := by
  let x := loc p a
  let u := (small a, small (a * x))
  obtain ⟨hx,he⟩ := loc_spec hp ha
  have hpp := zero_lt_one.trans hp
  have hA : wave a x ^ 2 = A u * x := by
    rw [wave_sq ha hx,tanh_small,tanh_small]
    change x * T (small (a*x)) / T (small a) = T (small (a*x)) / T (small a) * x
    ring
  have hB : wave a (x+p) ^ 2 = B p u * (x+p) := by
    have h : small (a*(x+p)) = small (a*x) * small a ^ p := by
      unfold small
      rw [← exp_nat_mul,← exp_add]
      congr 1
      ring
    rw [wave_sq ha (add_pos hx hpp),tanh_small,tanh_small,h]
    change (x+p) * T (small (a*x)*small a^p) / T (small a) =
      T (small (a*x)*small a^p) / T (small a) * (x+p)
    ring
  have hm : wave a x = C p u + D p u * x := by
    have hw : wave a (x+p) = p - wave a x := by
      unfold sumWave at he
      unfold x
      linarith
    rw [hw] at hB
    unfold C D
    field_simp
    linear_combination hA - hB
  rw [hm] at hA
  change x * (A u - 2*C p u*D p u - D p u ^ 2 * x) = C p u ^ 2
  linear_combination -hA

private theorem small_root {x L D C : ℝ} (h : x*(L-D^2*x) = C^2)
    (hl : 0 < L) (hpos : 0 < L - 2 * D^2 * x) :
    x = 2*C^2 / (L + sqrt (L^2 - 4*D^2*C^2)) := by
  have hd : L^2 - 4*D^2*C^2 = (L-2*D^2*x)^2 := by
    rw [← h]
    ring
  rw [hd,sqrt_sq hpos.le]
  apply (eq_div_iff (add_pos hl hpos).ne').mpr
  linear_combination 2*h

theorem X_phys {p : ℕ} (hp : 4 ≤ p) :
    ∀ᶠ a in atTop, loc p a = X p (small a, small (a * loc p a)) := by
  have hp' : 3 < (p:ℝ) := by exact_mod_cast (show 3 < p by omega)
  have hp1 : 1 < (p:ℝ) := by linarith
  let u := fun a => (small a,small (a * loc p a))
  have hx := loc_limit hp1
  have hu : Tendsto u atTop (𝓝 (0,0)) :=
    small_zero.prodMk_nhds (small_product (zero_lt_one.trans (deepX_gt hp')) hx)
  obtain ⟨_,hd,hl⟩ := CDL_an p
  have hL : Tendsto (fun a => L p (u a)) atTop (𝓝 1) := by
    have h := hl.continuousAt.tendsto.comp hu
    rw [show L p (0,0) = 1 by simp [L,D,A,B,T]] at h
    exact h
  have hD : Tendsto (fun a => D p (u a)) atTop (𝓝 0) := by
    have h := hd.continuousAt.tendsto.comp hu
    rw [show D p (0,0) = 0 by simp [D,A,B,T]] at h
    exact h
  have hpos := hL.sub (((hD.pow 2).const_mul 2).mul hx)
  norm_num at hpos
  filter_upwards [eventually_gt_atTop 0,hL.eventually (lt_mem_nhds zero_lt_one),
    hpos.eventually (lt_mem_nhds zero_lt_one)] with a ha h₁ h₂
  exact small_root (physical_quadratic hp1 ha) h₁ h₂

end HPTBW.General
