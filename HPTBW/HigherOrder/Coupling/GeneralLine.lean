import HPTBW.HigherOrder.Coupling.GeneralInputs
import Mathlib.Tactic.LinearCombination

/-! Elementary limits on the auxiliary rational line. At t=0 the
frequency M is a signed rational expression. -/
noncomputable section
namespace HPTBW.General.Leading
open Set Filter Topology

private def A (n : ℕ) (t : ℝ) := T ((T t)^n)

private theorem A_add (n : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    A (n+1) t = (A n t + t)/(1+t*A n t) := by
  have form (s : ℝ) : T s = (1-s)/(1+s) := rfl
  have h : 0 < T t := div_pos (sub_pos.mpr ht') (by linarith)
  have h₁ : 1 + t*T ((T t)^n) = (1+t)*(1+T t^n*T t)/(1+T t^n) := by
    have e : (1+t)*T t = 1-t := by unfold T; field_simp
    rw [show (1+t)*(1+T t^n*T t) = 1+t+T t^n*(1-t) by rw [← e]; ring]
    rw [form (T t^n)]
    field_simp
    ring
  rw [A,A,pow_succ,h₁,form (T t^n*T t),form (T t^n)]
  have e : (1+t)*T t = 1-t := by unfold T; field_simp
  field_simp
  linear_combination - (T t)^n * e

private theorem A_limits (n : ℕ) :
    Tendsto (fun t => A n t / t) (𝓝[>] (0:ℝ)) (𝓝 (n:ℝ)) ∧
    Tendsto (fun t => ((n:ℝ)*t - A n t)/t^3) (𝓝[>] (0:ℝ))
      (𝓝 ((n:ℝ)*((n:ℝ)^2-1)/3)) := by
  induction n with
  | zero => simp [A,T_one]
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ih
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hd : Tendsto (fun t => 1+t*A n t) (𝓝[>] (0:ℝ)) (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1:ℝ))).add ((ht.pow 2).mul h₁)
      simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero] at h
      apply h.congr'
      filter_upwards [self_mem_nhdsWithin] with t h
      change 0 < t at h
      field_simp
    push_cast
    have h : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < 1 ∧ 1+t*A n t ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds zero_lt_one),
        hd.eventually_ne one_ne_zero] with t ht h1 h2
      exact ⟨ht,h1,h2⟩
    constructor
    · have hh := (h₁.add_const 1).div hd one_ne_zero
      rw [div_one] at hh
      apply hh.congr'
      filter_upwards [h] with t ⟨ht,ht',hn⟩
      simp only [A_add n ht ht',Pi.div_apply]
      field_simp
    · have hh := (h₂.add (h₁.const_mul ((n:ℝ)+1))).div hd one_ne_zero
      rw [div_one,show (n:ℝ)*((n:ℝ)^2-1)/3 + (n+1:ℝ)*n =
        (n+1:ℝ)*((n+1:ℝ)^2-1)/3 by ring] at hh
      apply hh.congr'
      filter_upwards [h] with t ⟨ht,ht',hn⟩
      simp only [A_add n ht ht',Pi.div_apply]
      field_simp
      ring

def onLine (p : ℕ) (t : ℝ) := data p (line p t)

theorem K_limit (p n : ℕ) (hn : 2 ≤ n) :
    Tendsto (fun t => (1-(onLine p t).K n)/t^2) (𝓝[>] (0:ℝ)) (𝓝 (((n:ℝ)^2-1)/3)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h := (A_limits n).2.div_const (n:ℝ)
  rw [show (n:ℝ)*((n:ℝ)^2-1)/3/n = ((n:ℝ)^2-1)/3 by field_simp] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  simp only [A,onLine,line,data,T_T ht]
  field_simp

private def R (p i : ℕ) (t : ℝ) := ((p*t-1)^2+4*t*i)/4

private theorem R_eq (p i : ℕ) {t : ℝ} (ht : 0 < t) :
    R p i t = t * Q (line p t) i := by
  unfold R Q line; dsimp
  field_simp

private theorem R_limit (p i : ℕ) : Tendsto (R p i) (𝓝[>] (0:ℝ)) (𝓝 (1/4)) := by
  have hc : Continuous (R p i) := by unfold R; fun_prop
  simpa [R] using hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto

theorem L_limit {p : ℕ} (hp : 4 ≤ p) (i : ℕ) (_hi : i ≤ p) :
    Tendsto (fun t => (onLine p t).L i) (𝓝[>] (0:ℝ)) (𝓝 2) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (((ht.const_mul (i:ℝ)).sub (((ht.const_mul (p:ℝ)).sub_const 1).div_const 2))).div
    (R_limit p i) (by norm_num)
  norm_num at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin, (R_limit p i).eventually_ne (by norm_num : (1:ℝ)/4 ≠ 0)]
    with t ht hr
  change 0 < t at ht
  rw [R_eq p i ht] at hr
  have hq := (mul_ne_zero_iff.mp hr).2
  simp only [Pi.div_apply,onLine,data,ell,M_line hp ht,R_eq p i ht]
  field_simp
  unfold Q
  ring

theorem D_limit {p : ℕ} (hp : 4 ≤ p) (i : ℕ) (hi : 0 < i) (_hip : i < p) :
    Tendsto (fun t => (onLine p t).D i/t^2) (𝓝[>] (0:ℝ)) (𝓝 (16*(i:ℝ)*(p-i))) := by
  have h := (tendsto_const_nhds (x := (i:ℝ)*(p-i))).div ((R_limit p i).pow 2) (by norm_num)
  rw [show (i:ℝ)*(p-i)/((1:ℝ)/4)^2=16*i*(p-i) by ring] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  simp only [Pi.div_apply,R_eq p i ht,onLine,D_line hp ht hi,mul_pow,div_div]
  ring_nf

end HPTBW.General.Leading
