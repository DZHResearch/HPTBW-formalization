import HPTBW.Stokes.Raw
import Mathlib.Tactic.Module

/-! Local uniqueness in unweighted ℓ¹. No analytic dependence of the
competing branches is assumed. The amplitude condition fixes both carriers
by evenness. In the speed equation we estimate a *product* with the
difference of the speeds, avoiding division by a vanishing amplitude. -/

noncomputable section
open Filter Topology
namespace HPTBW.Paper

private def nonlin (a b : Wiener) := convL a b + (1/2:ℂ) • convL b b
private def firstRes (a b : Wiener) (d : ℂ) := convL a b - d • a
private def bothRes (a b : Wiener) (d : ℂ) := nonlin a b - d • (a+b)

private def System (R : Wiener →L[ℂ] Wiener) (q : Wiener)
    (e : ℂ) (a b : Wiener) (d : ℂ) : Prop :=
  a = e • q + R (bothRes a b d) ∧
  b = a + d • a - convL a b ∧
  (a 1 + b 1)*d = nonlin a b 1 ∧ a 1 = e/2

variable {a b c t : Wiener} {r : ℝ} {d s : ℂ}

private theorem conv_diff (hb : ‖b‖ ≤ r) (hc : ‖c‖ ≤ r) :
    ‖convL a b - convL c t‖ ≤ r*(‖a-c‖+‖b-t‖) := by
  have he : convL a b - convL c t = convL (a-c) b + convL c (b-t) := by
    rw [map_sub, map_sub, sub_apply]
    abel
  rw [he, mul_add, mul_comm r ‖a-c‖]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_convL_le _ _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  · exact (norm_convL_le _ _).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))

private theorem nonlin_diff (hb : ‖b‖ ≤ r) (hc : ‖c‖ ≤ r) (ht : ‖t‖ ≤ r) :
    ‖nonlin a b - nonlin c t‖ ≤ 2*r*(‖a-c‖+‖b-t‖) := by
  unfold nonlin
  rw [add_sub_add_comm, ← smul_sub]
  apply (norm_add_le _ _).trans
  rw [norm_smul, show ‖(1/2:ℂ)‖ = 1/2 by norm_num [norm_div]]
  have hr := (norm_nonneg b).trans hb
  linarith only [conv_diff (a:=a) (t:=t) hb hc, conv_diff (a:=b) (t:=t) hb ht,
    mul_nonneg hr (norm_nonneg (a-c))]

private theorem smul_diff (hd : ‖d‖ ≤ r) (a c : Wiener) :
    ‖d • a - s • c‖ ≤ r*‖a-c‖ + ‖d-s‖*‖c‖ := by
  rw [show d • a - s • c = d • (a-c) + (d-s) • c by module]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul]
  exact add_le_add_left (mul_le_mul_of_nonneg_right hd (norm_nonneg _)) _

private theorem residual_diff (hb : ‖b‖ ≤ r) (hc : ‖c‖ ≤ r)
    (ht : ‖t‖ ≤ r) (hd : ‖d‖ ≤ r) (a : Wiener) (s : ℂ) :
    let B := r*(‖a-c‖+‖b-t‖) + ‖d-s‖*(‖c‖+‖t‖)
    ‖firstRes a b d - firstRes c t s‖ ≤ 2*B ∧
    ‖bothRes a b d - bothRes c t s‖ ≤ 3*B := by
  dsimp only
  have hr := (norm_nonneg b).trans hb
  constructor
  · unfold firstRes
    rw [sub_sub_sub_comm]
    apply (norm_sub_le _ _).trans
    linarith only [conv_diff (a:=a) (t:=t) hb hc, smul_diff (s:=s) hd a c,
      mul_nonneg hr (norm_nonneg (b-t)), mul_nonneg (norm_nonneg (d-s)) (norm_nonneg c),
      mul_nonneg (norm_nonneg (d-s)) (norm_nonneg t)]
  · unfold bothRes
    rw [sub_sub_sub_comm]
    apply (norm_sub_le _ _).trans
    have hm := smul_diff (s:=s) hd (a+b) (c+t)
    rw [add_sub_add_comm] at hm
    linarith only [nonlin_diff (a:=a) hb hc ht, hm,
      mul_le_mul_of_nonneg_left (norm_add_le (a-c) (b-t)) hr,
      mul_le_mul_of_nonneg_left (norm_add_le c t) (norm_nonneg (d-s)),
      mul_nonneg (norm_nonneg (d-s)) (norm_nonneg c),
      mul_nonneg (norm_nonneg (d-s)) (norm_nonneg t)]

variable {R : Wiener →L[ℂ] Wiener} {q : Wiener} {e v : ℂ}

private theorem profile_diff (h : System R q e a b d) (h' : System R q v c t s)
    (hb : ‖b‖ ≤ r) (hc : ‖c‖ ≤ r) (ht : ‖t‖ ≤ r) (hd : ‖d‖ ≤ r) :
    let D := ‖a-c‖ + ‖b-t‖
    let B := r*D + ‖d-s‖*(‖c‖+‖t‖)
    D ≤ 2*‖q‖*‖e-v‖ + (6*‖R‖+2)*B ∧ ‖(a-c)-(b-t)‖ ≤ 2*B := by
  dsimp only
  obtain ⟨h₁,h₂⟩ := residual_diff hb hc ht hd a s
  have he : a-c = (e-v) • q + R (bothRes a b d - bothRes c t s) := by
    rw [sub_smul, map_sub, ← add_sub_add_comm]
    exact congrArg₂ (· - ·) h.1 h'.1
  have hf : (a-c)-(b-t) = firstRes a b d - firstRes c t s := by
    unfold firstRes
    nth_rw 1 [h.2.1, h'.2.1]
    abel
  rw [hf]
  refine ⟨?_,h₁⟩
  have hm := (norm_add_le ((e-v) • q) (R (bothRes a b d - bothRes c t s)))
  rw [← he, norm_smul] at hm
  have hn := (R.le_opNorm (bothRes a b d - bothRes c t s)).trans
    (mul_le_mul_of_nonneg_left h₂ (norm_nonneg R))
  have hp := norm_sub_le (a-c) ((a-c)-(b-t))
  rw [sub_sub_cancel, hf] at hp
  linarith only [hm, hn, hp, h₁]

private theorem speed_diff (h : System R q e a b d) (h' : System R q v c t s)
    (hb : ‖b‖ ≤ r) (hc : ‖c‖ ≤ r) (ht : ‖t‖ ≤ r) (hd : ‖d‖ ≤ r) :
    ‖d-s‖*‖c 1 + t 1‖ ≤ 3*r*(‖a-c‖+‖b-t‖) := by
  have he : (d-s)*(c 1+t 1) = (nonlin a b - nonlin c t) 1 -
      d*((a-c)+(b-t)) 1 := by
    simp only [lp.coeFn_sub, lp.coeFn_add, Pi.add_apply, Pi.sub_apply]
    rw [← h.2.2.1, ← h'.2.2.1]
    ring
  rw [← norm_mul, he]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  have hn := (lp.norm_apply_le_norm one_ne_zero (nonlin a b - nonlin c t) 1).trans
    (nonlin_diff hb hc ht)
  have hm := mul_le_mul hd
    ((lp.norm_apply_le_norm one_ne_zero ((a-c)+(b-t)) 1).trans (norm_add_le _ _))
    (norm_nonneg _) ((norm_nonneg d).trans hd)
  linarith only [hn, hm]

/-- Absorb the small multiples before cancelling the nonzero profile norm. -/
private theorem absorb {A K D M δ E m : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hD : 0 ≤ D) (hM : 0 < M) (hδ : 0 ≤ δ)
    (hr₁ : (K+2*A)*r < 1/2) (hr₂ : (K+6*K*A)*r < 1)
    (hp : D ≤ K*(r*D + δ*M)) (hb : δ*m ≤ 3*r*D)
    (hc : M ≤ A*E + K*(r*M)) (he : E ≤ m + 2*(r*M)) :
    D = 0 ∧ δ = 0 := by
  have hm : M ≤ 2*A*m := by
    linarith only [hc, mul_le_mul_of_nonneg_left he hA, mul_lt_mul_of_pos_right hr₁ hM]
  have hz : δ*M ≤ 6*A*r*D := by
    linarith only [mul_le_mul_of_nonneg_left hm hδ, mul_le_mul_of_nonneg_left hb hA]
  have hd : D = 0 := by
    by_contra hn
    have hd' : 0 < D := lt_of_le_of_ne hD (Ne.symm hn)
    linarith only [hp, mul_le_mul_of_nonneg_left hz hK, mul_lt_mul_of_pos_right hr₂ hd']
  refine ⟨hd, ?_⟩
  rw [hd, mul_zero] at hz
  exact le_antisymm (nonpos_of_mul_nonpos_left hz hM) hδ

private theorem system_unique (h : System R q e a b d) (h' : System R q e c t s)
    (he : e ≠ 0) (hb : ‖b‖ ≤ r) (hc : ‖c‖ ≤ r) (ht : ‖t‖ ≤ r)
    (hd : ‖d‖ ≤ r) (hs : ‖s‖ ≤ r)
    (hr₁ : (6*‖R‖+2 + 2*(2*‖q‖))*r < 1/2)
    (hr₂ : ((6*‖R‖+2) + 6*(6*‖R‖+2)*(2*‖q‖))*r < 1) :
    a = c ∧ b = t ∧ d = s := by
  have hr := (norm_nonneg b).trans hb
  have hzero : System R q 0 0 0 0 := by
    simp [System, bothRes, nonlin]
  have hzp := profile_diff h' hzero ht (by simpa) (by simpa) hs
  simp only [sub_zero, norm_zero, add_zero, mul_zero] at hzp
  have he' : ‖e‖ ≤ ‖c 1+t 1‖ + 2*(r*(‖c‖+‖t‖)) := by
    have hsum : e = (c 1+t 1)+(c-t) 1 := by
      rw [lp.coeFn_sub, Pi.sub_apply, h'.2.2.2]
      ring
    exact (congrArg norm hsum).le.trans ((norm_add_le _ _).trans
      (add_le_add le_rfl ((lp.norm_apply_le_norm one_ne_zero (c-t) 1).trans hzp.2)))
  have hm : 0 < ‖c‖+‖t‖ := by
    have hn : c ≠ 0 := by
      intro hz
      have hq := h'.2.2.2
      rw [hz] at hq
      exact (div_ne_zero he two_ne_zero) hq.symm
    exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hn) (norm_nonneg _)
  have hp := (profile_diff h h' hb hc ht hd).1
  rw [sub_self, norm_zero, mul_zero, zero_add] at hp
  obtain ⟨hD,hδ⟩ := absorb (by positivity : 0 ≤ 2*‖q‖)
    (by positivity : 0 ≤ 6*‖R‖+2) (add_nonneg (norm_nonneg (a-c)) (norm_nonneg (b-t)))
    hm (norm_nonneg (d-s)) hr₁ hr₂ hp (speed_diff h h' hb hc ht hd) hzp.1 he'
  have ha₀ : ‖a-c‖ = 0 := by linarith only [norm_nonneg (a-c), norm_nonneg (b-t), hD]
  rw [ha₀, zero_add] at hD
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp ha₀), sub_eq_zero.mp (norm_eq_zero.mp hD),
    sub_eq_zero.mp (norm_eq_zero.mp hδ)⟩

private theorem small_radius (A K : ℝ) :
    ∃ r : ℝ, 0 < r ∧ (K+2*A)*r < 1/2 ∧ (K+6*K*A)*r < 1 := by
  have hm (C L : ℝ) (h : 0 < L) : ∀ᶠ r in 𝓝[>] (0:ℝ), C*r < L := by
    have ht : Tendsto (fun r : ℝ => C*r) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Set.Ioi (0:ℝ)) (tendsto_id.const_mul C : Tendsto _ (𝓝 (0:ℝ)) _))
    exact ht.eventually (gt_mem_nhds h)
  have hp : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  exact (hp.and ((hm _ _ (by norm_num : (0:ℝ) < 1/2)).and
    (hm _ _ zero_lt_one))).exists

private theorem small_norm {E : Type*} [NormedAddCommGroup E] {u : ℝ → E}
    (ht : Tendsto u (𝓝 0) (𝓝 0)) (hr : 0 < r) :
    ∀ᶠ e in 𝓝 (0:ℝ), ‖u e‖ ≤ r := by
  have hn : Tendsto (fun e => ‖u e‖) (𝓝 0) (𝓝 0) := by simpa using ht.norm
  exact hn.eventually (ge_mem_nhds hr)

/-- Local uniqueness for any two small steady branches at the same nonzero
amplitude. Only the regularity and smallness in the definition of Branch
are needed. -/
theorem local_unique {α : ℝ} {S T : Stokes} (ha : 0 < α)
    (hs : Branch α S) (ht : Branch α T) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), S.η e = T.η e ∧ S.u e = T.u e ∧ S.c e = T.c e := by
  let q : Wiener := (1/2:ℂ) • phi
  obtain ⟨r,hr,h₁,h₂⟩ := small_radius (2*‖q‖) (6*‖Rop α‖+2)
  have hn : (c₀ α:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (carrier_c₀_pos ha).ne'
  have hall : ∀ᶠ e in 𝓝 (0:ℝ), e ≠ 0 →
      S.η e = T.η e ∧ S.u e = T.u e ∧ S.c e = T.c e := by
    filter_upwards [hs.2.2.2.2, ht.2.2.2.2, raw_eqs ha hs, raw_eqs ha ht,
      small_norm (rawU_tendsto ha hs) hr, small_norm (rawη_tendsto ht) hr,
      small_norm (rawU_tendsto ha ht) hr, small_norm (rawD_tendsto ha hs) hr,
      small_norm (rawD_tendsto ha ht) hr] with e hS hT h h' hb hc ht' hd hs'
    intro he
    obtain ⟨hη,hU,hD⟩ := system_unique (R := Rop α) (q := q)
      (a := rawη S e) (b := rawU α S e) (d := rawD α S e)
      (c := rawη T e) (t := rawU α T e) (s := rawD α T e)
      h h' (Complex.ofReal_ne_zero.mpr he) hb hc ht' hd hs' h₁ h₂
    refine ⟨?_,?_,?_⟩
    · funext j
      apply Complex.ofReal_injective
      rw [← rawη_apply hS, ← rawη_apply hT, hη]
    · funext j
      apply Complex.ofReal_injective
      apply (div_left_inj₀ hn).mp
      rw [← rawU_apply hS, ← rawU_apply hT, hU]
    · apply Complex.ofReal_injective
      exact (div_left_inj₀ hn).mp (sub_left_inj.mp hD)
  filter_upwards [hall.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with e hh he
  exact hh he

#check local_unique
#print axioms local_unique

end HPTBW.Paper
