import HPTBW.HigherOrder.Operator.AllOpBase
import Mathlib.Tactic.LinearCombination

/-!
# Symmetry and reality of the reduced matrix

See `realPoint_lim` and `real_reduced`.
-/
noncomputable section
open Filter Topology ComplexConjugate
namespace HPTBW.AllOp
open Paper Five
set_option maxHeartbeats 1200000

private def defect (a g h : W) (j : ℤ) :=
  unpack (wc a g) j * unpack h j - unpack (wc a h) j * unpack g j

private theorem defect_sum {a : W} (ha : reflectW a = a) (g h : W) :
    HasSum (defect a g h) 0 := by
  have hs (v : W) : Summable (fun j => ‖unpack v j‖) := by simpa using unpack_summable v 0
  let b (j k : ℤ) := unpack a (j-k) * unpack g k * unpack h j
  have hb : Summable (Function.uncurry b) := by
    have hm := Summable.mul_of_nonneg (hs h) (hs g) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    apply (hm.mul_left (∑' i, ‖unpack a i‖)).of_norm_bounded
    rintro ⟨j,k⟩
    simp only [Function.uncurry,b,norm_mul]
    rw [mul_assoc,mul_comm ‖unpack g k‖]
    exact mul_le_mul_of_nonneg_right ((hs a).le_tsum (j-k) (fun _ _ => norm_nonneg _)) (by positivity)
  have h1 (j) : unpack (wc a g) j * unpack h j = ∑' k, b j k := by
    rw [unpack_wc,← tsum_mul_right]
  have h2 (k) : unpack (wc a h) k * unpack g k = ∑' j, b j k := by
    rw [unpack_wc,← tsum_mul_right]
    apply tsum_congr
    intro j
    rw [show k-j = -(j-k) by omega,← unpack_reflectW,ha]
    unfold b
    ring
  have hc : HasSum (fun j => ∑' k, b j k) (∑' j, ∑' k, b j k) := hb.prod.hasSum
  have hd : HasSum (fun k => ∑' j, b j k) (∑' j, ∑' k, b j k) := by
    rw [← hb.tsum_comm]
    exact hb.prod_symm.prod.hasSum
  unfold defect
  simpa only [h1,h2,sub_self] using hc.sub hd

/-- At fixed parameters, two columns use the same diagonal multipliers.
A zero wave number forces both components to vanish. -/
structure State (p : ℕ) (k : ℤ) (u d t : ℤ → ℂ) (v e h r R : W) : Prop where
  first : ∀ j, u j * unpack h j + d j * (unpack r j + unpack (wc v h) j + unpack (wc e r) j) = 0
  second : ∀ j, unpack R j = t j * unpack h j + u j * unpack r j + d j * unpack (wc v r) j
  boundary : ∀ j, if j = 0 ∨ j = -(p:ℤ) then unpack h j = if j = k then 1 else 0 else unpack R j = 0

variable {p : ℕ} {k l : ℤ} {u d t : ℤ → ℂ} {v e h r R g b S : W}

theorem State.swap (A : State p k u d t v e h r R) (B : State p l u d t v e g b S)
    (hv : reflectW v = v) (he : reflectW e = e)
    (hn : ∀ j, d j = 0 → u j ≠ 0 ∧ ¬(j = 0 ∨ j = -(p:ℤ))) (hk : k = 0 ∨ k = -(p:ℤ)) (hl : l = 0 ∨ l = -(p:ℤ)) :
    unpack R l / d l = unpack S k / d k := by
  let f (j : ℤ) := unpack R j / d j * unpack g j
  let z (j : ℤ) := unpack S j / d j * unpack h j
  have h0 : HasSum (fun j => f j - z j) 0 := by
    have hh (j : ℤ) : f j - z j =
        defect v r g j + defect v h b j + defect e r b j := by
      have a1 := A.first j
      have a2 := A.second j
      have b1 := B.first j
      have b2 := B.second j
      unfold f z defect
      by_cases hd : d j = 0
      · obtain ⟨hu,hc⟩ := hn j hd
        have ha := A.boundary j
        have hb := B.boundary j
        rw [ite_eq_right hc] at ha hb
        simp [hd,hu] at a1 b1
        simp [ha,hb,a1,b1,hd,hu,eq_comm (a := (0:ℂ))] at a2 b2
        simp [a1,b1,a2,b2,hd]
      · field_simp
        linear_combination unpack g j*a2 - unpack h j*b2 - unpack b j*a1 + unpack r j*b1
    simpa only [hh,zero_add] using
      ((defect_sum hv r g).add (defect_sum hv h b)).add (defect_sum he r b)
  have hf : HasSum f (f l) := by
    apply hasSum_single
    intro j hj
    by_cases hc : j = 0 ∨ j = -(p:ℤ)
    · have h' := B.boundary j
      rw [ite_eq_left hc,ite_eq_right hj] at h'
      simp [f,h']
    · have h' := A.boundary j
      rw [ite_eq_right hc] at h'
      simp [f,h']
  have hz : HasSum z (z k) := by
    apply hasSum_single
    intro j hj
    by_cases hc : j = 0 ∨ j = -(p:ℤ)
    · have h' := A.boundary j
      rw [ite_eq_left hc,ite_eq_right hj] at h'
      simp [z,h']
    · have h' := B.boundary j
      rw [ite_eq_right hc] at h'
      simp [z,h']
  have eq := sub_eq_zero.mp ((hf.sub hz).unique h0)
  have ha := A.boundary k
  have hb := B.boundary l
  rw [ite_eq_left hk,ite_eq_left rfl] at ha
  rw [ite_eq_left hl,ite_eq_left rfl] at hb
  simpa only [f,z,ha,hb,mul_one] using eq

theorem State.bar (A : State p k u d t v e h r R)
    (hu : ∀ j, conj (u j) = u j) (hd : ∀ j, conj (d j) = d j)
    (ht : ∀ j, conj (t j) = t j) (hv : conjW v = v) (he : conjW e = e) :
    State p k u d t v e (conjW h) (conjW r) (conjW R) := by
  constructor
  · intro j
    have hh := congrArg conj (A.first j)
    simp only [map_zero,map_mul,map_add,hu,hd,← unpack_conjW,conjW_wc,hv,he] at hh
    exact hh
  · intro j
    have hh := congrArg conj (A.second j)
    simp only [map_mul,map_add,ht,hu,hd,← unpack_conjW,conjW_wc,hv] at hh
    exact hh
  · intro j
    have hh := A.boundary j
    split at hh <;> rename_i hc
    · simp [hc,hh,apply_ite conj]
    · simp [hc,hh]

variable {a x : ℝ} {Y : YType}

def reduced (c : Col p a x Y k) (j : ℤ) (w : Point) :=
  entry c j w * (weight j:ℂ) / ((x:ℂ)+w.2.1-(j:ℂ))

theorem reduced_eq (c : Col p a x Y k) (j : ℤ) (w : RealPt) :
    reduced c j (embed w) = unpack (c.R (embed w)) j / Q x w j := by
  unfold reduced entry Q q embed
  push_cast
  rw [div_div_eq_mul_div]

theorem state (c : Col p a x Y k) :
    ∀ᶠ w : RealPt in 𝓝 0,
    State p k (U a x w) (Q x w) (K a x Y w) (velN Y (ep (embed w))) (eta Y (ep (embed w)))
      (c.h (embed w)) (c.r (embed w)) (c.R (embed w)) := by
  exact c.eqn.mono fun _ h => ⟨fun j => (h j).1,fun j => (h j).2.1,fun j => (h j).2.2⟩

theorem regular_q (ha : 0 < a) (hx : 0 < x) (p : ℕ) :
    ∀ᶠ w : RealPt in 𝓝 0, ∀ j, Q x w j = 0 →
      U a x w j ≠ 0 ∧ ¬(j = 0 ∨ j = -(p:ℤ)) := by
  have hf : ContinuousAt (fun w : RealPt => freq a x (embed w)) 0 := by unfold freq embed; fun_prop
  have h0 : freq a x (embed 0) ≠ 0 := by
    have h := wave_pos ha hx
    simpa only [freq,embed,Prod.snd_zero,add_zero] using Complex.ofReal_ne_zero.mpr (show x+wave a x ≠ 0 by positivity)
  have hx' : ContinuousAt (fun w : RealPt => x+w.2.1) 0 := by fun_prop
  filter_upwards [hf.eventually_ne h0,hx'.eventually (lt_mem_nhds (by simpa using hx :
    (0:ℝ) < x+(0:RealPt).2.1))] with w hw wh j hj
  have hw' := Complex.ofReal_ne_zero.mpr (weight_pos j).ne'
  have hz := (div_eq_zero_iff.mp hj).resolve_right hw'
  refine ⟨by rw [U,hz,sub_zero]; exact div_ne_zero hw hw',?_⟩
  have hq := Complex.ofReal_eq_zero.mp hz
  unfold q at hq
  intro hc
  rcases hc with rfl|rfl <;> push_cast at hq <;> linarith


theorem symmetry (ha : 0 < a) (hx : 0 < x) (hy : Germ a Y)
    (A : Col p a x Y k) (B : Col p a x Y l)
    (hk : k = 0 ∨ k = -(p:ℤ)) (hl : l = 0 ∨ l = -(p:ℤ)) :
    ∀ᶠ w : RealPt in 𝓝 0, reduced A l (embed w) = reduced B k (embed w) := by
  have ht : Tendsto (fun w : RealPt => w.1) (𝓝 0) (𝓝 0) := continuousAt_fst.tendsto
  filter_upwards [state A,state B,regular_q ha hx p,ht.eventually hy.2.2.2] with w hA hB hn h
  rw [reduced_eq,reduced_eq]
  exact hA.swap hB (by simp only [velN,ep,embed,map_add,map_smul,reflectW_phi,h.2.2.1])
    (by simp only [eta,ep,embed,map_add,map_smul,reflectW_phi,h.2.1]) hn hk hl

abbrev Real3 := ℝ × ℝ × ℝ
def realPoint (u : Real3) : RealPt := (u.2.1,u.2.2,u.1)
theorem realPoint_lim : Tendsto realPoint (𝓝 0) (𝓝 0) := by
  have h : Continuous realPoint := by unfold realPoint; fun_prop
  simpa [realPoint] using! h.tendsto 0

theorem real_reduced (ha : 0 < a) (hx : 0 < x) (hy : Germ a Y)
    (A : Col p a x Y k) (B : Col p a x Y l)
    (hk : k = 0 ∨ k = -(p:ℤ)) (hl : l = 0 ∨ l = -(p:ℤ)) :
    ∀ᶠ z : Real3 in 𝓝 0, conj (reduced A l (embed (realPoint z))) =
      reduced A l (embed (realPoint z)) := by
  have ht : Tendsto (fun w : RealPt => w.1) (𝓝 0) (𝓝 0) := continuousAt_fst.tendsto
  filter_upwards [realPoint_lim.eventually (state A),realPoint_lim.eventually (state B),
    realPoint_lim.eventually (regular_q ha hx p),realPoint_lim.eventually (ht.eventually hy.2.2.2),
    realPoint_lim.eventually (symmetry ha hx hy A B hk hl)] with z hA hB hn h he
  let w := realPoint z
  have hu (j) : conj (U a x w j) = U a x w j := by simp [U,freq,embed,w,realPoint]
  have hd (j) : conj (Q x w j) = Q x w j := by simp [Q]
  have hc : conj (C Y (ep (embed w)).1) = C Y (ep (embed w)).1 := by
    simp only [C,ep,embed,w,map_add,map_one,map_mul,Complex.conj_ofReal,h.1]
  have ht' (j) : conj (K a x Y w j) = K a x Y w j := by simp only [K,tau,map_div₀,map_mul,map_inv₀,map_pow,hc,Complex.conj_ofReal]
  have hv : conjW (velN Y (ep (embed w))) = velN Y (ep (embed w)) := by
    simp only [ep,embed,w] at hc
    simp only [velN,conjW_smul,map_inv₀,hc,map_add,conjW_phi,ep,embed,w,Complex.conj_ofReal,h.2.2.2.2]
  have he' : conjW (eta Y (ep (embed w))) = eta Y (ep (embed w)) := by
    simp only [eta,conjW_smul,map_add,conjW_phi,ep,embed,w,Complex.conj_ofReal,h.2.2.2.1]
  have hg := (hA.bar hu hd ht' hv he').swap hB
    (by simp only [velN,ep,embed,map_add,map_smul,reflectW_phi,h.2.2.1])
    (by simp only [eta,ep,embed,map_add,map_smul,reflectW_phi,h.2.1]) hn hk hl
  rw [reduced_eq,reduced_eq] at he
  rw [reduced_eq,map_div₀,hd]
  rw [unpack_conjW] at hg
  exact hg.trans he.symm

end HPTBW.AllOp

