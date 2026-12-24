import HPTBW.AllOpUnique
import HPTBW.FiveBase

/-! The third collision uses the same normalised columns after shifting
the Fourier indices by one and undoing the row preconditioner. -/
noncomputable section
open Filter Topology
namespace HPTBW.AllOp.Third
open Paper Five
set_option maxHeartbeats 900000

private def translated (h : W) : W := wc h (lp.single 1 (1:ℤ) (wt 1:ℂ))

private theorem un_translated (h : W) (j : ℤ) :
    unpack (translated h) j = unpack h (j-1) := by
  rw [translated,unpack_wc,tsum_eq_single (1:ℤ)]
  · unfold unpack
    rw [lp.single_apply_self,div_self (Complex.ofReal_ne_zero.mpr (wt_pos 1).ne'),mul_one]
  · intro i hi
    simp [unpack,lp.single_apply,hi]

private theorem wc_translated (v h : W) (j : ℤ) :
    unpack (wc v (translated h)) j = unpack (wc v h) (j-1) := by
  rw [wc_comm,wc_comm v,unpack_wc,unpack_wc]
  apply tsum_congr
  intro i
  rw [un_translated,show j-i-1 = j-1-i by omega]

variable {a : ℝ} {Y : YType} {c : Five.Center} {k : ℤ}

private def curve (c : Five.Center) (e : ℝ) : RealPt := (e,Five.dx c e,(Five.dw c e:ℂ))

private theorem curve_lim (c : Five.Center) : Tendsto (curve c) (𝓝 0) (𝓝 0) := by
  have h : Continuous (curve c) := by unfold curve Five.dx Five.dw; fun_prop
  simpa [curve,Five.dx,Five.dw] using! h.tendsto 0

private theorem curve_q (hx : P3.loc a ∈ Set.Ioo (0:ℝ) 1) (c : Five.Center) :
    ∀ᶠ e : ℝ in 𝓝 0, ∀ j, q (P3.loc a) (curve c e) j ≠ 0 := by
  have h : Continuous (fun e : ℝ => P3.loc a + (curve c e).2.1) := by
    unfold curve Five.dx Five.dw; fun_prop
  have ho : P3.loc a + (curve c 0).2.1 ∈ Set.Ioo (0:ℝ) 1 := by
    simp [curve,Five.dx]
    exact hx
  filter_upwards [(h.tendsto 0).eventually (Ioo_mem_nhds ho.1 ho.2)] with e he j hj
  have h' := sub_eq_zero.mp hj
  rw [h'] at he
  have h₁ : 0 < j := by exact_mod_cast he.1
  have h₂ : j < 1 := by exact_mod_cast he.2
  omega

private theorem curve_freq (a : ℝ) (c : Five.Center) (e : ℝ) :
    freq a (P3.loc a) (embed (curve c e)) = Five.freqN a c (e,0) := by
  unfold freq embed curve Five.dw Five.freqN Five.s0
  push_cast
  ring

private theorem curve_symbols (a : ℝ) (Y : YType) (c : Five.Center) (e : ℝ) (j : ℤ)
    (hn : q (P3.loc a) (curve c e) j ≠ 0) :
    let x := P3.loc a
    let w := curve c e
    let z := (e:ℂ)
    let q' := Five.q0 a (j-1) + Five.dx c e
    let b := 1 - Five.freqN a c (z,0) / (q':ℂ)
    U a x w j = -b * Q x w j ∧
    K a x Y w j = tau Y (z,0) * (scaledK a q':ℂ) * Q x w j ∧ Q x w j ≠ 0 := by
  have he : Five.q0 a (j-1) + Five.dx c e = q (P3.loc a) (curve c e) j := by
    unfold Five.q0 q curve; push_cast; ring
  have hq := Complex.ofReal_ne_zero.mpr hn
  dsimp only
  rw [he,U,K,Q,curve_freq,scaledK,Complex.ofReal_div,Complex.ofReal_mul]
  have ht : ep (embed (curve c e)) = ((e:ℂ),0) := rfl
  rw [ht]
  refine ⟨?_,?_,div_ne_zero hq (Complex.ofReal_ne_zero.mpr (weight_pos j).ne')⟩
  · field_simp
    ring
  · field_simp


theorem five_columns (ha : 0 < a) (hx : P3.loc a ∈ Set.Ioo (0:ℝ) 1) (hY : Germ a Y)
    (A : Col 3 a (P3.loc a) Y k) (B : Five.Col a Y c (k-1)) :
    ∀ᶠ e : ℝ in 𝓝 0, ∀ j : ℤ,
      unpack (A.h (embed (e,Five.dx c e,(Five.dw c e:ℂ)))) j = unpack (B.h (e,0)) (j-1) ∧
      unpack (A.r (embed (e,Five.dx c e,(Five.dw c e:ℂ)))) j = unpack (B.r (e,0)) (j-1) ∧
      reduced A j (embed (e, Five.dx c e, (Five.dw c e:ℂ))) =
      Five.entry B (j-1) (e,0) := by
  have hr : wave a (P3.loc a) + wave a (P3.loc a + ((3:ℕ):ℝ)) = ((3:ℕ):ℝ) := by
    push_cast
    exact sub_eq_zero.mp (P3.loc_spec ha).2
  have hU := unique_column ha (P3.loc_spec ha).1.1 (by norm_num) hr hY A
  have ht : Tendsto (fun e : ℝ => (e,(0:ℂ))) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [(curve_lim c).eventually hU,(curve_lim c).eventually A.eqn,
    ht.eventually (B.eqn 0),curve_q hx c] with e hu hA hB hn
  let v := (translated (B.h (e,0)), translated (B.r (e,0)))
  have hs : Solves 3 a (P3.loc a) Y k (curve c e) v := by
    intro j
    obtain ⟨h₁,h₂,h₃⟩ := hB (j-1)
    obtain ⟨hU',hK',_⟩ := curve_symbols a Y c e j (hn j)
    have ht' : ep (embed (curve c e)) = ((e:ℂ),0) := rfl
    dsimp only [v]
    simp only [un_translated,wc_translated,ht',hU',hK']
    constructor
    · linear_combination Q (P3.loc a) (curve c e) j * h₁
    · split
      next h =>
        simp only [ite_eq_left (show j-1 = -1 ∨ j-1 = -4 by omega),
          show (j-1 = k-1) = (j=k) from propext (by omega)] at h₃
        exact h₃
      next h =>
        rw [ite_eq_right (show ¬ (j-1 = -1 ∨ j-1 = -4) by omega)] at h₃
        linear_combination Q (P3.loc a) (curve c e) j * (h₃ - h₂)
  have he := hu v hs
  have hh : A.h (embed (curve c e)) = v.1 := congrArg Prod.fst he
  have hb : A.r (embed (curve c e)) = v.2 := congrArg Prod.snd he
  intro j
  refine ⟨?_,?_,?_⟩
  · exact (congrArg (fun v => unpack v j) hh).trans (un_translated _ j)
  · exact (congrArg (fun v => unpack v j) hb).trans (un_translated _ j)
  obtain ⟨hU',hK',hQ'⟩ := curve_symbols a Y c e j (hn j)
  have ht' : ep (embed (curve c e)) = ((e:ℂ),0) := rfl
  change reduced A j (embed (curve c e)) = _
  rw [reduced_eq,div_eq_iff hQ',(hA j).2.1,hh,hb,hU',hK',ht']
  simp only [v,un_translated,wc_translated,Five.entry]
  linear_combination -Q (P3.loc a) (curve c e) j * (hB (j-1)).2.1

theorem five_entry (ha : 0 < a) (hx : P3.loc a ∈ Set.Ioo (0:ℝ) 1) (hY : Germ a Y)
    (A : Col 3 a (P3.loc a) Y k) (B : Five.Col a Y c (k-1)) :
    ∀ᶠ e : ℝ in 𝓝 0, ∀ j : ℤ, reduced A j (embed (e, Five.dx c e, (Five.dw c e:ℂ))) =
      Five.entry B (j-1) (e,0) := by
  exact (five_columns ha hx hY A B).mono fun _ h j => (h j).2.2

end HPTBW.AllOp.Third
