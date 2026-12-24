import HPTBW.Reduction.Projections
import HPTBW.Reduction.FullPencil

/-! The three sideband coefficients of the exact first correction. -/
noncomputable section
namespace HPTBW.Paper

def midResponse (α x ρ : ℝ) :=
  middleGreen x (wave α x) (scaledK α (x+1)) (firstMode (x+1) (1,ρ))

private def coeff (u : W × W) (j : ℤ) : Two := (unpack u.1 j, unpack u.2 j)

private def amp (r : ℝ × ℝ) (z : ℂ) : Two := ((r.1:ℂ)*z, (r.2:ℂ)*z)

private def outerResponse (α x : ℝ) (j : ℤ) (ρ : ℝ) : ℝ × ℝ :=
  let q := x-j
  let g := modeGap α x j
  let f := firstMode q (1,ρ)
  let a := (x+wave α x-q)/g
  let b := -q/g
  let c := -(Real.tanh (α*q)/Real.tanh α)/g
  (-(a*f.1+b*f.2),-(c*f.1+a*f.2))

private theorem outer_response (α x : ℝ) (j : ℤ) (ρ : ℝ) (z : ℂ) :
    blockInv α x j (-amp (firstMode (x-j) (1,ρ)) z) =
    amp (outerResponse α x j ρ) z := by
  apply Prod.ext <;>
    simp only [blockInv, blockApply, outerResponse, amp, Prod.fst_neg, Prod.snd_neg,
      Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul] <;> ring

variable {α x : ℝ}

private theorem middle_response (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2)
    (hr : wave α x + wave α (x+2) = 2) (ρ : ℝ) (z : ℂ) :
    blockInv α x (-1) (amp (firstMode (x+1) (1,ρ)) z) =
    amp (midResponse α x ρ) z := by
  obtain ⟨y,hy,_,hey,_,hG,_⟩ := physical_signs ha
  have eq : x = y := resonance_unique ha hx hy hr hey
  subst y
  have hk : Real.tanh (α*(x+1)) / Real.tanh α = (x+1)*scaledK α (x+1) := by
    have ht := tanh_pos ha
    unfold scaledK
    field_simp
  have he (v : ℝ × ℝ) : shiftedBlock α x (-1) (amp v z) =
      amp (middleOperator x (wave α x) (scaledK α (x+1)) v) z := by
    apply Prod.ext <;>
      simp only [shiftedBlock, blockApply, Int.cast_neg, Int.cast_one, sub_neg_eq_add,
        hk, amp, middleOperator] <;> push_cast <;> ring
  have hg : shiftedBlock α x (-1) (amp (midResponse α x ρ) z) =
      amp (firstMode (x+1) (1,ρ)) z := by
    rw [he, midResponse, (hG _).1]
  rw [← hg, blockInv_shiftedBlock ha hx hx' hr _ (by decide) (by decide)]

private theorem correction_at (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2)
    (hr : wave α x + wave α (x+2) = 2) (u f : W × W) (j : ℤ)
    (hj : j ≠ 0) (hk : j ≠ -2)
    (h : ((x-j:ℝ):ℂ)⁻¹ • pencil α x j (pairAt u j) = pairAt f j) :
    coeff u j = blockInv α x j (((x-j:ℝ):ℂ) • coeff f j) := by
  have hq : ((x-j:ℝ):ℂ) ≠ 0 := by
    have hh : (j:ℂ) - x ≠ 0 := norm_pos_iff.mp (hx.trans_le (shift_bound hx hx' j))
    push_cast
    exact sub_ne_zero.mpr (sub_ne_zero.mp hh).symm
  have he : ((x-j:ℝ):ℂ) • coeff f j = shiftedBlock α x j (coeff u j) := by
    have hc (w : W × W) : coeff w j = (wt j : ℂ)⁻¹ • pairAt w j := by
      apply Prod.ext <;> simp [coeff, unpack, pairAt, div_eq_inv_mul]
    rw [hc, hc, ← h, smul_comm, smul_inv_smul₀ hq]
    apply Prod.ext <;>
      simp only [pencil, shiftedBlock, blockApply, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> ring
  rw [he, blockInv_shiftedBlock ha hx hx' hr j hj hk]

private theorem inv_neg_add (α x : ℝ) (j : ℤ) (r s : Two) :
    blockInv α x j (-r - s) = -blockInv α x j r - blockInv α x j s := by
  apply Prod.ext <;> simp [blockInv, blockApply] <;> ring

/-- Resolve the three sidebands used by the Schur columns. Other Fourier
coefficients are unrestricted here. The outer responses are real and each
belongs to one input column only. -/
theorem via_modes (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2)
    (hr : wave α x + wave α (x+2) = 2) :
    ∃ a b : ℝ × ℝ, ∀ (v : Two) (u : W × W),
    (∀ j : ℤ, ((x-j:ℝ):ℂ)⁻¹ • pencil α x j (pairAt u j) = pairAt (fullN (V α x v)) j) →
    unpack u.1 (-3) = (a.1:ℂ)*v.1 ∧ unpack u.2 (-3) = (a.2:ℂ)*v.1 ∧
    unpack u.1 (-1) = -((midResponse α x (slopeA x (wave α x))).1:ℂ)*v.1 -
      ((midResponse α x (slopeB x (wave α x))).1:ℂ)*v.2 ∧
    unpack u.2 (-1) = -((midResponse α x (slopeA x (wave α x))).2:ℂ)*v.1 -
      ((midResponse α x (slopeB x (wave α x))).2:ℂ)*v.2 ∧
    unpack u.1 1 = (b.1:ℂ)*v.2 ∧ unpack u.2 1 = (b.2:ℂ)*v.2 := by
  let ρ := slopeA x (wave α x)
  let σ := slopeB x (wave α x)
  refine ⟨outerResponse α x (-3) ρ, outerResponse α x 1 σ, ?_⟩
  intro v u h
  let f := fullN (V α x v)
  have ha3 := correction_at ha hx hx' hr u f (-3) (by decide) (by decide) (h _)
  have hab := correction_at ha hx hx' hr u f (-1) (by decide) (by decide) (h _)
  have hb1 := correction_at ha hx hx' hr u f 1 (by decide) (by decide) (h _)
  have h₁ := unpack_V α x v (-4)
  have h₂ := unpack_V α x v (-2)
  have h₃ := unpack_V α x v 0
  have h₄ := unpack_V α x v 2
  norm_num at h₁ h₂ h₃ h₄
  have fa : ((x-(-3:ℤ):ℝ):ℂ) • coeff f (-3) =
      -amp (firstMode (x-(-3:ℤ)) (1,ρ)) v.1 := by
    apply Prod.ext <;> norm_num [f, coeff, fullN_apply, un_add, unpack_wc_phi,
      h₁.1, h₁.2, h₂.1, h₂.2, amp, firstMode, ρ] <;> ring
  have fb : ((x-(1:ℤ):ℝ):ℂ) • coeff f 1 =
      -amp (firstMode (x-(1:ℤ)) (1,σ)) v.2 := by
    apply Prod.ext <;> norm_num [f, coeff, fullN_apply, un_add, unpack_wc_phi,
      h₃.1, h₃.2, h₄.1, h₄.2, amp, firstMode, σ] <;> ring
  have fab : ((x-(-1:ℤ):ℝ):ℂ) • coeff f (-1) =
      -amp (firstMode (x+1) (1,ρ)) v.1 - amp (firstMode (x+1) (1,σ)) v.2 := by
    apply Prod.ext <;> norm_num [f, coeff, fullN_apply, un_add, unpack_wc_phi,
      h₂.1, h₂.2, h₃.1, h₃.2, amp, firstMode, ρ, σ] <;> ring
  rw [fa, outer_response] at ha3
  rw [fb, outer_response] at hb1
  rw [fab, inv_neg_add, middle_response ha hx hx' hr, middle_response ha hx hx' hr] at hab
  refine ⟨congrArg Prod.fst ha3, congrArg Prod.snd ha3, ?_, ?_,
    congrArg Prod.fst hb1, congrArg Prod.snd hb1⟩
  · rw [neg_mul]; exact congrArg Prod.fst hab
  · rw [neg_mul]; exact congrArg Prod.snd hab

end HPTBW.Paper
