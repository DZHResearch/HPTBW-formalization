import HPTBW.Stokes.Carrier
import HPTBW.Fourier.WeightedConv
import HPTBW.Stokes.Waves

/-!
# Reflection and complex conjugation of the carrier

See `reflectW_Rop` and `conjW_Rop`.
-/

noncomputable section
namespace HPTBW
open scoped ComplexConjugate

/-- The symmetric extraction agrees with mean1 on even profiles. -/
def avg1 : W →L[ℂ] ℂ := (1/2:ℂ) • (mean1 + mean1.comp reflectW)
def profileData (α : ℝ) : Data W := ⟨phi, Rop α, wc, avg1⟩

def SymJet (y : Data.Jet W) : Prop :=
  conj y.1 = y.1 ∧ reflectW y.2.1 = y.2.1 ∧ reflectW y.2.2 = y.2.2 ∧
    conjW y.2.1 = y.2.1 ∧ conjW y.2.2 = y.2.2

theorem avg1_apply (f : W) : avg1 f = (1/2:ℂ)*(unpack f 1 + unpack f (-1)) := by
  change (1/2:ℂ)*(mean1 f + mean1 (reflectW f)) = _
  rw [mean1_apply, mean1_apply, unpack_reflectW]

theorem avg1_even {f : W} (hf : reflectW f = f) : avg1 f = unpack f 1 := by
  change (1/2:ℂ)*(mean1 f + mean1 (reflectW f)) = _
  rw [hf, mean1_apply]
  ring

theorem avg1_reflectW (f : W) : avg1 (reflectW f) = avg1 f := by
  rw [avg1_apply, avg1_apply, unpack_reflectW, unpack_reflectW, neg_neg, add_comm]

theorem avg1_conjW (f : W) : avg1 (conjW f) = conj (avg1 f) := by
  simp [avg1_apply, map_ofNat]

private theorem neg_carrier (j : ℤ) : (-j = 1 ∨ -j = -1) ↔ (j = 1 ∨ j = -1) := by omega

theorem reflectW_phi : reflectW phi = phi := by
  apply lp.ext
  funext j
  simp only [reflectW_apply, phi_apply, neg_carrier]

theorem conjW_phi : conjW phi = phi := by
  apply lp.ext
  funext j
  rw [conjW_apply, phi_apply]
  split <;> simp

theorem reflectW_Rop {α : ℝ} (ha : 0 < α) (f : W) :
    reflectW (Rop α f) = Rop α (reflectW f) := by
  apply lp.ext
  funext j
  simp only [reflectW_apply, Rop_apply ha, neg_carrier, symbol_neg]

theorem conjW_Rop {α : ℝ} (ha : 0 < α) (f : W) :
    conjW (Rop α f) = Rop α (conjW f) := by
  apply lp.ext
  funext j
  rw [conjW_apply, Rop_apply ha, Rop_apply ha, conjW_apply]
  split <;> simp

end HPTBW
