import HPTBW.Certificates.Cubic.P3
import HPTBW.Instability.Quintic.FiveBase

/-!
# Solving the reduced equations and determining slopes (p = 3)

See `solve` and `slopes`.
-/
noncomputable section
open Set Filter Topology
namespace HPTBW.Five
open Paper
/-- Chosen once from the exact IVT theorem. The depth is not a function of amplitude. -/
def starA : ℝ := P3.critical_fifth.choose

theorem fixed_depth : starA ∈ Ioo P3.left P3.right ∧ 0 < starA ∧
    P3.Third starA (P3.loc starA) ∧ P3.b3 starA = 0 ∧
    0.0534433 < P3.b5 starA ∧ P3.b5 starA < 0.0534442 := by
  obtain ⟨hm,hp,_,_,h3,h5⟩ := P3.critical_fifth.choose_spec
  exact ⟨hm,hp,P3.third_in_box (Ioo_subset_Icc_self hm),h3,h5⟩

theorem star_pos : 0 < starA := fixed_depth.2.1
theorem star_half : 1/2 < P3.loc starA := by
  have h := fixed_depth.2.2.1.1.2
  linarith
theorem star_zero : P3.b3 starA = 0 := fixed_depth.2.2.2.1
theorem star_fifth : 0 < P3.b5 starA :=
  lt_trans (by norm_num : (0:ℝ) < 0.0534433) fixed_depth.2.2.2.2.1

def rate (a : ℝ) := scale a * P3.amplitude a (P3.b5 a)
theorem rate_pos : 0 < rate starA := mul_pos (scale_pos star_pos) (P3.split star_pos star_fifth).1

theorem zone {a : ℝ} (ha : 0 < a) (hx : 1/2 < P3.loc a) (c : Center) :
    ∀ᶠ e : ℝ in 𝓝 0, Zone (mu a c e) := by
  have h : ContinuousAt (mu a c) 0 := by unfold mu dx; fun_prop
  have h0 : mu a c 0 = 1 - P3.loc a := by simp [mu,dx]
  have ho : mu a c 0 ∈ Ioo (-(1/2:ℝ)) (1/2) := by
    rw [h0]
    constructor <;> linarith [(P3.loc_spec ha).1.2]
  exact (h.eventually (Ioo_mem_nhds ho.1 ho.2)).mono fun _ he => ⟨he.1.le,he.2⟩

def driftA (a : ℝ) (j : ℤ) := P3.slope (q0 a j) (s0 a)
def kp (a q : ℝ) := (a*(1-Real.tanh (a*q)^2)/Real.tanh a - scaledK a q)/q
def driftB (a : ℝ) (j : ℤ) :=
  kp a (q0 a j) - s0 a/q0 a j * driftA a j
def jac (a : ℝ) := driftA a (-1)*driftB a (-4) - driftB a (-1)*driftA a (-4)
def solveX (a l r : ℝ) := (driftA a (-4)*l - driftA a (-1)*r)/jac a
def solveW (a l r : ℝ) := (driftB a (-1)*r - driftB a (-4)*l)/jac a

theorem solve {a : ℝ} (h : jac a ≠ 0) (l r : ℝ) :
    l + driftA a (-1)*solveW a l r + driftB a (-1)*solveX a l r = 0 ∧
    r + driftA a (-4)*solveW a l r + driftB a (-4)*solveX a l r = 0 := by
  unfold solveW solveX
  constructor <;> field_simp <;> unfold jac <;> ring

@[simp] theorem qL (a : ℝ) : q0 a (-1) = P3.loc a := by unfold q0; push_cast; ring
@[simp] theorem qR (a : ℝ) : q0 a (-4) = P3.loc a + 3 := by unfold q0; push_cast; ring
theorem slopes (a : ℝ) : driftA a (-1)*driftA a (-4) = P3.product a := by
  simp only [driftA, qL,qR,P3.product,s0]

end HPTBW.Five
