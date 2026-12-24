import HPTBW.Certificates.Quartic.P4
import HPTBW.Instability.SixthOrder.SixSplit
import HPTBW.Instability.SixthOrder.SixBase

/-!
# Solving the reduced equations and determining slopes (p = 4)

See `solve` and `slopes`.
-/
noncomputable section
open Set Filter Topology
namespace HPTBW.Six
open Paper
/-- Chosen once from the exact IVT theorem. The depth is not a function of amplitude. -/
def starA : ℝ := P4.critical_sixth.choose

theorem fixed_depth : starA ∈ Ioo P4.left P4.right ∧ 0 < starA ∧
    P4.loc starA ∈ Ioo (1:ℝ) (3/2) ∧
    wave starA (P4.loc starA) + wave starA (P4.loc starA + 4) = 4 ∧
    P4.b4 starA = 0 ∧ 0.48620062 < P4.b6 starA ∧ P4.b6 starA < 0.48620067 :=
  P4.critical_sixth.choose_spec

theorem star_pos : 0 < starA := fixed_depth.2.1
theorem star_half : P4.loc starA ∈ Set.Ioo (1:ℝ) (3/2) := fixed_depth.2.2.1
theorem star_zero : P4.b4 starA = 0 := fixed_depth.2.2.2.2.1
theorem star_sixth : 0 < P4.b6 starA :=
  lt_trans (by norm_num : (0:ℝ) < 0.48620062) fixed_depth.2.2.2.2.2.1

def rate (a : ℝ) := scale a * P4.amplitude a (P4.b6 a)
theorem rate_pos : 0 < rate starA := mul_pos (scale_pos star_pos) (P4.split star_pos star_sixth).1

theorem zone {a : ℝ} (_ha : 0 < a) (hx : P4.loc a ∈ Set.Ioo (1:ℝ) (3/2)) (c : Center) :
    ∀ᶠ e : ℝ in 𝓝 0, Zone (mu a c e) := by
  have h : ContinuousAt (mu a c) 0 := by unfold mu dx; fun_prop
  have h0 : mu a c 0 = 1 - P4.loc a := by simp [mu,dx]
  have ho : mu a c 0 ∈ Ioo (-(1/2:ℝ)) (1/2) := by
    rw [h0]
    constructor <;> linarith [hx.1,hx.2]
  exact (h.eventually (Ioo_mem_nhds ho.1 ho.2)).mono fun _ he => ⟨he.1.le,he.2⟩

def driftA (a : ℝ) (j : ℤ) := P4.slope (q0 a j) (s0 a)
def kp (a q : ℝ) := (a*(1-Real.tanh (a*q)^2)/Real.tanh a - scaledK a q)/q
def driftB (a : ℝ) (j : ℤ) :=
  kp a (q0 a j) - s0 a/q0 a j * driftA a j
def jac (a : ℝ) := driftA a (-1)*driftB a (-5) - driftB a (-1)*driftA a (-5)
def solveX (a l r : ℝ) := (driftA a (-5)*l - driftA a (-1)*r)/jac a
def solveW (a l r : ℝ) := (driftB a (-1)*r - driftB a (-5)*l)/jac a

theorem solve {a : ℝ} (h : jac a ≠ 0) (l r : ℝ) :
    l + driftA a (-1)*solveW a l r + driftB a (-1)*solveX a l r = 0 ∧
    r + driftA a (-5)*solveW a l r + driftB a (-5)*solveX a l r = 0 := by
  unfold solveW solveX
  constructor <;> field_simp <;> unfold jac <;> ring

@[simp] theorem qL (a : ℝ) : q0 a (-1) = P4.loc a := by unfold q0; push_cast; ring
@[simp] theorem qR (a : ℝ) : q0 a (-5) = P4.loc a + 4 := by unfold q0; push_cast; ring
theorem slopes (a : ℝ) : driftA a (-1)*driftA a (-5) = P4.product a := by
  simp only [driftA, qL,qR,P4.product,s0]

end HPTBW.Six
