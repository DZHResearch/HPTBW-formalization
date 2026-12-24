import HPTBW.Certificates.Cubic.P3Signed

/-! The original signed-frequency substitution into the saved notebook
output at n=-4, m=-1, μ₀=1-x. -/
noncomputable section
namespace HPTBW.CDT
open Paper Five P3.Secant

def rawNum (a : ℝ) (n m : ℤ) (μ : ℝ) :=
  savedNum a (c₀ a) μ m n (ω a (n+μ)) (ω a (n+1+μ)) (ω a (m-1+μ))
    (etaC a 2 2) (etaC a 3 3) (c₀ a * velC a 2 2) (c₀ a * velC a 3 3)

def rawDen (a : ℝ) (n : ℤ) (μ : ℝ) :=
  savedDen a (c₀ a) (ω a (n+μ)) (ω a (n+1+μ)) (ω a (n+2+μ))

def original (a : ℝ) :=
  rawNum a (-4) (-1) (1-P3.loc a) / rawDen a (-4) (1-P3.loc a)

theorem original_eq {a : ℝ} (ha : 0 < a) :
    rawDen a (-4) (1-P3.loc a) ≠ 0 ∧ original a = signedS3 a := by
  let x := P3.loc a
  obtain ⟨⟨hx,_⟩,he⟩ := P3.loc_spec ha
  change wave a x + wave a (x+3) - 3 = 0 at he
  change 0 < x at hx
  have h0 : ω a (((-4:ℤ):ℝ)+(1-x)) = a*c₀ a * (wave a x - 3) := by
    rw [show ((-4:ℤ):ℝ)+(1-x) = -(x+3) by push_cast; ring,
      omega_neg ha (by positivity),scale,show wave a (x+3) = 3-wave a x by linarith]
    ring
  have h1 : ω a (((-4:ℤ):ℝ)+1+(1-x)) = -(a*c₀ a)*wave a (x+2) := by
    rw [show ((-4:ℤ):ℝ)+1+(1-x) = -(x+2) by push_cast; ring,
      omega_neg ha (by positivity),scale,neg_mul]
  have h2 : ω a (((-4:ℤ):ℝ)+2+(1-x)) = -(a*c₀ a)*wave a (x+1) := by
    rw [show ((-4:ℤ):ℝ)+2+(1-x) = -(x+1) by push_cast; ring,
      omega_neg ha (by positivity),scale,neg_mul]
  have h3 : ω a (((-1:ℤ):ℝ)-1+(1-x)) = -(a*c₀ a)*wave a (x+1) := by
    rw [show ((-1:ℤ):ℝ)-1+(1-x) = ((-4:ℤ):ℝ)+2+(1-x) by push_cast; ring,h2]
  have hd : rawDen a (-4) (1-x) = savedDivisor a := by
    rw [rawDen,h0,h1,h2]; rfl
  refine ⟨by rw [show P3.loc a = x from rfl,hd]; exact (notebook_signed ha).1,?_⟩
  change rawNum a (-4) (-1) (1-x) / rawDen a (-4) (1-x) = _
  rw [rawNum,h0,h1,h3,hd]
  rfl

theorem original_signed {a : ℝ} (ha : 0 < a) :
    original a = (scale a)^2 * P3.loc a * (P3.loc a + 3) * P3.b3 a :=
  (original_eq ha).2.trans (notebook_signed ha).2

theorem original_sign {a : ℝ} (ha : a ∈ window) :
    (original a < 0 ↔ a < starA) ∧ (original a = 0 ↔ a = starA) ∧ (0 < original a ↔ starA < a) := by
  have hp : 0 < a := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1.18615) ha.1
  rw [(original_eq hp).2]
  exact ⟨(notebook_sign ha).1,unique_A29 ha (notebook_A29 hp),(notebook_sign ha).2⟩

end HPTBW.CDT
