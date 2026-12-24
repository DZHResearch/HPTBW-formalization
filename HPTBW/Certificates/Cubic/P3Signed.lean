import HPTBW.Certificates.Cubic.P3Notebook
import HPTBW.Certificates.Cubic.P3Isolation

/-! The saved signed cubic on the collision branch and the unique depth
in the four-decimal window. The parser from Mathematica boxes to the
arithmetic expressions in P3Notebook remains an external step. -/
noncomputable section
namespace HPTBW.CDT
open Paper Five P3.Secant Filter Topology
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

private theorem ratio (a c x w h l d e N B U V : ℝ)
    (hg : 0 < a*c) (hx : 0 < x) (hd : d ≠ 0) (he : e ≠ 0)
    (hl : l^2 = d*(x+1)^2+(1-w)^2) (hh : h^2 = e*(x+2)^2+(2-w)^2) :
    notebookD a c w h l ≠ 0 ∧ notebookValue a c x w h l N B U V =
    (a*c)^2 * x * (x+3) * pathR x w d e N B U V := by
  have hz : notebookD a c w h l ≠ 0 := by
    rw [den_identity,hl,hh,add_sub_cancel_right,add_sub_cancel_right]
    exact mul_ne_zero (mul_ne_zero (by positivity) (mul_ne_zero hd (by positivity)))
      (mul_ne_zero he (by positivity))
  refine ⟨hz,?_⟩
  rw [notebookValue,div_eq_iff hz,num_identity a c x w h l d e N B U V hx hd he hl hh,
    den_identity,hl,hh]
  ring

/-- The saved output after substituting n=-4, m=-1, μ₀=1-x and the signed
frequencies, using ωₙ=g(w(x)-3) by resonance. The other two frequencies
are -g w(x+2) and -g w(x+1). -/
def signedS3 (a : ℝ) :=
  let x := P3.loc a
  notebookValue a (c₀ a) x (wave a x) (wave a (x+2)) (wave a (x+1))
    (etaC a 2 2) (etaC a 3 3) (velC a 2 2) (velC a 3 3)

def savedDivisor (a : ℝ) :=
  let x := P3.loc a
  notebookD a (c₀ a) (wave a x) (wave a (x+2)) (wave a (x+1))

private theorem nonres {a : ℝ} (ha : 0 < a) (j : ℤ) (hj : ¬ (j = -1 ∨ j = -4)) :
    gap a j ≠ 0 := by
  obtain ⟨⟨hx,hx'⟩,he⟩ := P3.loc_spec ha
  have e := off_ne ha hx hx' (sub_eq_zero.mp he) j (not_or.mp hj).1 (not_or.mp hj).2
  rw [gap,u0,show (1-s0 a/q0 a j)^2 = (s0 a/q0 a j - 1)^2 by ring]
  exact e

private theorem sqgap {a : ℝ} (ha : 0 < a) (i : ℝ) (j : ℤ)
    (hq : q0 a j = P3.loc a+i) (hi : 0 < i) :
    wave a (P3.loc a+i)^2 = gap a j*(P3.loc a+i)^2+(i-wave a (P3.loc a))^2 := by
  have hx := (P3.loc_spec ha).1.1
  have hp := add_pos hx hi
  have ht := tanh_pos ha
  rw [wave_sq ha hp,gap,u0,s0,hq,scaledK]
  field_simp
  ring

/-- The sign is established without dividing by the cubic or choosing a
square root of A29. The two intermediate dispersion gaps are nonzero. -/
theorem notebook_signed {a : ℝ} (ha : 0 < a) :
    savedDivisor a ≠ 0 ∧ signedS3 a = P3.normalized a (P3.b3 a) := by
  let x := P3.loc a
  let w := wave a x
  have hx : 0 < x := (P3.loc_spec ha).1.1
  have hq1 : q0 a (-2) = x+1 := by norm_num [q0,x]; ring
  have hq2 : q0 a (-3) = x+2 := by norm_num [q0,x]; ring
  have hq0 : q0 a (-1) = x := by norm_num [q0,x]
  have hq3 : q0 a (-4) = x+3 := by norm_num [q0,x]; ring
  have h0 : 1-u0 a (-1) = -w/x := by
    rw [u0,hq0,show s0 a = x+w from rfl]; field_simp; ring
  have hi (j : ℤ) (i : ℝ) (he : q0 a j = x+i) (hi : 0 < i) :
      1-u0 a j = (i-w)/(x+i) := by
    rw [u0,he,show s0 a = x+w from rfl]; field_simp; ring
  have hr := (rows ha).1
  rw [path,eta11,vel11,h0,hi _ _ hq1 (by norm_num),hi _ _ hq2 (by norm_num),
    hi _ _ hq3 (by norm_num)] at hr
  obtain ⟨hd,hs⟩ := ratio a (c₀ a) x w (wave a (x+2)) (wave a (x+1))
    (gap a (-2)) (gap a (-3)) (etaC a 2 2) (etaC a 3 3) (velC a 2 2) (velC a 3 3)
    (scale_pos ha) hx (nonres ha _ (by decide)) (nonres ha _ (by decide))
    (sqgap ha 1 _ hq1 (by norm_num)) (sqgap ha 2 _ hq2 (by norm_num))
  rw [pathR,hr] at hs
  exact ⟨hd,hs⟩

theorem notebook_A29 {a : ℝ} (ha : 0 < a) : A29 a (signedS3 a) :=
  (square ha _).mpr (congrArg (fun z : ℝ => z^2) (notebook_signed ha).2)

theorem star_mem : starA ∈ window := by
  have h := fixed_depth.1
  change P3.left < starA ∧ starA < P3.right at h
  change 1.18615 ≤ starA ∧ starA ≤ 1.18630
  norm_num [P3.left,P3.right] at h
  constructor <;> linarith

theorem unique_zero {a : ℝ} (ha : a ∈ window) :
    P3.b3 a = 0 ↔ a = starA := by
  exact ⟨fun e => increasing.injOn ha star_mem (e.trans star_zero.symm),
    fun e => e.symm ▸ star_zero⟩

theorem unique_A29 {a S : ℝ} (ha : a ∈ window) (hs : A29 a S) :
    S = 0 ↔ a = starA := by
  have hp : 0 < a := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1.18615) ha.1
  exact (zero_iff hp hs).trans (unique_zero ha)

theorem unique_notebook : ∃! a : ℝ, a ∈ window ∧ signedS3 a = 0 := by
  refine ⟨starA,⟨star_mem,(unique_A29 star_mem (notebook_A29 star_pos)).mpr rfl⟩,?_⟩
  rintro a ⟨ha,h⟩
  have hp : 0 < a := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1.18615) ha.1
  exact (unique_A29 ha (notebook_A29 hp)).mp h

theorem notebook_sign {a : ℝ} (ha : a ∈ window) :
    (signedS3 a < 0 ↔ a < starA) ∧ (0 < signedS3 a ↔ starA < a) := by
  have hp : 0 < a := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1.18615) ha.1
  have hx := (P3.loc_spec hp).1.1
  have hg := scale_pos hp
  have ht : 0 < (scale a)^2 * P3.loc a * (P3.loc a+3) := by positivity
  rw [(notebook_signed hp).2, P3.normalized,
    ← mul_zero ((scale a)^2 * P3.loc a * (P3.loc a+3)),
    mul_lt_mul_iff_right₀ ht,mul_lt_mul_iff_right₀ ht, ← Five.star_zero]
  exact ⟨increasing.lt_iff_lt ha star_mem, increasing.lt_iff_lt star_mem ha⟩

/-- Every depth in the indicated window at which the saved output
vanishes gives the same genuine quintic instability. -/
theorem isolated_counterexample {a : ℝ} (ha : a ∈ window) (h : signedS3 a = 0) :
    a ∈ Set.Ioo P3.left P3.right ∧ P3.Third a (P3.loc a) ∧
    (∀ S : ℝ, A29 a S ↔ S = 0) ∧ 0 < rate a ∧
    (∃ S, Physical.Stokes a S) ∧
    ∃ Λ : ℝ → ℂ,
      Tendsto Λ (𝓝 0) (𝓝 (Paper.freq a (P3.loc a))) ∧
      Tendsto (fun e => (Λ e).re / |e|^5) (𝓝[≠] 0) (𝓝 (rate a)) ∧
      ∀ S, Physical.Stokes a S →
        ∀ᶠ e in 𝓝[≠] (0:ℝ), Zone (mu a cStar e) ∧ 0 < (Λ e).re ∧
          Physical.Eigen a (S.c e) (S.η e) (S.u e) (mu a cStar e) (Λ e) := by
  have hp : 0 < a := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1.18615) ha.1
  rw [(unique_A29 ha (notebook_A29 hp)).mp h]
  exact counterexample

end HPTBW.CDT
