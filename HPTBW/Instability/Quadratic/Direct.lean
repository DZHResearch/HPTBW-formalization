import HPTBW.Reduction.Realize
import HPTBW.Stokes.Second
import HPTBW.Instability.Quadratic.Drift

/-! Direct term in the reduced order-two matrix, before the complementary
resolvent correction. Both wave numbers below are output wave numbers. -/
noncomputable section
namespace HPTBW.Paper.FullPencil

def directDiag (α q ρ : ℝ) : ℝ :=
  -q * (secondFlow α - secondSpeed α + secondEta α * ρ / 2)

def directOff (α q ρ σ : ℝ) : ℝ :=
  let r := secondMode q (harmonicE α) (harmonicE α - 1/4) (1,σ)
  (r.1 + (1/ρ)*r.2)/2

private theorem direct_row {q ρ : ℝ} (hq : 0 < q) (hρ : ρ ≠ 0)
    (α σ s ν : ℝ) (z a b : ℂ) :
    let d := z/(q:ℂ) + ((s*ν/q^2:ℝ):ℂ) - (secondSpeed α:ℂ)
    let k := ((-ν * deriv (scaledK α) q : ℝ):ℂ)
    let u := (secondFlow α:ℂ)*a + ((harmonicE α - 1/4:ℝ):ℂ)*b
    let e := (secondEta α:ℂ)*((ρ:ℂ)*a) + (harmonicE α:ℂ)*((σ:ℂ)*b)
    let w := (secondFlow α:ℂ)*((ρ:ℂ)*a) + ((harmonicE α - 1/4:ℝ):ℂ)*((σ:ℂ)*b)
    (-(q:ℂ))*((d*a + u + e + (k*a + d*((ρ:ℂ)*a) + w)/(ρ:ℂ))/2) =
      (((directDiag α q ρ + ν * (-(s/q) + q/(2*ρ)*deriv (scaledK α) q):ℝ):ℂ)-z)*a +
        (directOff α q ρ σ:ℂ)*b := by
  have hq' := Complex.ofReal_ne_zero.mpr hq.ne'
  have hρ' := Complex.ofReal_ne_zero.mpr hρ
  dsimp only [directDiag, directOff, secondMode]
  push_cast
  field_simp
  ring

theorem direct {α x ν : ℝ} {Y : ℂ → Data.Jet W} (F : FullPencil α x ν Y)
    (ha : 0 < α) (hx : 0 < x) (hr : wave α x + wave α (x+2) = 2) (z : ℂ) (v : Two) :
    let ρ := slopeA x (wave α x)
    let σ := slopeB x (wave α x)
    rows x (J α x (F.M (0,z) (V α x v))) =
      ((((directDiag α (x+2) ρ + ν * (-1 + deriv (wave α) (x+2)):ℝ):ℂ)-z)*v.1 +
        (directOff α (x+2) ρ σ:ℂ)*v.2,
       (directOff α x σ ρ:ℂ)*v.1 +
        (((directDiag α x σ + ν * (-1 - deriv (wave α) x):ℝ):ℂ)-z)*v.2) := by
  obtain ⟨hn,hm⟩ := endpoints ha hx hr
  dsimp only
  rw [rows_apply, J_apply]
  apply Prod.ext
  · have h := F.zero z (V α x v) (-2)
    have hv := unpack_V α x v (-2)
    norm_num at hv
    obtain ⟨_,he,hu,hw⟩ := second_n ha x v
    dsimp only at h ⊢
    rw [show x-((-2:ℤ):ℝ) = x+2 by norm_num, second_speed ha, hv.1, hv.2, he, hu, hw] at h
    rw [Prod.mk.injEq] at h
    rw [h.1, h.2, ← drift_n ha hx hr]
    exact direct_row (show 0 < x+2 by positivity) hn.1 α (slopeB x (wave α x))
      (x+wave α x) ν z v.1 v.2
  · have h := F.zero z (V α x v) 0
    have hv := unpack_V α x v 0
    norm_num at hv
    obtain ⟨_,he,hu,hw⟩ := second_m ha x v
    dsimp only at h ⊢
    rw [show x-((0:ℤ):ℝ) = x by norm_num, second_speed ha, hv.1, hv.2,
      he.trans (add_comm _ _), hu.trans (add_comm _ _), hw.trans (add_comm _ _)] at h
    rw [Prod.mk.injEq] at h
    rw [h.1, h.2, ← drift_m ha hx, add_comm
      ((directOff α x _ _:ℂ)*v.1)]
    exact direct_row hx hm.1 α (slopeA x (wave α x)) (x+wave α x) ν z v.2 v.1

end HPTBW.Paper.FullPencil
