import HPTBW.HigherOrder.Operator.AllOpPhysical
import HPTBW.Certificates.Cubic.P3Modes

/-! The actual initial vector, in physical velocity units, on the unfolded lattice. -/
noncomputable section
namespace HPTBW.A3
open Paper Filter Topology
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {a x : ℝ} {Y : Five.YType} {v : Paper.Vector}

private theorem rows (ha : 0 < a)
    (h : linearized a (stokes a Y) 0 (-x) v = freq a x • v) (j : ℤ) :
    let c := (c₀ a:ℂ)
    let q := ((x-j:ℝ):ℂ)
    let d := ((x + wave a x - (x-j):ℝ):ℂ)
    c*d*(v j).1 + q*(v j).2 = 0 ∧
    (a:ℂ)*c*d*(v j).2 + (Real.tanh (a*(x-j)):ℂ)*(v j).1 = 0 := by
  have hi := congrFun h j
  have hη : (stokes a Y).η 0 = 0 := by
    funext i; simp only [stokes,pr,Data.surface,un_sm]; simp
  have hu : (stokes a Y).u 0 = 0 := by
    funext i; simp only [stokes,vel,Data.flow,un_sm]; simp
  have hc : (stokes a Y).c 0 = c₀ a := by simp [stokes,speed]
  simp only [linearized,hη,hu,hc,cross,Pi.zero_apply,Complex.ofReal_zero,zero_mul,tsum_zero,
    sub_zero,Pi.smul_apply,
    show (j:ℝ) + -x = -(x-j) by ring,mul_neg a,Real.tanh_neg,freq,scale] at hi
  dsimp only
  have h1 := congrArg Prod.fst hi
  have h2 := congrArg Prod.snd hi
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at h1 h2
  push_cast at h1 h2 ⊢
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'))
    linear_combination h1
  · apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination h2

def Initial (a x : ℝ) (v : Paper.Vector) (g : ℂ) : Prop :=
  v (-3) = (1,((ω a (-(x+3)) / (a * (-(x+3))) : ℝ):ℂ)) ∧
  v 0 = (g, ((-ω a (-x) / (a * (-x)) : ℝ):ℂ) * g) ∧
  ∀ j : ℤ, j ≠ -3 → j ≠ 0 → v j = 0

theorem initial (ha : 0 < a) (hx : 0 < x) (hr : wave a x + wave a (x+3) = 3)
    (h : linearized a (stokes a Y) 0 (-x) v = freq a x • v)
    (hn : (v (-3)).1 = 1) {g : ℂ} (hm : (v 0).1 = g) : Initial a x v g := by
  have ha' := Complex.ofReal_ne_zero.mpr ha.ne'
  have hx' := Complex.ofReal_ne_zero.mpr hx.ne'
  have hx3 : 0 < x+3 := by linarith
  have hx3' : (x:ℂ)+3 ≠ 0 := by exact_mod_cast hx3.ne'
  refine ⟨Prod.ext hn ?_,Prod.ext hm ?_,?_⟩
  · have he := (rows ha h (-3)).1
    rw [hn] at he
    rw [omega_neg ha hx3,show wave a (x+3) = 3 - wave a x by linarith,scale]
    push_cast at he ⊢
    apply mul_left_cancel₀ hx3'
    field_simp
    linear_combination he
  · have he := (rows ha h 0).1
    rw [hm] at he
    rw [omega_neg ha hx,scale]
    push_cast at he ⊢
    apply mul_left_cancel₀ hx'
    field_simp
    linear_combination he
  intro j hj hj'
  have hgap : modeGap a x j ≠ 0 := by
    rw [Ne,AllOp.gap_zero (p:=3) ha hx (by norm_num) (by simpa using hr)]
    norm_num [hj,hj']
  let d := ((x + wave a x - (x-j):ℝ):ℂ)
  let q := ((x-j:ℝ):ℂ)
  let c := (c₀ a:ℂ)
  let t := (Real.tanh (a*(x-j)):ℂ)
  have hd : (a:ℂ)*c^2*d^2 - q*t ≠ 0 := by
    have he : a*(c₀ a)^2*(x+wave a x-(x-j))^2 - (x-j)*Real.tanh (a*(x-j)) =
        Real.tanh a * modeGap a x j := by
      rw [carrier_c₀_sq ha,modeGap]
      have ht := tanh_pos ha
      field_simp
    unfold d q c t
    exact_mod_cast (he.symm ▸ mul_ne_zero (tanh_pos ha).ne' hgap :
      a*(c₀ a)^2*(x+wave a x-(x-j))^2 - (x-j)*Real.tanh (a*(x-j)) ≠ 0)
  have h1 : c*d*(v j).1 + q*(v j).2 = 0 := (rows ha h j).1
  have h2 : (a:ℂ)*c*d*(v j).2 + t*(v j).1 = 0 := (rows ha h j).2
  apply Prod.ext
  · apply mul_left_cancel₀ hd
    rw [Prod.fst_zero]
    linear_combination (a:ℂ)*c*d*h1 - q*h2
  · apply mul_left_cancel₀ hd
    rw [Prod.snd_zero]
    linear_combination c*d*h2 - t*h1

end HPTBW.A3
