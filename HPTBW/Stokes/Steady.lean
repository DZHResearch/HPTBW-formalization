import HPTBW.Stokes.CarrierSquares
import HPTBW.Stokes.CarrierSymm
import HPTBW.Stokes.Normal

/-!
# Profile equations for the steady wave germ

See `profile_equations` and `steady_germ`.
-/

noncomputable section
open Filter Topology
open scoped ComplexConjugate
namespace HPTBW
namespace Paper

theorem un_add (u v : W) (j : ℤ) : unpack (u+v) j = unpack u j + unpack v j := by
  change (u j + v j) / (wt j : ℂ) = _
  rw [add_div]; rfl
theorem un_sub (u v : W) (j : ℤ) : unpack (u-v) j = unpack u j - unpack v j := by
  change (u j - v j) / (wt j : ℂ) = _
  rw [sub_div]; rfl
theorem un_sm (a : ℂ) (u : W) (j : ℤ) : unpack (a • u) j = a * unpack u j := by
  change a * u j / (wt j : ℂ) = _
  rw [mul_div_assoc]; rfl

def pr (α : ℝ) (e : ℝ) (y : Data.Jet W) :=
  (profileData α).surface (e:ℂ) y
def vel (α : ℝ) (e : ℝ) (y : Data.Jet W) :=
  (c₀ α:ℂ) • (profileData α).flow (e:ℂ) y
def speed (α : ℝ) (e : ℝ) (y : Data.Jet W) := c₀ α * (1 + e * y.1.re)

def stokes (α : ℝ) (y : ℂ → Data.Jet W) : Stokes where
  η e j := (unpack (pr α e (y e)) j).re
  u e j := (unpack (vel α e (y e)) j).re
  c e := speed α e (y e)

variable {α e : ℝ} {y : Data.Jet W}

theorem fixed_profiles (α e : ℝ) (hy : SymJet y) :
    reflectW (pr α e y) = pr α e y ∧ reflectW (vel α e y) = vel α e y ∧
    conjW (pr α e y) = pr α e y ∧ conjW (vel α e y) = vel α e y := by
  obtain ⟨_,hf,hg,cf,cg⟩ := hy
  simp only [pr,vel,Data.surface,Data.flow,profileData,map_smul reflectW,map_add,
    conjW_smul,Complex.conj_ofReal,reflectW_phi,conjW_phi,hf,hg,cf,cg,and_self]

theorem carrier_exact (ha : 0 < α) (he : y = (e:ℂ) • (profileData α).G y) :
    unpack (pr α e y) 1 = e/2 := by
  have hf : y.2.1 = (e:ℂ) • (profileData α).f y := congrArg (fun z : Data.Jet W => z.2.1) he
  unfold pr Data.surface
  rw [hf, un_sm, un_add, un_sm]
  simp only [Data.f,profileData,unpack_Rop ha,unpack_phi]
  norm_num [div_eq_mul_inv]

theorem forcing (hy : SymJet y) (he : y = (e:ℂ) • (profileData α).G y) :
    let T := profileData α
    unpack (T.lhs y + T.rhs y) 1 = 0 ∧ unpack (T.lhs y + T.rhs y) (-1) = 0 := by
  let T := profileData α
  let U := T.lhs y + T.rhs y
  have h₁ : T.μ T.φ = 1/2 := by
    change avg1 phi = _
    rw [avg1_even reflectW_phi]; norm_num [unpack_phi]
  have h₂ : T.μ (T.B T.φ T.φ) = 0 := by
    change avg1 (wc phi phi) = 0
    norm_num [avg1_apply,unpack_square]
  have hb : avg1 U = 0 := T.balance h₁ h₂ he
  have hr : reflectW U = U := by
    simp [U,T,Data.lhs,Data.rhs,profileData,reflectW_wc,reflectW_phi,hy.2.1,hy.2.2.1]
  rw [avg1_even hr] at hb
  exact ⟨hb,by change unpack U (-1) = 0; rw [← unpack_reflectW,hr,hb]⟩

theorem kin (ha : 0 < α) (hy : SymJet y) (he : y = (e:ℂ) • (profileData α).G y)
    (j : ℤ) :
    let T := profileData α
    unpack (T.surface e y - (e:ℂ)^2 • (T.lhs y + T.rhs y)) j =
      (symbol α j:ℂ) / (c₀ α:ℂ)^2 * unpack (T.surface e y) j := by
  let T := profileData α
  let U := T.lhs y + T.rhs y
  have hf : y.2.1 = (e:ℂ) • Rop α U := congrArg (fun z : Data.Jet W => z.2.1) he
  have ht : unpack (T.surface e y) j =
      (e:ℂ) * (unpack phi j + (e:ℂ) * unpack (Rop α U) j) := by
    unfold Data.surface
    rw [hf,un_sm,un_add,un_sm]; rfl
  change unpack (T.surface e y - (e:ℂ)^2 • U) j = _ * unpack (T.surface e y) j
  rw [un_sub,ht,un_sm,unpack_Rop ha,unpack_phi]
  split
  · next hj =>
      have hz : unpack U j = 0 := by
        rcases hj with rfl|rfl
        · exact (forcing hy he).1
        · exact (forcing hy he).2
      have hk : symbol α j = c₀ α ^2 := by
        rcases hj with rfl|rfl <;> simp [symbol,carrier_c₀_sq ha]
      rw [hz,hk,Complex.ofReal_pow,div_self (pow_ne_zero 2
        (Complex.ofReal_ne_zero.mpr (carrier_c₀_pos ha).ne'))]
      ring
  · next hj =>
      have hn := carrier_ne ha (not_or.mp hj).1 (not_or.mp hj).2
      generalize (symbol α j:ℂ) / (c₀ α:ℂ)^2 = k at hn ⊢
      field_simp
      ring


theorem speed_eq (α e : ℝ) (hy : SymJet y) :
    (speed α e y : ℂ) = (c₀ α : ℂ) * (1 + (e : ℂ)*y.1) := by
  have him := congrArg Complex.im hy.1
  simp only [Complex.conj_im] at him
  have hv : (y.1.re:ℂ) = y.1 := Complex.ext rfl (by simp only [Complex.ofReal_im]; linarith)
  simp only [speed,Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,hv]

theorem profile_equations (ha : 0 < α) (hy : SymJet y) (he : y = (e:ℂ) • (profileData α).G y)
    (j : ℤ) :
    let a := pr α e y
    let b := vel α e y
    (speed α e y:ℂ) * unpack a j = unpack b j + unpack (wc a b) j ∧
    (speed α e y:ℂ) * unpack b j =
      (symbol α j:ℂ)*unpack a j + unpack (wc b b) j / 2 := by
  let T := profileData α
  have h₁ := congrArg (fun v : W => unpack v j) (T.first he)
  have h₂ := congrArg (fun v : W => unpack v j) (T.second he)
  rw [un_sm,un_add] at h₁
  rw [un_sm,un_add,kin ha hy he,un_sm] at h₂
  have hc : (c₀ α:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (carrier_c₀_pos ha).ne'
  dsimp only [pr,vel]
  rw [speed_eq α e hy, map_smul, map_smul, map_smul, smul_apply,un_sm,un_sm,un_sm,un_sm]
  change (c₀ α:ℂ) * (1 + (e:ℂ) * y.1) * unpack (T.surface e y) j =
    (c₀ α:ℂ)*unpack (T.flow e y) j + (c₀ α:ℂ)*unpack (T.B (T.surface e y) (T.flow e y)) j ∧
    (c₀ α:ℂ)*(1+(e:ℂ)*y.1)*((c₀ α:ℂ)*unpack (T.flow e y) j) =
    (symbol α j:ℂ)*unpack (T.surface e y) j +
    (c₀ α:ℂ)*((c₀ α:ℂ)*unpack (T.B (T.flow e y) (T.flow e y)) j)/2
  constructor
  · rw [mul_assoc,h₁,mul_add]
  · rw [show (c₀ α:ℂ)*(1+(e:ℂ)*y.1)*((c₀ α:ℂ)*unpack (T.flow e y) j) =
        (c₀ α:ℂ)^2*((1+(e:ℂ)*y.1)*unpack (T.flow e y) j) by ring, h₂]
    field_simp
    ring

theorem steady_germ (ha : 0 < α) {Y : ℂ → Data.Jet W} (hy : SymJet (Y e))
    (he : Y e = (e:ℂ) • (profileData α).G (Y e)) :
    Steady α e (stokes α Y) := by
  obtain ⟨ra,rb,ca,cb⟩ := fixed_profiles α e hy
  refine ⟨unpack_smoothEven_of_fixed ra, unpack_smoothEven_of_fixed rb, ?_, ?_⟩
  · simp only [stokes,carrier_exact ha he]
    norm_num [div_eq_mul_inv]
    ring
  · intro j
    obtain ⟨h₁,h₂⟩ := profile_equations ha hy he j
    constructor
    · simpa only [stokes, Complex.re_ofReal_mul, Complex.add_re, unpack_conv ca cb]
        using congrArg Complex.re h₁
    · simpa only [stokes, Complex.re_ofReal_mul, Complex.add_re,Complex.div_ofNat_re,unpack_conv cb cb]
        using congrArg Complex.re h₂

end Paper
end HPTBW
