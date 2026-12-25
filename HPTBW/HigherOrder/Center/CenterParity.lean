import HPTBW.HigherOrder.Operator.AllOpUnique
import HPTBW.HigherOrder.Growth.IslandLaw

/-! Translation through a half-period acts diagonally on the full weighted
Fourier space.  It sends the actual wave at e to the wave at -e, preserves
the two diagonal entries and multiplies the coupling by (-1)^p. -/
noncomputable section
namespace HPTBW.AllOp
open Filter Topology Paper Five
set_option maxHeartbeats 1100000

namespace HalfPeriod

def sign (j : ℤ) : ℂ := (-1:ℂ)^j

theorem sign_add (j k : ℤ) : sign (j + k) = sign j * sign k :=
  zpow_add₀ (by norm_num) _ _

theorem sign_mul (j : ℤ) : sign j * sign j = 1 := by
  rw [sign, ← mul_zpow,neg_mul_neg,one_mul,one_zpow]

def T : W →L[ℂ] W := multiplier sign (C:=1) (by intro j; simp [sign])

theorem un_T (f : W) (j : ℤ) : unpack (T f) j = sign j * unpack f j := by
  rw [unpack,T,multiplier_apply,unpack,mul_div_assoc]

theorem T_phi : T phi = -phi := by
  apply lp.ext
  funext j
  simp only [T,multiplier_apply,lp.coeFn_neg,Pi.neg_apply,phi_apply]
  split
  next h => rcases h with rfl|rfl <;> simp [sign]
  next => simp

theorem T_R {a : ℝ} (ha : 0 < a) (f : W) : T (Rop a f) = Rop a (T f) := by
  apply lp.ext
  funext j
  simp only [T,multiplier_apply,Rop_apply ha]
  split <;> simp [mul_div_assoc]

theorem T_wc (f g : W) : T (wc f g) = wc (T f) (T g) := by
  apply unpack_injective
  funext j
  rw [un_T,unpack_wc,unpack_wc,← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [un_T,un_T,mul_mul_mul_comm (sign _),← sign_add,sub_add_cancel]

theorem avg_T (f : W) : avg1 (T f) = -avg1 f := by
  simp [avg1_apply,un_T,sign]
  ring

def J (y : Data.Jet W) : Data.Jet W := (-y.1,-T y.2.1,-T y.2.2)

theorem T_unit (f : W) : T (phi + f) = -(phi + -T f) := by
  rw [map_add,T_phi,neg_add,neg_neg]

theorem equivariant {a : ℝ} (ha : 0 < a) (e : ℂ) (y : Data.Jet W) :
    J (e • (profileData a).G y) = (-e) • (profileData a).G (J y) := by
  have hl : T ((profileData a).lhs y) = (profileData a).lhs (J y) := by
    simp only [Data.lhs,profileData,map_sub T,T_wc,T_unit,map_smul T,J,
      map_neg,neg_apply,neg_neg,smul_neg,neg_smul]
  have hr : T ((profileData a).rhs y) = (profileData a).rhs (J y) := by
    simp only [Data.rhs,profileData,map_sub T,T_wc,T_unit,map_smul T,J,
      map_neg,neg_apply,neg_neg,smul_neg,neg_smul]
  have hf : T ((profileData a).f y) = (profileData a).f (J y) := by
    change T (Rop a _) = Rop a _
    rw [T_R ha,map_add,hl,hr]
  have hg : T ((profileData a).g y) = (profileData a).g (J y) := by
    rw [Data.g,map_sub,hf,hl]; rfl
  have hs : (profileData a).speed y = (profileData a).speed (J y) := by
    unfold Data.speed
    change avg1 _ = avg1 _
    rw [← neg_neg (avg1 _),← avg_T]
    simp only [show (profileData a).B = wc from rfl,show (profileData a).φ = phi from rfl,
      map_add,map_smul T,T_wc,T_phi,hf,hg,J,map_neg,neg_apply,smul_add,
      neg_neg,smul_neg,neg_smul,sub_eq_add_neg,neg_add]
  simp only [J,Prod.smul_mk,Data.G,map_smul T,hf,hg,hs,neg_smul]
  rfl

variable {p : ℕ} {a x : ℝ} {Y : YType} {k : ℤ}

/-- The contraction equation determines the transformed germ uniquely. -/
theorem germ (ha : 0 < a) (hY : Germ a Y) :
    ∀ᶠ e in 𝓝 (0:ℂ), Y (-e) = J (Y e) := by
  obtain ⟨y,_,_,_,hu⟩ := (profileData a).solve
  have hn : Tendsto (fun e : ℂ => -e) (𝓝 0) (𝓝 0) := by
    simpa using continuous_neg.tendsto (0:ℂ)
  have ht := hY.1.continuousAt.tendsto
  rw [hY.2.1] at ht
  have hj : Continuous J := by unfold J; fun_prop
  have hJ := (hj.tendsto 0).comp ht
  rw [show J 0 = 0 by simp [J]] at hJ
  filter_upwards [hY.2.2.1,hn.eventually hY.2.2.1,(hn.prodMk_nhds (ht.comp hn)).eventually hu,
    (hn.prodMk_nhds hJ).eventually hu] with e he hn hy hy'
  exact (hy hn).trans (hy' ((congrArg J he).trans (equivariant ha _ _))).symm

theorem waves (ha : 0 < a) (hY : Germ a Y) :
    ∀ᶠ e in 𝓝 (0:ℂ), tau Y (-e,0) = tau Y (e,0) ∧
      eta Y (-e,0) = T (eta Y (e,0)) ∧ velN Y (-e,0) = T (velN Y (e,0)) := by
  filter_upwards [germ ha hY] with e he
  have hc : C Y (-e) = C Y e := by simp [C,he,J]
  simp only [tau,hc,eta,velN,map_smul T,T_unit,he,J,neg_smul,smul_neg,and_self]

def turn (k : ℤ) (f : W) := sign k • T f

theorem un_turn (k : ℤ) (f : W) (j : ℤ) :
    unpack (turn k f) j = (sign k * sign j) * unpack f j := by
  rw [turn,un_sm,un_T,mul_assoc]

theorem turn_wc (k : ℤ) (f g : W) :
    wc (T f) (turn k g) = turn k (wc f g) := by
  rw [turn,turn,map_smul,T_wc]

def invAmp (w : RealPt) : RealPt := (-w.1,w.2)

theorem invAmp_lim : Tendsto invAmp (𝓝 0) (𝓝 0) := by
  have h : Continuous invAmp := by unfold invAmp; fun_prop
  simpa [invAmp] using! h.tendsto 0

theorem column_turn (ha : 0 < a) (hx : 0 < x) (hp : 1 < (p:ℝ))
    (hr : wave a x + wave a (x+p) = p) (hY : Germ a Y) (A : Col p a x Y k) :
    ∀ᶠ w : RealPt in 𝓝 0, ∀ j : ℤ,
      block A j (w.2.2,((-w.1:ℝ):ℂ),w.2.1) =
        (sign k * sign j) * block A j (w.2.2,(w.1:ℂ),w.2.1) := by
  have ht : Tendsto (fun w : RealPt => (w.1:ℂ)) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun w : RealPt => (w.1:ℂ)) := by fun_prop
    simpa using h.tendsto 0
  filter_upwards [A.eqn,invAmp_lim.eventually A.eqn,
    invAmp_lim.eventually (unique_column ha hx hp hr hY A),
    ht.eventually (waves ha hY)] with w hA hB hu hw
  obtain ⟨htau,he,hv⟩ := hw
  have hq (j : ℤ) : Q x (invAmp w) j = Q x w j := rfl
  have hU (j : ℤ) : U a x (invAmp w) j = U a x w j := rfl
  have hK (j : ℤ) : K a x Y (invAmp w) j = K a x Y w j := by
    rw [K,K,show ep (embed (invAmp w)) = (- (w.1:ℂ),0) by simp [ep,embed,invAmp],htau]
    rfl
  have hE : eta Y (ep (embed (invAmp w))) = T (eta Y (ep (embed w))) := by
    simpa only [ep,embed,invAmp,Complex.ofReal_neg] using he
  have hV : velN Y (ep (embed (invAmp w))) = T (velN Y (ep (embed w))) := by
    simpa only [ep,embed,invAmp,Complex.ofReal_neg] using hv
  let v := (turn k (A.h (embed w)),turn k (A.r (embed w)))
  have hs : Solves p a x Y k (invAmp w) v := by
    intro j
    obtain ⟨h₁,h₂,h₃⟩ := hA j
    dsimp only [v]
    simp only [hK,hU,hq,hV,hE,turn_wc,un_turn]
    constructor
    · linear_combination (sign k * sign j) * h₁
    · split
      next hj =>
        rw [ite_eq_left hj] at h₃
        by_cases hk : j = k
        · subst j; rw [h₃,sign_mul,one_mul]
        · simp [h₃,hk]
      next hj =>
        rw [ite_eq_right hj] at h₃
        linear_combination (sign k * sign j) * (h₃ - h₂)
  have h' := hu v hs
  have hh : A.h (embed (invAmp w)) = turn k (A.h (embed w)) := congrArg Prod.fst h'
  have hb : A.r (embed (invAmp w)) = turn k (A.r (embed w)) := congrArg Prod.snd h'
  intro j
  change reduced A j (embed (invAmp w)) = _ * reduced A j (embed w)
  rw [reduced_eq,reduced_eq,(hB j).2.1,hh,hb,hK,hU,hq,hV,turn_wc,un_turn,un_turn,
    un_turn,(hA j).2.1]
  ring

end HalfPeriod

open HalfPeriod

variable {p : ℕ} {a x : ℝ} {Y : YType}

/-- The local simultaneous zeros of the diagonal entries are even in the
amplitude. The signed off-diagonal entry there has the parity of the gap. -/
theorem joint_parity (ha : 0 < a) (hx : 0 < x) (hp : 1 < (p:ℝ))
    (hr : wave a x + wave a (x+p) = p) (hY : Germ a Y)
    (l : Col p a x Y 0) (r : Col p a x Y (-(p:ℤ)))
    {z y : ℂ → ℂ} (hj : Center.Joint (block l 0) (block r (-(p:ℤ))) z y) :
    ∀ᶠ e : ℝ in 𝓝 (0:ℝ), z (-e) = z e ∧ y (-e) = y e ∧
      betaAt l z y (-e) = (-1:ℝ)^p * betaAt l z y e := by
  have hL := block_real ha hx hY l l (.inl rfl) (.inl rfl)
  have hR := block_real ha hx hY r r (.inr rfl) (.inr rfl)
  have he : Tendsto (fun e : ℝ => (e:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto (0:ℝ)
  have hn : Tendsto (fun e : ℝ => ((-e:ℝ):ℂ)) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.comp continuous_neg).tendsto (0:ℝ)
  have hz := hj.az.continuousAt.tendsto.comp he
  have hy := hj.ay.continuousAt.tendsto.comp he
  rw [hj.z0] at hz
  rw [hj.y0] at hy
  have hyr : Tendsto (fun e : ℝ => (y e).re) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp hy
  have ht : Tendsto (fun e : ℝ => (e,(y e).re,z e)) (𝓝 0) (𝓝 (0:RealPt)) :=
    tendsto_id.prodMk_nhds (hyr.prodMk_nhds hz)
  have hu : Tendsto (fun e : ℝ => (z e,((-e:ℝ):ℂ),y e)) (𝓝 0) (𝓝 (0:Morse.X)) :=
    hz.prodMk_nhds (hn.prodMk_nhds hy)
  filter_upwards [he.eventually hj.eqn,hj.real hL hR,hu.eventually hj.unique,
    ht.eventually (column_turn ha hx hp hr hY l),
    ht.eventually (column_turn ha hx hp hr hY r)] with e h hre hU hl hr'
  have hy' := Complex.conj_eq_iff_re.mp hre.2
  have h0 := hl 0
  have hp' := hr' (-(p:ℤ))
  have hb := hl (-(p:ℤ))
  rw [hy',h.1,mul_zero] at h0
  rw [hy',h.2,mul_zero] at hp'
  obtain ⟨hz',hy''⟩ := hU h0 hp'
  refine ⟨hz'.symm,hy''.symm,?_⟩
  have hsign : HalfPeriod.sign 0 * HalfPeriod.sign (-(p:ℤ)) = Complex.ofReal ((-1:ℝ)^p) := by
    rw [HalfPeriod.sign,HalfPeriod.sign,zpow_zero,one_mul,zpow_neg,← inv_zpow,inv_neg,inv_one,zpow_natCast]
    push_cast
    rfl
  rw [hy',hsign] at hb
  simp only [betaAt,Center.beta,Center.shift,Center.offset,Function.comp_apply,zero_add,
    ← hz',← hy'',hb,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem beta_parity (ha : 0 < a) (hx : 0 < x) (hp : 1 < (p:ℝ))
    (hr : wave a x + wave a (x+p) = p) (hY : Germ a Y)
    (l : Col p a x Y 0) (r : Col p a x Y (-(p:ℤ)))
    {z y : ℂ → ℂ} (hj : Center.Joint (block l 0) (block r (-(p:ℤ))) z y) :
    ∀ᶠ e in 𝓝 (0:ℝ), betaAt l z y (-e) = (-1:ℝ)^p * betaAt l z y e :=
  (joint_parity ha hx hp hr hY l r hj).mono fun _ h => h.2.2

end HPTBW.AllOp
