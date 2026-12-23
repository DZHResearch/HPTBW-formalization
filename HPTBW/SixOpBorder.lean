import HPTBW.SixOpInv
import HPTBW.SixOpSymbols
import HPTBW.FiveWaveAn
import HPTBW.FullPencil

/-! The analytic inverse on all Fourier coordinates with two prescribed
surface amplitudes. The two omitted equations are recorded as residuals. -/
noncomputable section
open Filter Topology
namespace HPTBW.Six
open Paper FullPencil
open Five (eta velN tau eta_an vel_an tau_an YType)

private def M (A B K : WOp) : WOp2 :=
  let p := ContinuousLinearMap.fst ℂ W W
  let q := ContinuousLinearMap.snd ℂ W W
  let u := A.comp q - B.comp p
  let v := K.comp p - B.comp q
  (ContinuousLinearMap.inl ℂ W W).comp u +
    (ContinuousLinearMap.inr ℂ W W).comp (v + picks.comp (p-v))

private theorem M_apply (A B K : WOp) (v : W × W) :
    M A B K v = (A v.2 - B v.1, K v.1 - B v.2 + picks (v.1 - (K v.1 - B v.2))) := by
  change (A v.2 - B v.1, (0:W)) + (0, K v.1 - B v.2 + picks (v.1 - (K v.1 - B v.2))) = _
  simp

private theorem M_an {A B K : Two → WOp} {p : Two} (hA : AnalyticAt ℂ A p)
    (hB : AnalyticAt ℂ B p) (hK : AnalyticAt ℂ K p) :
    AnalyticAt ℂ (fun u => M (A u) (B u) (K u)) p := by
  have l : AnalyticAt ℂ (fun _ => ContinuousLinearMap.fst ℂ W W) p := analyticAt_const
  have r : AnalyticAt ℂ (fun _ => ContinuousLinearMap.snd ℂ W W) p := analyticAt_const
  have i : AnalyticAt ℂ (fun _ => ContinuousLinearMap.inl ℂ W W) p := analyticAt_const
  have j : AnalyticAt ℂ (fun _ => ContinuousLinearMap.inr ℂ W W) p := analyticAt_const
  have P : AnalyticAt ℂ (fun _ => picks) p := analyticAt_const
  have u := (analytic_comp hA r).sub (analytic_comp hB l)
  have v := (analytic_comp hK l).sub (analytic_comp hB r)
  exact (analytic_comp i u).add (analytic_comp j (v.add (analytic_comp P (l.sub v))))

private theorem M_unit {a : ℝ} (ha : 0 < a) (hx : P4.loc a ∈ Set.Ioo (1:ℝ) (3/2))
    {B K : WOp} (hb : ∀ u : W, ∀ j : ℤ, B u j = coeff a j * u j)
    (hk : ∀ u : W, ∀ j : ℤ, K u j = (scaledK a (q0 a j):ℂ) * u j) :
    IsUnit (M 1 B K) := by
  apply bordered_unit ha hx hb
  intro u j
  rw [M_apply]
  change (u.2 j - B u.1 j, K u.1 j - B u.2 j + picks (u.1 - (K u.1 - B u.2)) j) = _
  rw [picks_apply]
  change (u.2 j - B u.1 j, K u.1 j - B u.2 j +
    if j = -1 ∨ j = -5 then u.1 j - (K u.1 j - B u.2 j) else 0) = _
  rw [hb,hb,hk]
  split <;> simp

private def shiftQ (c : Center) (p : Two) : ℂ := c.d*p.1^2 + c.D*p.1^4 + c.d6*p.1^6
private theorem shiftQ_re (c : Center) (e : ℝ) (z : ℂ) :
    shiftQ c (e,z) = (dx c e:ℂ) := by simp [shiftQ,dx]

private structure Ops (a : ℝ) (Y : YType) (c : Center) where
  A : Two → WOp
  B : Two → WOp
  K : Two → WOp
  aa : ∀ z, AnalyticAt ℂ A (0,z)
  ab : ∀ z, AnalyticAt ℂ B (0,z)
  ak : ∀ z, AnalyticAt ℂ K (0,z)
  base : ∀ z, IsUnit (M (A (0,z)) (B (0,z)) (K (0,z)))
  eqn : ∀ z₀ : ℂ, ∀ᶠ p : ℝ × ℂ in 𝓝 ((0:ℝ),z₀), ∀ v : W, ∀ j : ℤ,
    let u : Two := (p.1,p.2)
    let q := q0 a j + dx c p.1
    let b := 1 - freqN a c u / (q:ℂ)
    unpack (A u v) j = unpack v j + unpack (wc (eta Y u) v) j ∧
    unpack (B u v) j = b * unpack v j - unpack (wc (velN Y u) v) j ∧
    unpack (K u v) j = tau Y u * (scaledK a q:ℂ) * unpack v j

private theorem ops {a : ℝ} {Y : YType} (ha : 0 < a) (hx : P4.loc a ∈ Set.Ioo (1:ℝ) (3/2))
    (hY : Germ a Y) (c : Center) : Nonempty (Ops a Y c) := by
  obtain ⟨R,G,hR,hG,h⟩ := symbols hx.1 hx.2 a
  let A (p : Two) : WOp := 1 + wc (eta Y p)
  let B (p : Two) : WOp := 1 - freqN a c p • R (shiftQ c p) - wc (velN Y p)
  let K (p : Two) : WOp := tau Y p • G (shiftQ c p)
  have hp (z : ℂ) : AnalyticAt ℂ (fun p : Two => p.1) (0,z) :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
  have hq (z : ℂ) : AnalyticAt ℂ (shiftQ c) (0,z) :=
    ((analyticAt_const.mul ((hp z).pow 2)).add (analyticAt_const.mul ((hp z).pow 4))).add
      (analyticAt_const.mul ((hp z).pow 6))
  have hν (z : ℂ) : AnalyticAt ℂ (freqN a c) (0,z) := by
    have hz : AnalyticAt ℂ (fun p : Two => p.2) (0,z) := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _
    exact ((analyticAt_const.add ((analyticAt_const.mul ((hp z).pow 2)).add
      (analyticAt_const.mul ((hp z).pow 4)))).add (analyticAt_const.mul ((hp z).pow 6))).add
      (((hp z).pow 6).mul hz)
  refine ⟨⟨A,B,K,fun z => analyticAt_const.add ((wc.analyticAt _).comp (eta_an hY z)),?_,?_,?_,?_⟩⟩
  · intro z
    have hr : AnalyticAt ℂ R (shiftQ c (0,z)) := by simpa [shiftQ] using hR
    exact (analyticAt_const.sub ((hν z).smul (hr.comp (hq z)))).sub ((wc.analyticAt _).comp (vel_an hY z))
  · intro z
    have hg : AnalyticAt ℂ G (shiftQ c (0,z)) := by simpa [shiftQ] using hG
    exact (tau_an hY z).smul (hg.comp (hq z))
  · intro z
    have h0 (u : W) (j : ℤ) : R 0 u j = (q0 a j:ℂ)⁻¹ * u j ∧
        G 0 u j = (scaledK a (q0 a j):ℂ) * u j := by
      simpa [q0] using h.self_of_nhds u j
    simp [A,B,K,shiftQ,freqN]
    apply M_unit ha hx
    · intro u j
      change u j - (s0 a:ℂ) * R 0 u j = _
      rw [(h0 u j).1, coeff,div_eq_mul_inv]
      ring
    · exact fun u j => (h0 u j).2
  · intro z
    have ht : Tendsto (fun p : ℝ × ℂ => dx c p.1) (𝓝 ((0:ℝ),z)) (𝓝 0) := by
      have hc : Continuous (fun p : ℝ × ℂ => dx c p.1) := by unfold dx; fun_prop
      simpa [dx] using hc.tendsto ((0:ℝ),z)
    filter_upwards [ht.eventually h] with p hp'
    intro v j
    have hr : unpack (R (dx c p.1) v) j = (q0 a j + dx c p.1:ℝ)⁻¹ * unpack v j := by
      rw [unpack,(hp' v j).1, mul_div_assoc,Complex.ofReal_inv]
      rfl
    have hg : unpack (G (dx c p.1) v) j = (scaledK a (q0 a j + dx c p.1):ℂ)*unpack v j := by
      rw [unpack,(hp' v j).2,mul_div_assoc]
      rfl
    refine ⟨un_add _ _ _,?_,?_⟩
    · change unpack (v - freqN a c (p.1,p.2) • R (shiftQ c (p.1,p.2)) v -
        wc (velN Y (p.1,p.2)) v) j = _
      rw [un_sub,un_sub,un_sm,shiftQ_re,hr,Complex.ofReal_inv]
      ring
    · change unpack (tau Y (p.1,p.2) • G (shiftQ c (p.1,p.2)) v) j = _
      rw [un_sm,shiftQ_re,hg,mul_assoc]


theorem columns {a : ℝ} {Y : YType} (ha : 0 < a) (hx : P4.loc a ∈ Set.Ioo (1:ℝ) (3/2))
    (hY : Germ a Y) (c : Center) (k : ℤ) (hk : k = -1 ∨ k = -5) :
    Nonempty (Col a Y c k) := by
  obtain ⟨O⟩ := ops ha hx hY c
  let T (p : Two) := M (O.A p) (O.B p) (O.K p)
  let f : W × W := (0,lp.single 1 k (wt k:ℂ))
  let U (p : Two) := Ring.inverse (T p) f
  let F (p : Two) := (U p).1
  let L (p : Two) := (U p).2
  let R (p : Two) := O.K p (F p) - O.B p (L p)
  have hT (z : ℂ) : AnalyticAt ℂ T (0,z) := M_an (O.aa z) (O.ab z) (O.ak z)
  have hu (z : ℂ) : IsUnit (T (0,z)) := O.base z
  have hU (z : ℂ) : AnalyticAt ℂ U (0,z) := by
    have hi : AnalyticAt ℂ (fun p => Ring.inverse (T p)) (0,z) :=
      (analyticAt_inverse (𝕜 := ℂ) (hu z).unit).comp (f := T) (hT z)
    exact ((ContinuousLinearMap.apply ℂ (W × W) f).analyticAt _).comp hi
  have hF (z : ℂ) : AnalyticAt ℂ F (0,z) := ((ContinuousLinearMap.fst ℂ W W).analyticAt _).comp (hU z)
  have hL (z : ℂ) : AnalyticAt ℂ L (0,z) := ((ContinuousLinearMap.snd ℂ W W).analyticAt _).comp (hU z)
  have hR (z : ℂ) : AnalyticAt ℂ R (0,z) :=
    (((ContinuousLinearMap.id ℂ WOp).analyticAt_bilinear _).comp₂ (O.ak z) (hF z)).sub
      (((ContinuousLinearMap.id ℂ WOp).analyticAt_bilinear _).comp₂ (O.ab z) (hL z))
  refine ⟨⟨F,L,R,hF,hL,hR,?_⟩⟩
  intro z
  let castP (p : ℝ × ℂ) : Two := (p.1,p.2)
  have ht : Tendsto castP (𝓝 ((0:ℝ),z)) (𝓝 (0,z)) := by
    have hc : Continuous castP := by unfold castP; fun_prop
    simpa [castP] using hc.tendsto ((0:ℝ),z)
  have hu' : ∀ᶠ p in 𝓝 ((0:ℂ),z), IsUnit (T p) :=
    (hT z).continuousAt.eventually (Units.isOpen.eventually_mem (hu z))
  filter_upwards [ht.eventually hu',O.eqn z] with p hp h
  let u := castP p
  have hu0 : T u (U u) = f := by
    change ((T u * Ring.inverse (T u)) f) = f
    rw [Ring.mul_inverse_cancel _ hp]
    rfl
  unfold T at hu0
  rw [M_apply] at hu0
  have h1 : O.A u (L u) = O.B u (F u) := sub_eq_zero.mp (congrArg Prod.fst hu0)
  intro j
  refine ⟨?_,?_,?_⟩
  · exact (h (L u) j).1.symm.trans ((congrArg (fun v => unpack v j) h1).trans (h (F u) j).2.1)
  · change unpack (O.K u (F u) - O.B u (L u)) j = _
    rw [un_sub,(h (F u) j).2.2,(h (L u) j).2.1,sub_sub_eq_add_sub]
    exact add_sub_right_comm _ _ _
  · have h2 : R u j + picks (F u - R u) j = (lp.single 1 k (wt k:ℂ):W) j :=
      congrArg (fun v : W × W => v.2 j) hu0
    rw [picks_apply] at h2
    split
    next hj =>
      rw [ite_eq_left hj] at h2
      change R u j + (F u j - R u j) = _ at h2
      rw [add_sub_cancel] at h2
      change F u j / (wt j:ℂ) = _
      rw [h2]
      by_cases hjk : j = k
      · subst j
        rw [ite_eq_left rfl,lp.single_apply_self,div_self (Complex.ofReal_ne_zero.mpr (wt_pos _).ne')]
      · simp [hjk,lp.single_apply]
    next hj =>
      have hjk : j ≠ k := fun e => hj (e.symm ▸ hk)
      simp [hj,hjk,lp.single_apply] at h2
      change R u j / (wt j:ℂ) = _
      rw [h2,zero_div]

end HPTBW.Six
