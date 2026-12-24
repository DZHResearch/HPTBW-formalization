import HPTBW.HigherOrder.Operator.AllOpBase
import HPTBW.HigherOrder.Operator.AllOpInverse

/-!
# Operator pencil for variable mode separation

See `Pencil` and `pencil_exists`.
-/

noncomputable section
open Filter Topology
namespace HPTBW.AllOp
open Paper Five
set_option maxHeartbeats 900000

theorem embed_zero : embed 0 = 0 := by simp [embed]
theorem embed_lim : Tendsto embed (𝓝 0) (𝓝 0) := by
  have h : Continuous embed := by unfold embed; fun_prop
  simpa only [embed_zero] using h.tendsto 0

theorem acomp {E B C : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C]
    {f : Point → B →L[ℂ] C} {g : Point → E →L[ℂ] B}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    AnalyticAt ℂ (fun v => (f v).comp (g v)) 0 :=
  ((ContinuousLinearMap.compL ℂ E B C).analyticAt_bilinear _).comp₂ hf hg

theorem tile_an {A B K : Point → WOp} (ha : AnalyticAt ℂ A 0)
    (hb : AnalyticAt ℂ B 0) (hk : AnalyticAt ℂ K 0) :
    AnalyticAt ℂ (fun u => tile (A u) (B u) (K u)) 0 := by
  have l : AnalyticAt ℂ (fun _ : Point => ContinuousLinearMap.fst ℂ W W) 0 := analyticAt_const
  have r : AnalyticAt ℂ (fun _ : Point => ContinuousLinearMap.snd ℂ W W) 0 := analyticAt_const
  have i : AnalyticAt ℂ (fun _ : Point => ContinuousLinearMap.inl ℂ W W) 0 := analyticAt_const
  have j : AnalyticAt ℂ (fun _ : Point => ContinuousLinearMap.inr ℂ W W) 0 := analyticAt_const
  exact (acomp i ((acomp ha l).add (acomp hb r))).add
    (acomp j ((acomp hk l).add (acomp ha r)))

theorem border_an {T : Point → WOp2} (ht : AnalyticAt ℂ T 0) (p : ℕ) :
    AnalyticAt ℂ (fun u => border p (T u)) 0 := by
  have l : AnalyticAt ℂ (fun _ : Point => ContinuousLinearMap.fst ℂ W W) 0 := analyticAt_const
  have r : AnalyticAt ℂ (fun _ : Point => ContinuousLinearMap.snd ℂ W W) 0 := analyticAt_const
  have j : AnalyticAt ℂ (fun _ : Point => ContinuousLinearMap.inr ℂ W W) 0 := analyticAt_const
  have k : AnalyticAt ℂ (fun _ : Point => picks p) 0 := analyticAt_const
  exact ht.add (acomp j (acomp k (l.sub (acomp r ht))))

def R : WOp := multiplier (fun j => (weight j:ℂ)⁻¹) (C := 1) (by
  intro j
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos j)]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (abs_nonneg _)))

def N : WOp := multiplier (fun j => (j:ℂ)/(weight j:ℂ)) (C := 1) (by
  intro j
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos j),
    div_le_iff₀ (weight_pos j),one_mul]
  have hj : ‖(j:ℂ)‖ = |(j:ℝ)| := by rw [← Real.norm_eq_abs,← Complex.norm_real]; simp
  rw [hj]
  exact le_add_of_nonneg_left zero_le_one)

private theorem tangent (a x : ℝ) : ∃ T : Point → WOp, AnalyticAt ℂ T 0 ∧
    ∀ᶠ u : RealPt in 𝓝 0, ∀ v : W, ∀ j, T (embed u) v j =
      (Real.tanh (a * q x u j):ℂ)*v j := by
  obtain ⟨F,hF,he⟩ := tanh_family a x
  let m := fun u : Point => -((x:ℂ)+u.2.1)
  have hm : AnalyticAt ℂ m 0 := analyticAt_const.add
    (((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ Two)).analyticAt _) |>.neg
  have h0 : m 0 = -(x:ℂ) := by simp [m]
  rw [← h0] at hF he
  refine ⟨fun u => -F (m u),(hF.comp hm).neg,?_⟩
  filter_upwards [(hm.continuousAt.tendsto.comp embed_lim).eventually he] with u hu
  intro v j
  have hq : (j:ℂ) + m (embed u) = -((q x u j:ℝ):ℂ) := by
    unfold m embed q; push_cast; ring
  change -(F (m (embed u)) v j) = _
  simp only [Function.comp_apply] at hu
  rw [hu,hq,mul_neg,Complex.tanh_neg,← Complex.ofReal_mul,← Complex.ofReal_tanh,neg_mul,neg_neg]

def Eqn (a x : ℝ) (Y : YType) (u : RealPt) (T : WOp2) :=
  ∀ v : W × W, ∀ j : ℤ,
    let V := velN Y (ep (embed u))
    let H := eta Y (ep (embed u))
    (unpack (T v).1 j = U a x u j * unpack v.1 j + Q x u j *
      (unpack v.2 j + unpack (wc V v.1) j + unpack (wc H v.2) j)) ∧
    (unpack (T v).2 j = K a x Y u j * unpack v.1 j +
      U a x u j * unpack v.2 j + Q x u j * unpack (wc V v.2) j)

structure Pencil (p : ℕ) (a x : ℝ) (Y : YType) where
  T : Point → WOp2
  an : AnalyticAt ℂ T 0
  unit : IsUnit (border p (T 0))
  eqn : ∀ᶠ u : RealPt in 𝓝 0, Eqn a x Y u (T (embed u))

private theorem unR (v : W) (j : ℤ) : unpack (R v) j = (weight j:ℂ)⁻¹ * unpack v j := by
  unfold unpack
  rw [R,multiplier_apply,mul_div_assoc]

private theorem unN (v : W) (j : ℤ) : unpack (N v) j = (j:ℂ)/(weight j:ℂ) * unpack v j := by
  unfold unpack
  rw [N,multiplier_apply,mul_div_assoc]

theorem pencil_exists {a x : ℝ} {p : ℕ} {Y : YType} (ha : 0 < a) (hx : 0 < x)
    (hp : 1 < (p:ℝ)) (hr : wave a x + wave a (x+p) = p) (hY : Germ a Y) :
    Nonempty (Pencil p a x Y) := by
  obtain ⟨F,hF,h⟩ := tangent a x
  let D := fun u : Point => ((x:ℂ)+u.2.1) • R - N
  let A := fun u : Point => freq a x u • R - D u + (D u).comp (wc (velN Y (ep u)))
  let B := fun u : Point => D u + (D u).comp (wc (eta Y (ep u)))
  let G := fun u : Point => (tau Y (ep u)/(Real.tanh a:ℂ)) • (R.comp (F u))
  have he : AnalyticAt ℂ ep 0 :=
    ((ContinuousLinearMap.fst ℂ ℂ Two).analyticAt _).prod analyticAt_const
  have hD : AnalyticAt ℂ D 0 :=
    ((analyticAt_const.add (((ContinuousLinearMap.fst ℂ ℂ ℂ).comp
      (ContinuousLinearMap.snd ℂ ℂ Two)).analyticAt _)).smul analyticAt_const).sub analyticAt_const
  have hf : AnalyticAt ℂ (freq a x) 0 := analyticAt_const.add
    (((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ Two)).analyticAt _)
  have hA : AnalyticAt ℂ A 0 := ((hf.smul analyticAt_const).sub hD).add
    (acomp hD ((wc.analyticAt _).comp ((vel_an hY 0).comp (g := velN Y) (f := ep) he)))
  have hB : AnalyticAt ℂ B 0 :=
    hD.add (acomp hD ((wc.analyticAt _).comp ((eta_an hY 0).comp (g := eta Y) (f := ep) he)))
  have hG : AnalyticAt ℂ G 0 := ((tau_an hY 0).comp (f := ep) he).div_const.smul
    (acomp (analyticAt_const (v := R)) hF)
  refine ⟨⟨_,tile_an hA hB hG,?_,?_⟩⟩
  · have h0 (v : W) (j : ℤ) : F 0 v j = (Real.tanh (a*(x-j)):ℂ)*v j := by
      simpa only [embed_zero,q,Prod.snd_zero,Prod.fst_zero,add_zero] using h.self_of_nhds v j
    apply base_unit ha hx hp hr
    · intro v j
      simp [A,D,ep,freq,diag]
      change ((x:ℂ)+(wave a x:ℂ))*R v j - ((x:ℂ)*R v j - N v j) = _
      rw [R,N,multiplier_apply,multiplier_apply]
      ring
    · intro v j
      simp [B,D,ep,upper]
      change (x:ℂ)*R v j - N v j = _
      rw [R,N,multiplier_apply,multiplier_apply]
      ring
    · intro v j
      simp [G,ep,lower,-Complex.ofReal_tanh]
      change (Real.tanh a:ℂ)⁻¹ * R (F 0 v) j = _
      rw [R,multiplier_apply,h0]
      ring
  · filter_upwards [h] with u hu
    intro v j
    have hq (b : W) : unpack (D (embed u) b) j = Q x u j * unpack b j := by
      change unpack (((x:ℂ)+(u.2.1:ℂ)) • R b - N b) j = _
      rw [un_sub,un_sm,unR,unN]
      unfold Q q; push_cast; ring
    have hg (b : W) : unpack (G (embed u) b) j = K a x Y u j * unpack b j := by
      change unpack ((_ : ℂ) • R (F (embed u) b)) j = _
      rw [un_sm,unR,unpack,hu,K,unpack]
      ring
    simp only [tile_apply,A,B,add_apply,sub_apply,ContinuousLinearMap.comp_apply,smul_apply,
      un_add,un_sub,un_sm,hq,hg,unR]
    unfold U Q
    constructor <;> ring
end HPTBW.AllOp
