import HPTBW.HigherOrder.Operator.AllOpPencil

/-!
# Schur columns and the kernel condition

See `schur_zero` and `schur_ne`.
-/
noncomputable section
open Filter Topology
namespace HPTBW.AllOp
open Paper Five
set_option maxHeartbeats 700000

variable {p : ℕ} {a x : ℝ} {Y : YType}

def Basis (p : ℕ) (k : ℤ) (T : WOp2) (v : W × W) : Prop :=
  (T v).1 = 0 ∧ ∀ j : ℤ, if j = 0 ∨ j = -(p:ℤ) then
    unpack v.1 j = if j = k then 1 else 0
    else unpack (T v).2 j = 0

theorem basis {T : WOp2} {k : ℤ} (hk : k = 0 ∨ k = -(p:ℤ))
    (v : W × W) (h : border p T v = (0,lp.single 1 k (wt k:ℂ))) :
    Basis p k T v := by
  have H (j : ℤ) := border_at p T v j
  constructor
  · apply lp.ext
    funext j
    have h' := H j
    rw [h] at h'
    exact (congrArg Prod.fst h').symm
  intro j
  have h' := H j
  rw [h] at h'
  have h₂ := (congrArg Prod.snd h').symm
  dsimp only [pairAt] at h₂
  split
  next hj =>
    rw [ite_eq_left hj] at h₂
    by_cases e : j = k
    · subst j
      rw [unpack,h₂,lp.single_apply_self,div_self (Complex.ofReal_ne_zero.mpr (wt_pos k).ne'),
        ite_eq_left rfl]
    · simp [unpack,h₂,lp.single_apply,e]
  next hj =>
    have hne : j ≠ k := fun e => hj (e.symm ▸ hk)
    rw [ite_eq_right hj] at h₂
    simp [unpack,h₂,lp.single_apply,hne]

def vector {k} (v : Col p a x Y k) (u : Point) := (v.h u,v.r u)

theorem column (F : Pencil p a x Y) (k : ℤ) (hk : k = 0 ∨ k = -(p:ℤ)) :
    ∃ v : Col p a x Y k, ∀ᶠ u : Point in 𝓝 0,
      Basis p k (F.T u) (vector v u) ∧ v.R u = (F.T u (vector v u)).2 := by
  let f : W × W := (0,lp.single 1 k (wt k:ℂ))
  let T (u : Point) := border p (F.T u)
  let V (u : Point) := Ring.inverse (T u) f
  let r (u : Point) := (F.T u (V u)).2
  have ht : AnalyticAt ℂ T 0 := border_an F.an p
  have hu : IsUnit (T 0) := F.unit
  have hv : AnalyticAt ℂ V 0 := by
    have hi : AnalyticAt ℂ (fun u => Ring.inverse (T u)) 0 :=
      (analyticAt_inverse (𝕜 := ℂ) hu.unit).comp (f := T) ht
    exact ((ContinuousLinearMap.apply ℂ (W × W) f).analyticAt _).comp hi
  have hr : AnalyticAt ℂ r 0 :=
    ((ContinuousLinearMap.snd ℂ W W).analyticAt _).comp
      (f := fun u => F.T u (V u))
      ((((ContinuousLinearMap.id ℂ WOp2).analyticAt_bilinear _).comp₂ F.an hv))
  have hb : ∀ᶠ u : Point in 𝓝 0, Basis p k (F.T u) (V u) := by
    have ht' : ∀ᶠ u : Point in 𝓝 0, IsUnit (T u) :=
      ht.continuousAt.eventually (Units.isOpen.eventually_mem hu)
    filter_upwards [ht'] with u h
    apply basis hk
    change ((T u * Ring.inverse (T u)) f) = f
    rw [Ring.mul_inverse_cancel _ h]
    rfl
  refine ⟨⟨fun u => (V u).1,fun u => (V u).2,r,
    ((ContinuousLinearMap.fst ℂ W W).analyticAt _).comp hv,
    ((ContinuousLinearMap.snd ℂ W W).analyticAt _).comp hv,hr,?_⟩,
    hb.mono fun _ h => ⟨h,rfl⟩⟩
  filter_upwards [F.eqn,embed_lim.eventually hb] with u he h
  intro j
  obtain ⟨h₁,h₂⟩ := he (V (embed u)) j
  rw [h.1] at h₁
  exact ⟨h₁.symm.trans (by simp [unpack]),h₂,h.2 j⟩

private theorem kernel_scalars {u v w t : ℂ} (h : u*t-w*v=0) :
    ∃ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ x*u+y*v=0 ∧ x*w+y*t=0 := by
  by_cases hu : u = 0
  · by_cases hw : w = 0
    · exact ⟨1,0,Or.inl one_ne_zero,by simp [hu],by simp [hw]⟩
    · exact ⟨t,-w,Or.inr (neg_ne_zero.mpr hw),by linear_combination h,by ring⟩
  · exact ⟨-v,u,Or.inr hu,by ring,by linear_combination h⟩

private theorem solve_scalars {u v w t : ℂ} (h : u*t-w*v ≠ 0) (b d : ℂ) :
    ∃ x y : ℂ, x*u+y*v=b ∧ x*w+y*t=d := by
  refine ⟨(b*t-d*v)/(u*t-w*v),(d*u-b*w)/(u*t-w*v),?_⟩
  constructor <;> simp only [div_eq_mul_inv]
  · linear_combination b * mul_inv_cancel₀ h
  · linear_combination d * mul_inv_cancel₀ h

variable {T : WOp2} {l r : W × W}

theorem schur_zero (hp : 1 < (p:ℝ)) (hl : Basis p 0 T l) (hr : Basis p (-(p:ℤ)) T r)
    (h : unpack (T l).2 0 * unpack (T r).2 (-(p:ℤ)) -
      unpack (T l).2 (-(p:ℤ)) * unpack (T r).2 0 = 0) :
    ∃ u : W × W, u ≠ 0 ∧ T u = 0 := by
  have hpp : p ≠ 0 := by exact_mod_cast (zero_lt_one.trans hp).ne'
  obtain ⟨s,t,hn,h₁,h₂⟩ := kernel_scalars h
  refine ⟨s • l + t • r,?_,?_⟩
  · intro he
    have hz (j : ℤ) : s * unpack l.1 j + t * unpack r.1 j = 0 := by
      have h' := congrArg (fun z : W × W => unpack z.1 j) he
      simpa only [Prod.fst_add,Prod.smul_fst,un_add,un_sm,Prod.fst_zero,
        show unpack (0:W) j = 0 by simp [unpack]] using h'
    rcases hn with hn|hn
    · have a := hl.2 0
      have b := hr.2 0
      simp [hpp] at a b
      simpa [a,b,hn] using hz 0
    · have a := hl.2 (-(p:ℤ))
      have b := hr.2 (-(p:ℤ))
      simp [hpp] at a b
      simpa [a,b,hn] using hz (-(p:ℤ))
  rw [map_add,map_smul,map_smul]
  apply Prod.ext
  · simp [hl.1,hr.1]
  apply unpack_injective
  funext j
  simp only [Prod.snd_add,Prod.smul_snd,un_add,un_sm,Prod.snd_zero,
    show unpack (0:W) j = 0 by simp [unpack]]
  by_cases hj : j = 0 ∨ j = -(p:ℤ)
  · rcases hj with rfl|rfl
    · exact h₁
    · exact h₂
  · have a := hl.2 j
    have b := hr.2 j
    rw [ite_eq_right hj] at a b
    simp [a,b]

theorem schur_ne (hu : IsUnit (border p T)) (hl : Basis p 0 T l) (hr : Basis p (-(p:ℤ)) T r)
    (h : unpack (T l).2 0 * unpack (T r).2 (-(p:ℤ)) -
      unpack (T l).2 (-(p:ℤ)) * unpack (T r).2 0 ≠ 0) :
    Function.Surjective T := by
  intro f
  obtain ⟨v,hv⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp hu).2 f
  let b (j : ℤ) := unpack f.2 j - unpack (T v).2 j
  obtain ⟨s,t,h₁,h₂⟩ := solve_scalars h (b 0) (b (-(p:ℤ)))
  refine ⟨v + (s • l + t • r),?_⟩
  rw [map_add,map_add,map_smul,map_smul]
  have H (j : ℤ) := border_at p T v j
  apply Prod.ext
  · simp only [Prod.fst_add,Prod.smul_fst,hl.1,hr.1,smul_zero,add_zero]
    apply lp.ext
    funext j
    have h' := H j
    rw [hv] at h'
    exact (congrArg Prod.fst h').symm
  apply unpack_injective
  funext j
  simp only [Prod.snd_add,Prod.smul_snd,un_add,un_sm]
  apply eq_sub_iff_add_eq'.mp
  change _ = b j
  by_cases hj : j = 0 ∨ j = -(p:ℤ)
  · rcases hj with rfl|rfl
    · exact h₁
    · exact h₂
  · have a := hl.2 j
    have b' := hr.2 j
    have h' := H j
    rw [ite_eq_right hj] at a b'
    rw [hv,ite_eq_right hj] at h'
    have e : f.2 j = (T v).2 j := congrArg Prod.snd h'
    rw [a,b']
    simp [b,unpack,e]

end HPTBW.AllOp
