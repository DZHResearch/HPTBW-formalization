import HPTBW.HigherOrder.Isola.ArcUnique

/-! Continuous frequency branches, including the coalescing real roots. -/
noncomputable section
namespace HPTBW.Arc
open Filter Topology Set Island Morse
open scoped ComplexConjugate
set_option maxHeartbeats 1200000

def Pair (a c : ℝ) (t : ℝ) (u v : ℂ) : Prop :=
  0 ≤ u.im ∧ v.im = -u.im ∧
  (0 < u.im ↔ t ∈ Ioo a c) ∧ (u = v ↔ t = a ∨ t = c) ∧
  (t ∈ Icc a c → v = conj u)

structure Chart (f : X → ℂ) (b : ℝ → ℝ) (L : ℝ) where
  M : Field2
  interval : Band b M L
  u : Plane → ℂ
  v : Plane → ℂ
  up : Tendsto u (𝓝 0) (𝓝 0)
  dn : Tendsto v (𝓝 0) (𝓝 0)
  pair : ∀ᶠ p in 𝓝 (0:Plane), ContinuousAt u p ∧ ContinuousAt v p ∧
    Pair (interval.lo p.1) (interval.hi p.1) p.2 (u p) (v p)
  all : ∀ᶠ t in 𝓝 (0:Z), f (lift t) = 0 ↔ t.1 = u t.2 ∨ t.1 = v t.2

variable {f : X → ℂ} {m : P → ℂ} {H R ψ : X → ℂ} {k : ℝ}
  {b : ℝ → ℝ} {L : ℝ}

theorem branches (s : Normal f k m H R ψ) (ha : AnalyticAt ℂ f 0) (hc : Reflects f)
    (hk : 0 < k) (I : Band b (height f m) L) :
    ∀ᶠ p in 𝓝 (0:Plane), ContinuousAt (upper f m ψ) p ∧ ContinuousAt (lower f m ψ) p ∧
      Pair (I.lo p.1) (I.hi p.1) p.2 (upper f m ψ p) (lower f m ψ p) := by
  have ht := s.branch_lim.neg
  rw [neg_zero] at ht
  have hl := ht.prodMk_nhds rp_lim
  have hu := s.branch_lim.prodMk_nhds tendsto_id
  filter_upwards [s.upper_cont,s.height_cont,hl.eventually s.inv.an.eventually_analyticAt,
    s.imaginary ha hc hk,s.amp_pos hk,I.sign,s.target_lim.eventually s.inv.right,
    hl.eventually s.inv.right,hu.eventually (s.real_inverse ha hc hk)]
    with p cu ch cn hi hp he hu hl hr
  have cv : ContinuousAt (lower f m ψ) p := by
    exact cn.continuousAt.comp (f := fun x => (-branch (height f m x),rp x))
      ((branch_cont.continuousAt.comp ch).neg.prodMk (by unfold rp; fun_prop))
  have hpos : 0 < weight f m R ψ p := sq_pos_of_pos hp
  have hiff : 0 < (upper f m ψ p).im ↔ height f m p < 0 := by
    rw [hi.1,Real.sqrt_pos,mul_pos_iff_of_pos_right hpos,neg_pos]
  have same : upper f m ψ p = lower f m ψ p ↔ height f m p = 0 := by
    change coord m R (upper f m ψ p,rp p) = branch (height f m p) at hu
    change coord m R (lower f m ψ p,rp p) = -branch (height f m p) at hl
    constructor
    · intro h
      rw [h,hl] at hu
      have hz : branch (height f m p) = 0 := by
        apply (mul_eq_zero.mp (show (2:ℂ)*branch (height f m p) = 0 by
          rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp hu)).resolve_left
        norm_num
      have hx := branch_sq (height f m p)
      rw [hz,zero_pow (by decide : 2 ≠ 0)] at hx
      exact Complex.ofReal_eq_zero.mp hx.symm
    · intro h
      simp [upper,lower,target,h]
  refine ⟨cu,cv,by rw [hi.1]; exact Real.sqrt_nonneg _,hi.2,hiff.trans he.1,same.trans he.2,?_⟩
  intro ht
  have hn : height f m p ≤ 0 := by
    rcases ht.1.eq_or_lt with h|h
    · exact (he.2.mpr (.inl h.symm)).le
    rcases ht.2.eq_or_lt with h'|h'
    · exact (he.2.mpr (.inr h')).le
    exact (he.1.mpr ⟨h,h'⟩).le
  change ψ (conj (branch (height f m p)),rp p) = conj (upper f m ψ p) at hr
  rw [show conj (branch (height f m p)) = -branch (height f m p) by
    simp [branch,Real.sqrt_eq_zero_of_nonpos hn]] at hr
  exact hr

def Simple (u : Plane → ℂ) (lo hi : ℝ → ℝ) : Prop :=
  ∀ᶠ e in 𝓝 (0:ℝ), InjOn (fun t => u (e,t)) (Icc (lo e) (hi e))

theorem simple (s : Normal f k m H R ψ) (ha : AnalyticAt ℂ f 0) (hc : Reflects f)
    (hk : 0 < k) (I : Band b (height f m) L) (hd : Center.dy (dz f) ≠ 0) :
    Simple (upper f m ψ) I.lo I.hi := by
  obtain ⟨G,hG,he,hdiag⟩ := divided ha
  have hinj := unique hG ((direction hG ha hdiag).trans_ne hd)
  let U := upper f m ψ
  let V := lower f m ψ
  let T : Plane → Four := fun p => (V p-U p,U p,rp p)
  have ht : Tendsto T (𝓝 0) (𝓝 0) := by
    have h := s.lower_lim.sub s.upper_lim
    rw [sub_zero] at h
    exact h.prodMk_nhds s.upper_coord_lim
  have hzero : ∀ᶠ p in 𝓝 (0:Plane), G (T p) = 0 ∧
      (p.2 ∈ Icc (I.lo p.1) (I.hi p.1) → V p = conj (U p)) := by
    filter_upwards [ht.eventually he, s.two_roots ha hc, s.upper_coord_lim.eventually hdiag,
      s.target_lim.eventually s.inv.right, s.upper_ne hk, rp_lim.eventually s.crit, I.sign,
      branches s ha hc hk I] with p hg hr hdiag hu hn hcrit hsign hp
    have hp' := hp.2.2
    refine ⟨?_,hp'.2.2.2.2⟩
    change (V p - U p) * G (T p) = f (V p - U p + U p,rp p) - f (U p,rp p) at hg
    rw [sub_add_cancel,show f (V p,rp p) = 0 from hr.2,show f (U p,rp p) = 0 from hr.1,
      sub_zero] at hg
    rcases mul_eq_zero.mp hg with h|h
    · have hh := hsign.2.mpr (hp'.2.2.2.1.mp (sub_eq_zero.mp h).symm)
      change (U p - m (rp p))*R (U p,rp p) = branch (height f m p) at hu
      rw [hh,branch_zero] at hu
      have hm := sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_right hn)
      change G (V p-U p,U p,rp p) = 0
      rw [h,show G (0,U p,rp p) = dz f (U p,rp p) from hdiag,hm]
      exact hcrit
    · exact h
  have hpair : Tendsto (fun q : Plane × Plane => (T q.1,T q.2)) (𝓝 0) (𝓝 0) :=
    (ht.comp (continuousAt_fst (p := (0:Plane × Plane))).tendsto).prodMk_nhds (ht.comp (continuousAt_snd (p := (0:Plane × Plane))).tendsto)
  have hb := (hpair.eventually hinj).and
    (((continuousAt_fst (p := (0:Plane × Plane))).eventually hzero).and
     ((continuousAt_snd (p := (0:Plane × Plane))).eventually hzero))
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp hb
  filter_upwards [I.left.eventually (lt_mem_nhds (neg_neg_of_pos hδ)),
    I.right.eventually (gt_mem_nhds hδ),Metric.ball_mem_nhds (0:ℝ) hδ] with e h₁ h₂ he
  rw [Metric.mem_ball,dist_zero_right] at he
  have hpt (t : ℝ) (h : t ∈ Icc (I.lo e) (I.hi e)) : ‖(e,t)‖ < δ := by
    rw [Prod.norm_def,Real.norm_eq_abs t]
    exact max_lt he (abs_lt.mpr ⟨h₁.trans_le h.1,h.2.trans_lt h₂⟩)
  intro t ht t' ht' h
  have hh : ((e,t),(e,t')) ∈ Metric.ball (0:Plane × Plane) δ := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
    exact max_lt (hpt t ht) (hpt t' ht')
  obtain ⟨hu,⟨h₁,hv⟩,h₂,hv'⟩ := hb hh
  change U (e,t) = U (e,t') at h
  have he : V (e,t) - U (e,t) = V (e,t') - U (e,t') := by
    rw [show V (e,t) = conj (U (e,t)) from hv ht,
        show V (e,t') = conj (U (e,t')) from hv' ht',h]
  exact Complex.ofReal_injective (hu he h rfl (h₁.trans h₂.symm))

theorem chart {A D C : Center.Entry} {a d v w : ℝ}
    (s : Center.Centered A D C a d v w) (hv : 0 < v+w) :
    ∃ L, 0 < L ∧ ∃ j : Chart (Center.det A D C) (Center.beta C) L,
      Simple j.u j.interval.lo j.interval.hi := by
  obtain ⟨m,H,R,ψ,h⟩ := s.toCrossing.normal
  have r := s.reduction h
  obtain ⟨L,⟨axis⟩⟩ := Arc.axis r
  obtain ⟨i⟩ := axis.band r.analytic_b r.b0
  have ha := s.toCrossing.analytic_det
  exact ⟨L,axis.pos,⟨_,i,_,_,h.upper_lim,h.lower_lim,
    branches h ha s.reflects (neg_pos.mpr s.sign) i,h.exhaust ha s.reflects⟩,
    simple h ha s.reflects (neg_pos.mpr s.sign) i (mixed s.toCrossing hv)⟩
end HPTBW.Arc
