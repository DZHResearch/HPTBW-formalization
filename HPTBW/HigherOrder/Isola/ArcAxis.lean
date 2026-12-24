import HPTBW.HigherOrder.Discriminant.DiscriminantBridge

/-! A real analytic Bloch coordinate in which the two boundary levels
are exactly ±|b(e)|. The inverse argument is the real version of AnalyticSplit. -/
noncomputable section
open Filter Topology Set
namespace HPTBW.Arc
open Island
set_option maxHeartbeats 1600000

theorem root (f : ℝ × ℝ → ℝ) (z b : ℝ) (hb : b ≠ 0) (h0 : f (0,z) = 0)
    (ha : AnalyticAt ℝ f (0,z)) (hs : HasDerivAt (fun w => f (0,w)) b z) :
    ∃ r : ℝ → ℝ, AnalyticAt ℝ r 0 ∧ r 0 = z ∧
      (∀ᶠ e in 𝓝 (0:ℝ), f (e,r e) = 0) ∧
      ∀ᶠ p in 𝓝 ((0:ℝ),z), f p = 0 → p.2 = r p.1 := by
  let D := fderiv ℝ f (0,z)
  have hD : HasStrictFDerivAt f D (0,z) := ha.hasStrictFDerivAt
  let p := ContinuousLinearMap.fst ℝ ℝ ℝ
  let q := ContinuousLinearMap.snd ℝ ℝ ℝ
  let a := D (1,0)
  have hi : HasDerivAt (fun w : ℝ => ((0:ℝ),w)) (0,1) z :=
    (hasDerivAt_const z (0:ℝ)).prodMk (hasDerivAt_id z)
  have h₂ : D (0,1) = b := (hD.hasFDerivAt.comp_hasDerivAt z hi).unique hs
  have heq : D = a • p + b • q := by
    apply ContinuousLinearMap.ext
    intro x
    change D x = D (1,0) * x.1 + b * x.2
    calc
      D x = D (x.1 • ((1,0) : ℝ × ℝ) + x.2 • ((0,1) : ℝ × ℝ)) := by simp
      _ = _ := by rw [map_add, map_smul, map_smul, h₂, smul_eq_mul, smul_eq_mul,
        mul_comm x.1, mul_comm x.2]
  let A := p.prod (a • p + b • q)
  let B := p.prod (b⁻¹ • (q - a • p))
  have hl : Function.LeftInverse B A := by
    intro x
    refine Prod.ext rfl ?_
    change b⁻¹ * (a * x.1 + b * x.2 - a * x.1) = x.2
    rw [add_sub_cancel_left, inv_mul_cancel_left₀ hb]
  have hr : Function.RightInverse B A := by
    intro x
    refine Prod.ext rfl ?_
    change a * x.1 + b * (b⁻¹ * (x.2 - a * x.1)) = x.2
    rw [mul_inv_cancel_left₀ hb, add_sub_cancel]
  let L := ContinuousLinearEquiv.equivOfInverse A B hl hr
  let F : ℝ × ℝ → ℝ × ℝ := fun x => (x.1, f x)
  have hF : HasStrictFDerivAt F (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0,z) := by
    rw [heq] at hD
    exact hasStrictFDerivAt_fst.prodMk hD
  have hF0 : F (0,z) = (0,0) := Prod.ext rfl h0
  let J := hF.toOpenPartialHomeomorph F
  have hA : AnalyticAt ℝ F (0,z) := (p.analyticAt _).prod ha
  have hinv : AnalyticAt ℝ J.symm (F (0,z)) := by
    obtain ⟨s,hs'⟩ := hA
    have hd := hs'.hasFDerivAt.unique hF.hasFDerivAt
    apply (J.hasFPowerSeriesAt_symm (i := L) hF.mem_toOpenPartialHomeomorph_source hs' _).analyticAt
    exact (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) (ℝ × ℝ)).eq_symm_apply.mpr hd
  rw [hF0] at hinv
  let r := fun e : ℝ => (J.symm (e,0)).2
  have ht : AnalyticAt ℝ (fun e : ℝ => (e,(0:ℝ))) 0 := analyticAt_id.prod analyticAt_const
  have hj : AnalyticAt ℝ (fun e : ℝ => J.symm (e,0)) 0 :=
    hinv.comp (f := fun e : ℝ => (e,(0:ℝ))) ht
  have hr' : AnalyticAt ℝ r 0 := (q.analyticAt _).comp hj
  have hg : J.symm (0,0) = (0,z) := hF0 ▸ hF.localInverse_apply_image
  refine ⟨r,hr',congrArg Prod.snd hg,?_,?_⟩
  · have hright : ∀ᶠ y in 𝓝 ((0,0) : ℝ × ℝ), F (J.symm y) = y :=
      hF0 ▸ hF.eventually_right_inverse
    filter_upwards [ht.continuousAt.tendsto.eventually hright] with e he
    have h₁ : (J.symm (e,0)).1 = e := congrArg Prod.fst he
    have h₂' : f (J.symm (e,0)) = 0 := congrArg Prod.snd he
    exact (congrArg f (Prod.ext h₁.symm rfl : (e,r e) = J.symm (e,0))).trans h₂'
  · have hleft : ∀ᶠ x in 𝓝 ((0:ℝ),z), J.symm (F x) = x := hF.eventually_left_inverse
    filter_upwards [hleft] with x hx he
    rw [show F x = (x.1,0) from Prod.ext rfl he] at hx
    exact congrArg Prod.snd hx.symm

theorem analytic_sqrt {k : ℝ} (hk : 0 < k) : AnalyticAt ℝ Real.sqrt k := by
  let f : Plane → ℝ := fun x => x.2^2 - (k+x.1)
  have ha : AnalyticAt ℝ f (0,Real.sqrt k) :=
    (analyticAt_snd.pow 2).sub (analyticAt_const.add analyticAt_fst)
  have hd : HasDerivAt (fun z => f (0,z)) (2*Real.sqrt k) (Real.sqrt k) := by
    simpa [f] using (((hasDerivAt_id' (Real.sqrt k)).pow 2).sub_const k)
  obtain ⟨r,hr,h0,he,_⟩ := root f _ _ (by positivity)
    (by simp [f,Real.sq_sqrt hk.le]) ha hd
  have ht : AnalyticAt ℝ (fun x : ℝ => x-k) k := analyticAt_id.sub analyticAt_const
  have hr' : AnalyticAt ℝ r (k-k) := by rwa [sub_self]
  have hl : Tendsto (fun x : ℝ => x-k) (𝓝 k) (𝓝 0) := by simpa using ht.continuousAt.tendsto
  apply (hr'.comp (f := fun x => x-k) ht).congr
  filter_upwards [hl.eventually he,hl.eventually (hr.continuousAt.eventually
    (lt_mem_nhds (show 0 < r 0 by rw [h0]; positivity)))] with x hx hp
  have h : r (x-k)^2 = x := by
    change r (x-k)^2 - (k+(x-k)) = 0 at hx
    linarith
  exact (Real.sqrt_sq hp.le).symm.trans (congrArg Real.sqrt h)

structure Axis (b : ℝ → ℝ) (M : Field2) (L : ℝ) where
  F : Field2
  an : AnalyticAt ℝ F 0
  zero : F 0 = 0
  slope : HasDerivAt (sectionAt F 0) L 0
  pos : 0 < L
  norm : ∃ g q : Field2, ContinuousAt g 0 ∧ ContinuousAt q 0 ∧ g 0 = 0 ∧ q 0 = L ∧
    ∀ p, F p = (p.2 - b p.1 * g p)*q p
  sign : ∀ᶠ p in 𝓝 (0:Plane),
    (M p < 0 ↔ |F p| < |b p.1|) ∧ (M p = 0 ↔ |F p| = |b p.1|)

theorem axis {P R B K : Discriminant.Scalar} {m M : Field2} {b : ℝ → ℝ} {v w : ℝ}
    (s : Discriminant.Reduction P R B K m M b v w) :
    ∃ L, Nonempty (Axis b M L) := by
  obtain ⟨U,V,H,au,av,ah,hu,hv,hh,eq⟩ := s.expansion
  have hH : 0 < H 0 := by
    rw [show (0:Plane) = Discriminant.O from rfl,hh]
    exact div_pos (mul_pos (neg_pos.mpr s.sign) (sq_pos_of_ne_zero (sub_ne_zero.mpr s.split)))
      (by norm_num)
  let g : Field2 := fun p => V p/(2*H p)
  let c : Field2 := Peak.cap U V H
  have hc : c 0 = 1 := by simp [c,Peak.cap,show U 0 = 1 from hu,show V 0 = 0 from hv]
  have ag : AnalyticAt ℝ g 0 :=
    av.div (analyticAt_const.mul ah) (mul_ne_zero (by norm_num) hH.ne')
  have ac : AnalyticAt ℝ c 0 :=
    au.add ((av.pow 2).div (analyticAt_const.mul ah) (mul_ne_zero (by norm_num) hH.ne'))
  have hc0 : 0 < c 0 := hc.symm ▸ zero_lt_one
  let q : Field2 := fun p => Real.sqrt (H p/c p)
  have aq : AnalyticAt ℝ q 0 := (analytic_sqrt (div_pos hH hc0)).comp
    (f := fun p => H p/c p) (ah.div ac hc0.ne')
  let F : Field2 := fun p => (p.2 - b p.1 * g p)*q p
  have ab : AnalyticAt ℝ (fun p : Plane => b p.1) 0 := s.analytic_b.comp (f := Prod.fst) analyticAt_fst
  have af : AnalyticAt ℝ F 0 := (analyticAt_snd.sub (ab.mul ag)).mul aq
  refine ⟨q 0,⟨⟨F,af,by simp [F,s.b0],?_,Real.sqrt_pos.mpr (div_pos hH hc0),
    ⟨g,q,ag.continuousAt,aq.continuousAt,by simp [g,show V 0 = 0 from hv],rfl,fun _ => rfl⟩,?_⟩⟩⟩
  · have hq : DifferentiableAt ℝ (fun t => q (0,t)) (0:ℝ) :=
      (aq.comp (f := fun t => (0,t)) (analyticAt_const.prod analyticAt_id)).differentiableAt
    rw [show sectionAt F 0 = fun t => t*q (0,t) by ext; simp [sectionAt,F,s.b0]]
    simpa using! (hasDerivAt_id' (0:ℝ)).mul hq.hasDerivAt
  filter_upwards [eq,ah.continuousAt.eventually (lt_mem_nhds hH),
    ac.continuousAt.eventually (lt_mem_nhds hc0)] with p he hp hcp
  have hq : q p ^ 2 = H p / c p := Real.sq_sqrt (div_pos hp hcp).le
  have hd : M p = (F p ^ 2 - b p.1 ^ 2)*c p := by
    unfold F
    rw [mul_pow,hq]
    have hcp' := hcp.ne'
    have h₁ : ((p.2-b p.1*g p)^2*(H p/c p)-b p.1^2)*c p =
        (p.2-b p.1*g p)^2 * H p - b p.1^2*c p := by field_simp
    rw [h₁,← neg_neg (M p),he]
    unfold Peak.disc g c Peak.cap
    field_simp
    ring
  have hneg (x : ℝ) : x * c p < 0 ↔ x < 0 := by
    simpa using (mul_lt_mul_iff_left₀ hcp (b := x) (c := 0))
  rw [hd,hneg,sub_neg,sq_lt_sq,mul_eq_zero,
    or_iff_left hcp.ne',sub_eq_zero,sq_eq_sq_iff_abs_eq_abs]
  exact ⟨Iff.rfl,Iff.rfl⟩
end HPTBW.Arc
