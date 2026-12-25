import HPTBW.Depth.MovingFactor
import HPTBW.Certificates.Cubic.CubicSlope
import HPTBW.Instability.Quintic.ThreeBeta
import HPTBW.HigherOrder.Center.CenterParity

/-! Drift of the cubic zero for a joint analytic representative of the
actual Schur germs. No derivative, parity, or coefficient assumptions
are made about that representative. -/
noncomputable section
namespace HPTBW.AllOp
open Filter Topology Set Asymptotics Paper Degenerate
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def ThirdSlice (a : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (Y : Five.YType) (_ : Germ a Y) (l : Col 3 a (P3.loc a) Y 0)
    (r : Col 3 a (P3.loc a) Y (-3)) (z y : ℂ → ℂ),
    Center.Joint (block l 0) (block r (-3)) z y ∧ f =ᶠ[𝓝 0] betaAt l z y

def JointThird (F : Degenerate.Pair → ℝ) : Prop :=
  AnalyticAt ℝ F (0,Five.starA) ∧
    ∀ᶠ a in 𝓝 Five.starA, ThirdSlice a (fun e => F (e,a))

theorem ThirdSlice.data {a : ℝ} {f : ℝ → ℝ} (h : ThirdSlice a f)
    (ha : 0 < a) (hx : 1/2 < P3.loc a) :
    Tendsto (fun e => f e / e^3) (𝓝[≠] 0) (𝓝 (P3.b3 a)) ∧
    (∀ᶠ e in 𝓝 (0:ℝ), f (-e) = -f e) ∧
    (a = Five.starA → Tendsto (fun e => f e / e^5) (𝓝[≠] 0) (𝓝 (P3.b5 a))) := by
  obtain ⟨Y,hY,l,r,z,y,hj,he⟩ := h
  obtain ⟨hpos,hres⟩ := P3.loc_spec ha
  have h3 : 1 < ((3:ℕ):ℝ) := by norm_num
  have hr : wave a (P3.loc a) + wave a (P3.loc a + ((3:ℕ):ℝ)) = ((3:ℕ):ℝ) := by
    simpa using sub_eq_zero.mp hres
  have s := crossing ha hpos.1 h3 hr l r
  refine ⟨(three_beta ha hx hY l r s hj).congr' ?_,?_,?_⟩
  · filter_upwards [he.filter_mono nhdsWithin_le_nhds] with e h
    rw [h]; rfl
  · have hn : Tendsto (fun e : ℝ => -e) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (α:=ℝ) (x:=𝓝 0)).neg
    filter_upwards [he,hn.eventually he,beta_parity ha hpos.1 h3 hr hY l r hj] with e h h' hp
    rw [h,h',hp]
    norm_num
  · rintro rfl
    apply (five_beta hY l r s hj).congr'
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with e h
    rw [h]; rfl

attribute [local irreducible] P3.b3 P3.b5 Five.starA P3.loc

theorem critical_drift {F : Degenerate.Pair → ℝ} (h : JointThird F) :
    let a := Five.starA
    ∃ r : ℝ → ℝ, AnalyticAt ℝ r 0 ∧ r 0 = a ∧
      (∀ᶠ u in 𝓝 ((0:ℝ),a), F u = 0 ↔ u.1 = 0 ∨ u.2 = r u.1) ∧
      (∀ᶠ e in 𝓝 (0:ℝ), r (-e) = r e) ∧
      (∀ᶠ e in 𝓝[≠] (0:ℝ), r e < a) ∧
      (∃ U : Degenerate.Pair → ℝ, AnalyticAt ℝ U (0,a) ∧ U (0,a) = deriv P3.b3 a ∧
        ∀ᶠ u in 𝓝 ((0:ℝ),a), 0 < U u ∧ F u = u.1^3 * (u.2-r u.1) * U u) ∧
      (fun e => r e - (a - P3.b5 a / deriv P3.b3 a * e^2)) =O[𝓝 0] (fun e => e^4) := by
  intro a
  have hs : 0 < deriv P3.b3 Five.starA := lt_of_lt_of_le (by norm_num) P3.cubic_slope
  have hh := (h.2.and ((lt_mem_nhds Five.star_pos : Set.Ioi 0 ∈ 𝓝 Five.starA) :
    ∀ᶠ x in 𝓝 Five.starA, 0 < x)).and
    ((P3.loc_cont Five.star_pos).eventually (lt_mem_nhds Five.star_half))
  have H := hh.mono fun _ h => h.1.1.data h.1.2 h.2
  obtain ⟨G,hG,hq,hb⟩ := divide (n:=3) (b:=P3.b3) h.1 (H.mono fun _ h => h.1)
  have hd : HasDerivAt (fun x => G (0,x)) (deriv P3.b3 a) a :=
    (differentiableAt_of_deriv_ne_zero hs.ne').hasDerivAt.congr_of_eventuallyEq hb
  have hc : Tendsto (fun e : ℝ => G (e,a) / e^2) (𝓝[≠] 0) (𝓝 (P3.b5 a)) := by
    have ht : Tendsto (fun e => (e,a)) (𝓝 (0:ℝ)) (𝓝 (0,a)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    apply (H.self_of_nhds.2.2 rfl).congr'
    filter_upwards [(ht.eventually hq).filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin] with e he hn
    have hne : e ≠ 0 := hn
    rw [he]
    field_simp
  have he : ∀ᶠ u in 𝓝 ((0:ℝ),a), G (-u.1,u.2) = G u := by
    have ht : Tendsto (fun u : Degenerate.Pair => (-u.1,u.2)) (𝓝 ((0:ℝ),a)) (𝓝 (0,a)) :=
      (by simpa using (continuousAt_fst (p:=((0:ℝ),a))).tendsto.neg :
        Tendsto (fun u : Degenerate.Pair => -u.1) (𝓝 ((0:ℝ),a)) (𝓝 0)).prodMk_nhds continuousAt_snd
    have ho : ∀ᶠ u in 𝓝 ((0:ℝ),a), u.1 * F (-u.1,u.2) = -(u.1 * F u) := by
      have ha : AnalyticAt ℝ (fun u : Degenerate.Pair => u.1 * F u) (0,a) :=
        analyticAt_fst.mul h.1
      have ho := joint_even ha (by
        filter_upwards [H] with x hx
        filter_upwards [hx.2.1] with e he
        simp [he])
      filter_upwards [ho] with u h
      simpa only [neg_mul,neg_eq_iff_eq_neg] using h
    filter_upwards [ho,hq,ht.eventually hq] with u h he hn
    rcases u with ⟨e,x⟩
    change e * F (-e,x) = -(e * F (e,x)) at h
    change F (e,x) = e^3 * G (e,x) at he
    change F (-e,x) = (-e)^3 * G (-e,x) at hn
    change G (-e,x) = G (e,x)
    by_cases hz : e = 0
    · simp [hz]
    rw [he,hn] at h
    apply mul_left_cancel₀ (pow_ne_zero 4 hz)
    linear_combination -h
  obtain ⟨r,ar,r0,hu,hr,hl,hO⟩ := Degenerate.drift hG
    (hb.self_of_nhds.trans Five.star_zero) hd hs he hc Five.star_fifth
  have ht : Tendsto (fun e => (e,r e)) (𝓝 (0:ℝ)) (𝓝 (0,a)) :=
    tendsto_id.prodMk_nhds (by simpa only [r0] using ar.continuousAt.tendsto)
  obtain ⟨U,hU,hU0,hf⟩ := moving_factor hG ar r0
    ((ht.eventually hu).mono fun _ h => h.mpr rfl) hd
  refine ⟨r,ar,r0,?_,hr,hl,⟨U,hU,hU0,?_⟩,hO⟩
  swap
  ·
    have hp : 0 < U (0,a) := hU0.symm ▸ hs
    filter_upwards [hU.continuousAt.eventually (lt_mem_nhds hp),hf,hq] with u h he hh
    exact ⟨h,by rw [hh,he,mul_assoc]⟩
  filter_upwards [hu,hq] with u h h'
  rw [h',mul_eq_zero,h,pow_eq_zero_iff (by decide : 3 ≠ 0)]

end HPTBW.AllOp
