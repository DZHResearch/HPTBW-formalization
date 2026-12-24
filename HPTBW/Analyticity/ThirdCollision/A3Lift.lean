import HPTBW.HigherOrder.Operator.AllOpPhysical
import HPTBW.HigherOrder.Operator.SchurSlope

/-! Retain the normalized analytic vector through the full pencil. -/
noncomputable section
namespace HPTBW.A3
open Paper Filter Topology AllOp
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {a x : ℝ} {Y : Five.YType}

def mix (l : Col 3 a x Y 0) (r : Col 3 a x Y (-3)) (u : Point) (g : ℂ) :=
  g • vector l u + vector r u

def packed (a : ℝ) (Y : Five.YType) (e : ℂ) (v : W × W) : W × W :=
  (v.1, ((c₀ a:ℂ) * Five.C Y e) • v.2)

def coeffs (v : W × W) : Paper.Vector := fun j => (unpack v.1 j,unpack v.2 j)

theorem reconstruct (ha : 0 < a) (hx : 0 < x) (hr : wave a x + wave a (x+3) = 3)
    (hY : Germ a Y) :
    ∃ l : Col 3 a x Y 0, ∃ r : Col 3 a x Y (-3),
      ∀ᶠ u : RealPt in 𝓝 0, ∀ g : ℂ,
        let w := (u.2.2,(u.1:ℂ),(u.2.1:ℂ))
        g * block l 0 w + block l (-3) w = 0 →
        g * block l (-3) w + block r (-3) w = 0 →
        let v := coeffs (packed a Y u.1 (mix l r (embed u) g))
        (v (-3)).1 = 1 ∧ (v 0).1 = g ∧
        linearized a (stokes a Y) u.1 (-(x+u.2.1)) v = lam a x Y (embed u) • v := by
  have hp : 1 < ((3:ℕ):ℝ) := by norm_num
  obtain ⟨F⟩ := pencil_exists ha hx hp (by simpa using hr) hY
  obtain ⟨l,hl⟩ := column F 0 (.inl rfl)
  obtain ⟨r,hr'⟩ := column F (-3) (.inr rfl)
  refine ⟨l,r,?_⟩
  have hc : ContinuousAt (Five.C Y) 0 :=
    continuousAt_const.add (continuousAt_id.mul hY.1.continuousAt.fst)
  have he : Tendsto (fun u : RealPt => u.1) (𝓝 0) (𝓝 0) := continuousAt_fst
  have hcoe : Tendsto (fun u : RealPt => (u.1:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using! (Complex.continuous_ofReal.tendsto (0:ℝ)).comp he
  filter_upwards [F.eqn,embed_lim.eventually hl,embed_lim.eventually hr',
    he.eventually hY.2.2.2,hcoe.eventually (hc.eventually_ne (show Five.C Y 0 ≠ 0 by simp [Five.C])),
    symmetry ha hx hY l r (.inl rfl) (.inr rfl),regular_q ha hx 3] with u hF hL hR hy hc hsym hq
  intro g w h₁ h₂ v
  have row (j : ℤ) (hj : j = 0 ∨ j = -3)
      (h : g * reduced l j (embed u) + reduced r j (embed u) = 0) :
      g * unpack (F.T (embed u) (vector l (embed u))).2 j +
        unpack (F.T (embed u) (vector r (embed u))).2 j = 0 := by
    have hn : Q x u j ≠ 0 := fun e => (hq j e).2 hj
    rw [reduced_eq,reduced_eq,hL.2,hR.2,← mul_div_assoc,← add_div] at h
    exact (div_eq_zero_iff.mp h).resolve_right hn
  have ht : F.T (embed u) (mix l r (embed u) g) = 0 := by
    rw [mix,map_add,map_smul]
    apply Prod.ext
    · simp [hL.1.1,hR.1.1]
    apply unpack_injective
    funext j
    simp only [Prod.snd_add,Prod.smul_snd,un_add,un_sm,Prod.snd_zero,
      show unpack (0:W) j = 0 by simp [unpack]]
    by_cases hj : j = 0 ∨ j = -3
    · apply row j hj
      rcases hj with rfl|rfl
      · rw [← hsym]; exact h₁
      · exact h₂
    · have hl' := hL.1.2 j
      have hr'' := hR.1.2 j
      norm_num only [Nat.cast_ofNat] at hl' hr''
      rw [ite_eq_right hj] at hl' hr''
      simp [hl',hr'']
  have h (j : ℤ) (hj : j = 0 ∨ j = -3) :
      (v j).1 = g * (if j = 0 then 1 else 0) + (if j = -3 then 1 else 0) := by
    have hl' := hL.1.2 j
    have hr'' := hR.1.2 j
    norm_num only [Nat.cast_ofNat] at hl' hr''
    rw [ite_eq_left hj] at hl' hr''
    simp only [v,coeffs,packed,mix,Prod.fst_add,Prod.smul_fst,un_add,un_sm,hl',hr'']
  refine ⟨by simpa using h (-3) (.inr rfl),by simpa using h 0 (.inl rfl),?_⟩
  have hv : v = lift (speedN a Y (embed u)) (mix l r (embed u) g) := by
    funext j
    simp [v,coeffs,packed,lift,un_sm,speedN,embed]
  rw [hv,← sub_eq_zero]
  funext j
  have hi := identify ha hy hc hF (mix l r (embed u) g) j
  rw [ht] at hi
  simpa [lift,unpack] using! hi

theorem analytic_mix (hY : Germ a Y) (l : Col 3 a x Y 0) (r : Col 3 a x Y (-3))
    {p : ℂ → Point} {g : ℂ → ℂ} (hp : AnalyticAt ℂ p 0) (hp0 : p 0 = 0)
    (hg : AnalyticAt ℂ g 0) :
    AnalyticAt ℂ (fun e => packed a Y e (mix l r (p e) (g e))) 0 ∧
    AnalyticAt ℂ (fun e => lam a x Y (p e)) 0 := by
  have hc : AnalyticAt ℂ (Five.C Y) 0 :=
    analyticAt_const.add (analyticAt_id.mul (analyticAt_fst.comp hY.1))
  have hv : AnalyticAt ℂ (fun e => mix l r (p e) (g e)) 0 :=
    (hg.smul ((l.ah.prod l.ar).comp_of_eq hp hp0)).add ((r.ah.prod r.ar).comp_of_eq hp hp0)
  have hf : AnalyticAt ℂ (AllOp.freq a x) 0 :=
    analyticAt_const.add (analyticAt_snd.comp analyticAt_snd)
  have hl : AnalyticAt ℂ (lam a x Y) 0 :=
    (analyticAt_const.mul (hc.comp_of_eq (f := fun u : Point => u.1) analyticAt_fst rfl)).mul hf
  exact ⟨(analyticAt_fst.comp hv).prod ((analyticAt_const.mul hc).smul
    (analyticAt_snd.comp hv)),hl.comp_of_eq hp hp0⟩

end HPTBW.A3
