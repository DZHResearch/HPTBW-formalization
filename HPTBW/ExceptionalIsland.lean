import HPTBW.HigherOrder.Growth.EvenOrder
import HPTBW.HigherOrder.Center.CenterParity
import HPTBW.HigherOrder.Isola.ArcMeasured

/-! At *every* exceptional depth the whole local island gains at least
two powers. Nonvanishing of the new signed coefficient is a distinct
condition. The coefficient is read from the same columns as the spectrum. -/
noncomputable section
namespace HPTBW.AllOp
open Filter Topology Paper
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

def OrderLaw (p n : ℕ) (a x B : ℝ) : Prop :=
  Arc.Measured a x n B (halfWidth p a x B) ∧
  (0 < scale a * (|B| * coefficient p a x) ↔ B ≠ 0) ∧
  ∀ S, Physical.Stokes a S → GrowthLaw a x S n (scale a * (|B| * coefficient p a x))

theorem exceptional_isola {p : ℕ} {a : ℝ} (hp : 4 ≤ p) (he : a ∈ exceptional p) :
    let x := General.loc p a
    Resonance p a x ∧ (∃ S, Physical.Stokes a S) ∧
    ∃ (Y : Five.YType) (_ : Germ a Y) (l : Col p a x Y 0) (r : Col p a x Y (-(p:ℤ)))
      (z y : ℂ → ℂ) (g : ℝ → ℝ),
      Center.Joint (block l 0) (block r (-(p:ℤ))) z y ∧
      AnalyticAt ℝ g 0 ∧ (∀ e, g (-e) = g e) ∧
      (∀ᶠ e in 𝓝 (0:ℝ), betaAt l z y e = e^(p+2) * g e) ∧
      OrderLaw p (p+2) a x (g 0) ∧
      (g 0 = 0 → ∃ B, OrderLaw p (p+4) a x B) ∧
      ((∀ S, Physical.Stokes a S → ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ R in 𝓝[>] (0:ℝ),
         ∀ᶠ e in 𝓝 (0:ℝ), IsGreatest (localGrowth a x S δ R e) 0) ∨
       ∃ (k : ℕ) (B : ℝ), B ≠ 0 ∧ OrderLaw p (p+2+2*k) a x B) := by
  intro x
  obtain ⟨ha,hzero⟩ := he
  have hp' : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
  obtain ⟨hx,hr⟩ := General.loc_spec hp' ha
  obtain ⟨hs,Y,hY,l,r,h⟩ := physical_reduction ha hp'
  have s := crossing ha hx hp' hr l r
  obtain ⟨z,y,hj,G,hG,hM⟩ := s.attained
    (block_real ha hx hY l l (.inl rfl) (.inl rfl))
    (block_real ha hx hY r r (.inr rfl) (.inr rfl))
    (block_real ha hx hY l r (.inl rfl) (.inr rfl))
  have hB : AnalyticAt ℝ (betaAt l z y) 0 :=
    (Complex.reCLM.analyticAt _).comp
      ((hj.analytic_shift s.hC).restrictScalars.comp_of_eq
        (f:=fun e : ℝ => ((0:ℂ),(e:ℂ),(0:ℂ)))
        (analyticAt_const.prod ((Complex.ofRealCLM.analyticAt _).prod analyticAt_const))
        (by simp))
  have hl := beta_limit ha hp hY l r hj
  rw [hzero] at hl
  have hpar := beta_parity ha hx hp' hr hY l r hj
  obtain ⟨g,hg,hge,hq,ht⟩ := Degenerate.two_more hB hl hpar
  have ho (n : ℕ) (B : ℝ)
      (hlim : Tendsto (fun e => betaAt l z y e / e^n) (𝓝[≠] 0) (𝓝 B)) :
      OrderLaw p n a x B := by
    have hc : 0 < coefficient p a x :=
      Real.sqrt_pos.mpr (one_div_pos.mpr (neg_pos.mpr s.sign))
    refine ⟨Arc.measured_of_limit ha hx hY (l:=l) (r:=r) h s
      (slope_sum ha hx hp') hj hlim,?_,law_of_limit ha hY hG hM ?_ hlim⟩
    · rw [mul_pos_iff_of_pos_left (scale_pos ha),mul_pos_iff_of_pos_right hc,abs_pos]
    intro S hS
    filter_upwards [h S hS,scalar_iff ha hx hY l r] with u hu h'
    exact ⟨hu.1,h'.trans hu.2.1⟩
  refine ⟨physical_collision hp' ha,hs,Y,hY,l,r,z,y,g,hj,hg,hge,hq,ho _ _ ht,?_,?_⟩
  swap
  · by_cases hz : ∀ᶠ e in 𝓝 (0:ℝ), g e = 0
    · left
      intro S hS
      have hw : PhysicalWindow a x S (scalar l r) Y := by
        filter_upwards [h S hS,scalar_iff ha hx hY l r] with u hu hu'
        exact ⟨hu.1,hu'.trans hu.2.1⟩
      filter_upwards [physical_peak hM ha hY hS hw] with δ hδ
      filter_upwards [hδ] with R hR
      filter_upwards [hR,hq,hz] with e he hu heq
      change IsGreatest _ (a*S.c e*(|betaAt l z y e| * G e)) at he
      simpa only [hu,heq,mul_zero,abs_zero,zero_mul] using he
    right
    obtain ⟨k,f,hf,h0,heq⟩ := Degenerate.even_order hg hge hz
    refine ⟨k,f 0,h0,ho _ _ ?_⟩
    apply (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [hq.filter_mono nhdsWithin_le_nhds,heq.filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin] with e hu hv hn
    have hne : e ≠ 0 := hn
    rw [hu,hv,pow_add e (p+2),← mul_assoc]
    field_simp
  intro hz
  rw [hz] at ht
  have hp2 : ∀ᶠ e in 𝓝 (0:ℝ), betaAt l z y (-e) = (-1:ℝ)^(p+2) * betaAt l z y e := by
    simpa [pow_add] using hpar
  obtain ⟨g',_,_,_,ht'⟩ := Degenerate.two_more hB ht hp2
  exact ⟨_,ho _ _ ht'⟩

end HPTBW.AllOp
