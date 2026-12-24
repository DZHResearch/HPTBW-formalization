import HPTBW.HigherOrder.Resonance.GeneralDivision
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! A nonzero analytic germ cannot vanish along a flat path off the axes.
The quotient is jointly analytic. All estimates are for a fixed germ. -/
noncomputable section
open Set Filter Topology
namespace HPTBW.General

private abbrev Plane := ℝ × ℝ

private theorem nonzero_line {F : Plane → ℝ} (hF : AnalyticAt ℝ F (0,0))
    (hne : ¬∀ᶠ x in 𝓝 ((0,0):Plane), F x = 0) :
    ∃ y : Plane, AnalyticAt ℝ (fun t : ℝ => F (t • y)) 0 ∧
      ¬∀ᶠ t in 𝓝 (0:ℝ), F (t • y) = 0 := by
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hF.eventually_analyticAt
  obtain ⟨y,hy,hny⟩ := ((show ∃ᶠ x in 𝓝 ((0,0):Plane), F x ≠ 0 by
    exact fun h => hne (h.mono fun _ hx => not_not.mp hx)).and_eventually (Metric.ball_mem_nhds _ hε)).exists
  have hA : AnalyticOnNhd ℝ (fun t : ℝ => F (t • y)) (Icc 0 1) := by
    intro t ht
    have hty : t • y ∈ Metric.ball ((0,0):Plane) ε := by
      change t • y ∈ Metric.ball (0:Plane) ε
      change y ∈ Metric.ball (0:Plane) ε at hny
      rw [Metric.mem_ball,dist_zero_right] at hny ⊢
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg y) ht.2).trans_lt hny
    have hh : AnalyticAt ℝ F (t • y) := hb hty
    exact hh.comp (f := fun s : ℝ => s • y) (analyticAt_id.smul analyticAt_const)
  refine ⟨y,hA _ (left_mem_Icc.mpr zero_le_one),fun h => hy ?_⟩
  have hi := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Icc
    (left_mem_Icc.mpr zero_le_one) h (right_mem_Icc.mpr zero_le_one)
  simpa using hi

/-- Convergent removal of all common powers of the first variable. -/
theorem factor_first {F : ℝ × ℝ → ℝ} (hF : AnalyticAt ℝ F (0,0))
    (hne : ¬∀ᶠ x in 𝓝 ((0,0):ℝ × ℝ), F x = 0) :
    ∃ (n : ℕ) (G : ℝ × ℝ → ℝ), AnalyticAt ℝ G (0,0) ∧
      (∀ᶠ x in 𝓝 ((0,0):ℝ × ℝ), F x = x.1^n * G x) ∧
      ¬∀ᶠ w in 𝓝 (0:ℝ), G (0,w) = 0 := by
  by_contra ha
  have hd (n : ℕ) : ∃ G : Plane → ℝ, AnalyticAt ℝ G (0,0) ∧
      ∀ᶠ x in 𝓝 ((0,0):Plane), F x = x.1^n * G x := by
    induction n with
    | zero => exact ⟨F,hF,by simp⟩
    | succ n ih =>
      obtain ⟨G,hG,hFG⟩ := ih
      have hz : ∀ᶠ w in 𝓝 (0:ℝ), G (0,w) = 0 :=
        Classical.byContradiction fun h => ha ⟨n,G,hG,hFG,h⟩
      obtain ⟨H,hH,h⟩ := local_quotient hG
      refine ⟨H,hH,?_⟩
      filter_upwards [hFG,h,(continuousAt_snd (p := ((0,0):Plane))).tendsto.eventually hz]
        with x hx he hw
      rw [hw,sub_zero,smul_eq_mul] at he
      rw [hx,← he,pow_succ,mul_assoc]
  obtain ⟨y,hy,hn⟩ := nonzero_line hF hne
  obtain ⟨n,g,hg,hg0,he⟩ := hy.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  obtain ⟨G,hG,hFG⟩ := hd (n+1)
  have ht : Tendsto (fun t : ℝ => t • y) (𝓝 0) (𝓝 ((0,0):Plane)) := by
    change Tendsto _ _ (𝓝 (0:Plane))
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).smul (tendsto_const_nhds (x := y))
  have hz : g =ᶠ[𝓝[≠] 0] fun t : ℝ => t * y.1^(n+1) * G (t • y) := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,
      (ht.eventually hFG).filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with t h1 h2 hnz
    apply mul_left_cancel₀ (pow_ne_zero n (show t ≠ 0 from hnz))
    simp only [sub_zero,smul_eq_mul] at h1
    rw [← h1,h2,Prod.smul_fst,smul_eq_mul,mul_pow,pow_succ t]
    ring
  have hr := ((tendsto_id (α := ℝ) (x := 𝓝 0)).mul
    (tendsto_const_nhds (x := y.1^(n+1)))).mul (hG.continuousAt.tendsto.comp ht)
  apply hg0
  simpa using tendsto_nhds_unique (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hr.mono_left nhdsWithin_le_nhds).congr' hz.symm)

/-- Flatness in the first variable separates the two analytic orders. -/
theorem off_flat_path {F : ℝ × ℝ → ℝ} (hF : AnalyticAt ℝ F (0,0))
    (hne : ¬∀ᶠ x in 𝓝 ((0,0):ℝ × ℝ), F x = 0)
    {α : Type*} {l : Filter α} {r w : α → ℝ}
    (hr : Tendsto r l (𝓝 0)) (hw : Tendsto w l (𝓝 0))
    (hr0 : ∀ᶠ a in l, r a ≠ 0) (hw0 : ∀ᶠ a in l, w a ≠ 0)
    (hflat : ∀ k : ℕ, Tendsto (fun a => r a / w a ^ k) l (𝓝 0)) :
    ∀ᶠ a in l, F (r a,w a) ≠ 0 := by
  obtain ⟨n,G,hG,hFG,hneG⟩ := factor_first hF hne
  obtain ⟨H,hH,h⟩ := local_quotient hG
  have hs : AnalyticAt ℝ (fun t : ℝ => G (0,t)) 0 :=
    hG.comp (f := fun t => (0,t)) (analyticAt_const.prod analyticAt_id)
  obtain ⟨m,g,hg,hg0,he⟩ := hs.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hneG
  have hp := hr.prodMk_nhds hw
  have hl : Tendsto (fun a => g (w a) + r a / w a ^ m * H (r a,w a)) l (𝓝 (g 0)) := by
    simpa using (hg.continuousAt.tendsto.comp hw).add
      ((hflat m).mul (hH.continuousAt.tendsto.comp hp))
  filter_upwards [hr0,hw0,hp.eventually hFG,hp.eventually h,hw.eventually he,hl.eventually_ne hg0]
    with a h1 h2 h3 h4 h5 h6
  rw [h3]
  apply mul_ne_zero (pow_ne_zero _ h1)
  intro hz
  apply h6
  simp only [sub_zero,smul_eq_mul] at h5
  simp only [hz,h5,smul_eq_mul] at h4
  field_simp
  linarith

end HPTBW.General
