import HPTBW.HigherOrder.Coupling.GeneralAdmissible
import HPTBW.HigherOrder.Coupling.GeneralLine
import HPTBW.HigherOrder.Coupling.SliceLimit
import HPTBW.HigherOrder.Coupling.SliceGerm

/-! For every integer p ≥ 4, the explicit highest-harmonic recurrence
has only finitely many exceptional positive depths. This module uses the
actual resonance equation, not hypotheses about endpoint asymptotics.
Identification with a Schur coefficient is a separate operator question. -/
noncomputable section
namespace HPTBW.General.Leading
open Filter Topology Set Real

theorem line_nonzero {p : ℕ} (hp : 4 ≤ p) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), force (data p (line p t)) p ≠ 0 :=
  slice_nonzero hp (onLine p) (K_limit p) (L_limit hp) (D_limit hp)

theorem small_analytic (a : ℝ) : AnalyticAt ℝ small a :=
  (analyticAt_const.mul analyticAt_id).rexp'

private theorem analytic_param {x : ℝ → ℝ} {a : ℝ} (h : AnalyticAt ℝ x a) :
    AnalyticAt ℝ (fun b => ((small b,small (b*x b)),x b)) a :=
  ((small_analytic a).prod ((small_analytic _).comp
    (f := fun b => b*x b) (analyticAt_id.mul h))).prod h

theorem point_analytic {p : ℕ} (hp : 4 ≤ p) {a : ℝ} (ha : 0 < a) :
    AnalyticAt ℝ (point p) a :=
  analytic_param (loc_analytic (by exact_mod_cast (show 1 < p by omega)) ha)

private theorem shallow_num {p : ℕ} (hp : 4 ≤ p) {N : Params → ℝ}
    (hN : ∀ x, AnalyticAt ℝ N x) : Shallow (fun a => N (point p a)) := by
  obtain ⟨x,hx,_,he⟩ := loc_shallow (p := p) (by exact_mod_cast (show 1 < p by omega))
  refine ⟨0,fun b => N ((small b,small (b*x b)),x b),
    (hN _).comp (f := fun b => ((small b,small (b*x b)),x b)) (analytic_param hx),?_⟩
  filter_upwards [he] with a h
  simp only [h,point,pow_zero,one_mul]

theorem coupling_analytic {p : ℕ} (hp : 4 ≤ p) :
    AnalyticOnNhd ℝ (coupling p) (Ioi 0) := by
  obtain ⟨N,D,hN,hD,hd,he⟩ := (admissible hp).force_regular
  intro a ha
  have h := point_analytic hp ha
  refine (((hN _).comp (f := point p) h).div ((hD _).comp (f := point p) h)
    (hd _ (Or.inr ⟨a,ha,rfl⟩))).congr ?_
  filter_upwards [lt_mem_nhds (show 0 < a from ha)] with b hb
  exact (he _ (hd _ (Or.inr ⟨b,hb,rfl⟩))).symm

theorem finite_coupling {p : ℕ} (hp : 4 ≤ p) :
    {a | 0 < a ∧ coupling p a = 0}.Finite := by
  obtain ⟨N,D,hN,hD,hd,he⟩ := (admissible hp).force_regular
  let B := fun u : ℝ × ℝ => N (u,X p u)
  have hb : AnalyticAt ℝ B (0,0) :=
    (hN _).comp (f := fun u => (u,X p u)) (analyticAt_id.prod (X_analytic hp))
  have hs := slice_germ hp hN hD (hd _ (Or.inl rfl)) he (line_nonzero hp)
  have ha : AnalyticOnNhd ℝ (fun a => N (point p a)) (Ioi 0) :=
    fun _ h => (hN _).comp (f := point p) (point_analytic hp h)
  have heq : ∀ᶠ a in atTop, N (point p a) = B (small a,small (a * loc p a)) := by
    filter_upwards [X_phys hp] with a h
    unfold B point
    rw [← h]
  refine (finite_exceptional hp ha (shallow_num hp hN) hb hs heq).subset ?_
  rintro a ⟨ha',hz⟩
  have hd' := hd _ (Or.inr ⟨a,ha',rfl⟩)
  exact ⟨ha',(div_eq_zero_iff.mp ((he _ hd').symm.trans hz)).resolve_right hd'⟩

theorem all_gaps :
    ∃ E : Set ℝ, E.Countable ∧ ∀ a > 0, a ∉ E → ∀ p ≥ 4, coupling p a ≠ 0 := by
  refine ⟨⋃ p : ℕ, {a | 4 ≤ p ∧ 0 < a ∧ coupling p a = 0}, countable_iUnion fun p => ?_, ?_⟩
  · by_cases hp : 4 ≤ p
    · exact (finite_coupling hp).countable.mono fun _ h => h.2
    · simp [hp]
  · exact fun a ha h p hp hz => h (mem_iUnion.mpr ⟨p,hp,ha,hz⟩)

/-- Direct physical expression in (5) and (6), without E and Z. -/
def physical (p : ℕ) (a : ℝ) : Inputs where
  K n := tanh (a*n)/((n:ℝ)*tanh a)
  L i := 1 - (loc p a + wave a (loc p a))/(loc p a+i)
  D i := tanh (a*(loc p a+i))/(tanh a*(loc p a+i)) -
      (1 - (loc p a + wave a (loc p a))/(loc p a+i))^2

theorem physical_eq {p : ℕ} (hp : 4 ≤ p) {a : ℝ} (ha : 0 < a) :
    data p (point p a) = physical p a := by
  have hK := funext (K_point p a)
  have hL := funext (L_point hp ha)
  have hD := funext (D_point hp ha)
  change Inputs.mk (data p (point p a)).K (data p (point p a)).L
    (data p (point p a)).D = _
  rw [hK,hL,hD]
  rfl

theorem finite_exceptional_depths {p : ℕ} (hp : 4 ≤ p) :
    {a | 0 < a ∧ force (physical p a) p = 0}.Finite := by
  refine (finite_coupling hp).subset ?_
  rintro a ⟨ha,h⟩
  exact ⟨ha,by rw [coupling,physical_eq hp ha]; exact h⟩

end HPTBW.General.Leading
