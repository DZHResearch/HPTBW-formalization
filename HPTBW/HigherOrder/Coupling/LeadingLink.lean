import HPTBW.HigherOrder.Coupling.LeadingColumn
import HPTBW.HigherOrder.Coupling.GeneralCoupling
import HPTBW.HigherOrder.Operator.AllOpGap
import HPTBW.Instability.Quintic.FiveJetFactor
import HPTBW.HigherOrder.Peak.PeakLaw

/-!
# From the central column to the growth law

See `central_limit` and `growth_law`.
-/

noncomputable section
set_option maxHeartbeats 800000
namespace HPTBW.General.Leading
open Five Paper Filter Topology Set Asymptotics

theorem stat_eq {a : ℝ} (ha : 0 < a) (p n : ℕ) (hn : 2 ≤ n) :
    (physical p a).K n = stat a n := by
  have ht := tanh_pos ha
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [physical,stat,symbol,ite_eq_right (show (n:ℤ) ≠ 0 by omega),carrier_c₀_sq ha,Int.cast_natCast]
  field_simp

theorem nonresonant {a : ℝ} (ha : 0 < a) {p : ℕ} (hp : 4 ≤ p)
    (i : ℕ) (hi : 0 < i) (h : i ≠ p) : (physical p a).D i ≠ 0 := by
  have hp' : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
  obtain ⟨hx,hr⟩ := loc_spec hp' ha
  have hq : 0 < loc p a + (i:ℝ) := by positivity
  have ht := tanh_pos ha
  have hgap : modeGap a (loc p a) (-(i:ℤ)) ≠ 0 := by
    rw [Ne,AllOp.gap_zero ha hx hp' hr]
    omega
  have e : modeGap a (loc p a) (-(i:ℤ)) = -(physical p a).D i * (loc p a+i)^2 := by
    simp only [modeGap,physical,Int.cast_neg,Int.cast_natCast,sub_neg_eq_add]
    field_simp
    ring
  intro hz
  rw [e,hz,neg_zero,zero_mul] at hgap
  exact hgap rfl

theorem first {a : ℝ} (ha : 0 < a) {p : ℕ} (hp : 4 ≤ p)
    (v : Column (physical p a) a p) :
    (∀ n < p, v.R n p = 0) ∧ v.R p p = (force (physical p a) p:ℂ) :=
  v.first (nonresonant ha hp) (stat_eq ha p)

/-- Bridge to the maximum law. Only the first column is needed for
the coupling. The column here is along the actual analytic center. -/
def CenterColumn (p : ℕ) (a : ℝ) (b : ℝ → ℝ) : Prop :=
  ∃ (v : Column (physical p a) a p) (f : Two → ℂ), AnalyticAt ℂ f (0,0) ∧
  (∀ᶠ e : ℝ in 𝓝 0, f (e,0) = (b e:ℂ)) ∧ ∀ n, v.R n p = jet n f 0

theorem central_limit {a : ℝ} (ha : 0 < a) {p : ℕ} (hp : 4 ≤ p)
    {b : ℝ → ℝ} (v : CenterColumn p a b) :
    Tendsto (fun e => b e / e^p) (𝓝[≠] 0) (𝓝 (force (physical p a) p)) := by
  obtain ⟨row,entry,analytic,real,coeff⟩ := v
  obtain ⟨hz,he⟩ := first ha hp row
  let f : Two → ℂ := fun q => entry (q.1,0)
  have hf : AnalyticAt ℂ f (0,0) :=
    analytic.comp (f := fun q : Two => (q.1,0))
      (((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).prod analyticAt_const)
  have h (z : ℂ) (n : ℕ) (hn : n < p) : jet n f z = 0 :=
    (coeff n).symm.trans (hz n hn)
  have he' : tail p f (0,0) = (force (physical p a) p:ℂ) := (coeff p).symm.trans he
  have ht : Tendsto (fun e : ℝ => ((e:ℂ),(0:ℂ))) (𝓝[≠] 0) (𝓝 ((0,0):Two)) :=
    ((by simpa using Complex.continuous_ofReal.tendsto (0:ℝ) :
      Tendsto (fun e : ℝ => (e:ℂ)) (𝓝 0) (𝓝 0)).prodMk_nhds tendsto_const_nhds).mono_left
      nhdsWithin_le_nhds
  have hh := (tail_analytic p hf).continuousAt.tendsto.comp ht
  rw [he'] at hh
  have hl := Complex.continuous_re.continuousAt.tendsto.comp hh
  apply hl.congr'
  filter_upwards [real.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with e her hn
  have eq := jet_factor h ((e:ℂ),0)
  change entry (e,0) = (e:ℂ)^p * tail p f (e,0) at eq
  rw [her] at eq
  have hn' := pow_ne_zero p (Complex.ofReal_ne_zero.mpr (show e ≠ 0 from hn))
  have hh' := (div_eq_iff hn').mpr (eq.trans (mul_comm _ _))
  change (tail p f (e,0)).re = _
  rw [← hh',← Complex.ofReal_pow,← Complex.ofReal_div,Complex.ofReal_re]

theorem growth_law {p : ℕ} (hp : 4 ≤ p) {S : ℝ → ℝ → Set ℝ} {b : ℝ → ℝ → ℝ}
    {U V H : ℝ → Island.Field2} {d : ℝ → ℝ}
    (hc : ∀ a > 0, CenterColumn p a (b a))
    (hs : ∀ a > 0, Peak.Form (b a) (U a) (V a) (H a) (d a))
    (hr : ∀ a > 0, Peak.Represents (S a) (b a) (U a) (V a) (H a) (d a)) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ a > 0,
      ((fun e => sSup (S a e)) =O[𝓝[≠] (0:ℝ)] (fun e => |e|^p)) ∧
      (∀ᶠ e in 𝓝[≠] (0:ℝ), IsGreatest (S a e) (sSup (S a e))) ∧
      (a ∉ E → ∃ C > 0, Tendsto (fun e => sSup (S a e) / |e|^p) (𝓝[≠] 0) (𝓝 C)) :=
  Peak.generic hs hr (fun a ha => central_limit ha hp (hc a ha)) (finite_exceptional_depths hp)

end HPTBW.General.Leading
