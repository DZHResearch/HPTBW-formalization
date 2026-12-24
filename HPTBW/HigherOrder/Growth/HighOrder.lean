import HPTBW.HigherOrder.Growth.IslandLaw
import HPTBW.HigherOrder.Peak.PhysicalRate

/-!
# Order of peak growth at fixed mode gap

The coefficient in `GrowthLaw` can vanish. Membership in `exceptional`
distinguishes a vanishing leading coefficient from a positive one.
-/

/-! A local maximum over the full periodic Bloch point spectrum.
For each fixed gap the leading coefficient vanishes at only finitely
many positive depths. No uniformity in the gap or depth is required. -/
noncomputable section
namespace HPTBW.AllOp
open Filter Topology Set Paper Asymptotics
variable {p n : ℕ} {a x b : ℝ}

def GrowthLaw (a x : ℝ) (S : Physical.Family) (n : ℕ) (C : ℝ) : Prop :=
  ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
    (∀ᶠ e in 𝓝 (0:ℝ), IsGreatest (localGrowth a x S δ r e) (maximumGrowth a x S δ r e)) ∧
    Tendsto (fun e => maximumGrowth a x S δ r e / |e|^n) (𝓝[≠] 0) (𝓝 C) ∧
    maximumGrowth a x S δ r =O[𝓝[≠] (0:ℝ)] (fun e => |e|^n) ∧
    (0 < C → ∀ᶠ e in 𝓝[≠] (0:ℝ), 0 < maximumGrowth a x S δ r e)

theorem law_of_limit {Y : Five.YType} {l : Col p a x Y 0} {r : Col p a x Y (-(p:ℤ))}
    {z y : ℂ → ℂ} {G : ℝ → ℝ}
    (ha : 0 < a) (hY : Germ a Y) (hG : Tendsto G (𝓝 0) (𝓝 (coefficient p a x)))
    (hM : Center.Attains (scalar l r) (fun e => |betaAt l z y e| * G e))
    (he : ∀ S, Physical.Stokes a S → PhysicalWindow a x S (scalar l r) Y)
    (hb : Tendsto (fun e => betaAt l z y e / e^n) (𝓝[≠] 0) (𝓝 b)) :
    ∀ S, Physical.Stokes a S → GrowthLaw a x S n (scale a * (|b| * coefficient p a x)) := by
  intro S hS
  filter_upwards [physical_peak hM ha hY hS (he S hS)] with δ hd
  filter_upwards [hd] with R h
  obtain ⟨hm,ht,ho⟩ := physical_rate hb hG hS h
  refine ⟨hm,ht,ho,fun hc => ?_⟩
  filter_upwards [ht.eventually (lt_mem_nhds hc)] with e hu
  exact (div_pos_iff.mp hu).elim And.left (fun q => False.elim
    ((not_lt_of_ge (pow_nonneg (abs_nonneg e) n)) q.2))

def exceptional (p : ℕ) := {a | 0 < a ∧ General.force (General.Leading.physical p a) p = 0}

def rate (p : ℕ) (a : ℝ) :=
  scale a * (|General.force (General.Leading.physical p a) p| * coefficient p a (General.loc p a))

theorem all_depths (hp : 4 ≤ p) (ha : 0 < a) :
    (∃ S, Physical.Stokes a S) ∧ 0 ≤ rate p a ∧ (0 < rate p a ↔ a ∉ exceptional p) ∧
    ∀ S, Physical.Stokes a S → GrowthLaw a (General.loc p a) S p (rate p a) := by
  obtain ⟨hs,hc,Y,hY,l,r,z,y,G,hj,hG,hM,he⟩ := island ha hp
  have ht := beta_limit ha hp hY l r hj
  refine ⟨hs,mul_nonneg (scale_pos ha).le (mul_nonneg (abs_nonneg _) hc.le),?_,
    law_of_limit ha hY hG hM he ht⟩
  simp only [rate,mul_pos_iff_of_pos_left (scale_pos ha),mul_pos_iff_of_pos_right hc,
    abs_pos,exceptional,Set.mem_ofPred_eq,ha,true_and,ne_eq]

theorem general_order (hp : 4 ≤ p) :
    (exceptional p).Finite ∧ ∀ a, 0 < a →
      (∃ S, Physical.Stokes a S) ∧ 0 ≤ rate p a ∧ (0 < rate p a ↔ a ∉ exceptional p) ∧
      ∀ S, Physical.Stokes a S → GrowthLaw a (General.loc p a) S p (rate p a) :=
  ⟨General.Leading.finite_exceptional_depths hp, fun _ ha => all_depths hp ha⟩

/-- The integer labels in the half-open zone differ by p, with the two
signs of the original dispersion and genuine periodic physical modes. -/
def Resonance (p : ℕ) (a x : ℝ) : Prop :=
  let μ := zoneMu (-x)
  let lam₀ := Paper.freq a x
  Zone μ ∧ lam₀ ≠ 0 ∧ frequency a x (c₀ a) 0 = lam₀ ∧
  ∃ n m : ℤ, m - n = p ∧
    lam₀ = -Complex.I * Ω a 1 (n+μ) ∧ lam₀ = -Complex.I * Ω a (-1) (m+μ) ∧
    Physical.Mode a μ lam₀ n ∧ Physical.Mode a μ lam₀ m

theorem physical_collision (hp : 1 < (p:ℝ)) (ha : 0 < a) :
    Resonance p a (General.loc p a) := by
  let x := General.loc p a
  let m : ℤ := ⌊-x+1/2⌋
  let n : ℤ := m-p
  obtain ⟨hx,hr⟩ := General.loc_spec hp ha
  change wave a x + wave a (x+p) = p at hr
  have hz := Paper.freq_ne ha hx
  have hn : Paper.freq a x = -Complex.I * Ω a 1 (n+zoneMu (-x)) := by
    unfold Paper.freq Ω
    rw [show (n:ℝ)+zoneMu (-x) = -(x+p) by
          change ((m-(p:ℤ):ℤ):ℝ)+(-x-m) = _
          push_cast
          ring,
        omega_neg ha (show 0 < x + p from add_pos hx (zero_lt_one.trans hp)),
        show wave a (x+p) = p-wave a x by linarith]
    unfold scale
    push_cast
    ring
  have hm : Paper.freq a x = -Complex.I * Ω a (-1) (m+zoneMu (-x)) := by
    unfold Paper.freq Ω
    rw [show (m:ℝ)+zoneMu (-x) = -x by change (m:ℝ)+(-x-m) = _; ring,omega_neg ha hx]
    unfold scale
    push_cast
    ring
  exact ⟨in_zone _,hz,by simp [frequency,Paper.freq,scale,mul_assoc],n,m,
    by unfold n; omega,hn,hm,Physical.mode_exists ha (by norm_num) n hz hn,
    Physical.mode_exists ha (by norm_num) m hz hm⟩

theorem simultaneous :
    ∃ E : Set ℝ, E.Countable ∧ ∀ a > 0, a ∉ E → ∀ p ≥ 4,
      Resonance p a (General.loc p a) ∧ (∃ S, Physical.Stokes a S) ∧
      0 < rate p a ∧ ∀ S, Physical.Stokes a S → GrowthLaw a (General.loc p a) S p (rate p a) := by
  obtain ⟨E,hE,h⟩ := General.Leading.all_gaps
  refine ⟨E,hE,fun a ha he p hp => ?_⟩
  obtain ⟨hs,_,hpos,hl⟩ := all_depths hp ha
  refine ⟨physical_collision (by exact_mod_cast (show 1 < p by omega)) ha,hs,hpos.mpr ?_,hl⟩
  intro hz
  apply h a ha he p hp
  rw [General.Leading.coupling,General.Leading.physical_eq hp ha]
  exact hz.2

end HPTBW.AllOp
