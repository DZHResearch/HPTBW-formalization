import HPTBW.HigherOrder.Peak.Peak

/-!
# Leading order of peak growth

See `growth` and `generic`.
-/
noncomputable section
namespace HPTBW.Peak
open Set Filter Topology Island Asymptotics

/-- A local spectrum may include both signs of the growth and neutral
points. The two inclusions suffice even if its Floquet parametrization
is not injective. -/
def Represents (S : ℝ → Set ℝ) (b : ℝ → ℝ) (U V H : Field2) (d : ℝ) : Prop :=
  ∀ᶠ e in 𝓝[≠] (0:ℝ),
    (∀ g ∈ S e, ∃ y ∈ Icc (-d) d, g ≤ Real.sqrt (disc b U V H (e,y))) ∧
    (∀ y ∈ Icc (-d) d, Real.sqrt (disc b U V H (e,y)) ∈ S e)

theorem growth {S : ℝ → Set ℝ} {b : ℝ → ℝ} {U V H : Field2} {d B : ℝ} {p : ℕ}
    (hs : Form b U V H d) (hr : Represents S b U V H d)
    (hb : Tendsto (fun e => b e / e^p) (𝓝[≠] 0) (𝓝 B)) :
    (∀ᶠ e in 𝓝[≠] (0:ℝ), IsGreatest (S e) (sSup (S e))) ∧
    Tendsto (fun e => sSup (S e) / |e|^p) (𝓝[≠] 0) (𝓝 (|B| * Real.sqrt (U (0,0)))) ∧
    (fun e => sSup (S e)) =O[𝓝[≠] (0:ℝ)] (fun e => |e|^p) := by
  obtain ⟨y,C,_,hC,h⟩ := hs.maximum
  have hh : ∀ᶠ e in 𝓝[≠] (0:ℝ), IsGreatest (S e) (|b e| * C e) := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds,hr] with e he hR
    constructor
    · obtain ⟨t,ht,ht'⟩ := he.2.1
      rw [← ht']
      exact hR.2 t ht
    · intro g hg
      obtain ⟨t,ht,hg'⟩ := hR.1 _ hg
      exact hg'.trans (he.2.2 ⟨t,ht,rfl⟩)
  have hl : Tendsto (fun e => sSup (S e) / |e|^p) (𝓝[≠] 0)
      (𝓝 (|B| * Real.sqrt (U (0,0)))) := by
    apply (hb.abs.mul (hC.mono_left nhdsWithin_le_nhds)).congr'
    filter_upwards [hh] with e he
    rw [he.csSup_eq,abs_div,abs_pow,div_mul_eq_mul_div]
  refine ⟨hh.mono fun e he => he.csSup_eq.symm ▸ he,hl,?_⟩
  apply IsBigO.of_bound (|B| * Real.sqrt (U (0,0))+1)
  filter_upwards [hl.norm.eventually (gt_mem_nhds (show ‖|B| * Real.sqrt (U (0,0))‖ <
      |B| * Real.sqrt (U (0,0))+1 by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]; linarith)),
      eventually_mem_nhdsWithin] with e he hn
  rw [norm_div] at he
  exact (div_lt_iff₀ (norm_pos_iff.mpr (pow_ne_zero _ (abs_ne_zero.mpr (show e ≠ 0 from hn))))).mp he |>.le

theorem generic {S : ℝ → ℝ → Set ℝ} {b : ℝ → ℝ → ℝ} {U V H : ℝ → Field2}
    {d B : ℝ → ℝ} {p : ℕ}
    (hs : ∀ a > 0, Form (b a) (U a) (V a) (H a) (d a))
    (hr : ∀ a > 0, Represents (S a) (b a) (U a) (V a) (H a) (d a))
    (hb : ∀ a > 0, Tendsto (fun e => b a e / e^p) (𝓝[≠] 0) (𝓝 (B a)))
    (hf : {a | 0 < a ∧ B a = 0}.Finite) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ a > 0,
      ((fun e => sSup (S a e)) =O[𝓝[≠] (0:ℝ)] (fun e => |e|^p)) ∧
      (∀ᶠ e in 𝓝[≠] (0:ℝ), IsGreatest (S a e) (sSup (S a e))) ∧
      (a ∉ E → ∃ C > 0, Tendsto (fun e => sSup (S a e) / |e|^p) (𝓝[≠] 0) (𝓝 C)) := by
  refine ⟨_,hf,fun a ha => ?_⟩
  obtain ⟨hm,hl,ho⟩ := growth (hs a ha) (hr a ha) (hb a ha)
  refine ⟨ho,hm,fun h => ⟨_,mul_pos (abs_pos.mpr ?_) (Real.sqrt_pos.mpr (hs a ha).central),hl⟩⟩
  exact fun hz => h ⟨ha,hz⟩

end HPTBW.Peak
