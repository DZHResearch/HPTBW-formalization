import HPTBW.Asymptotics.P5Expansion

/-!
# P5 · Collision wavenumbers at fixed depth

Keep α positive and fixed and let q = |p| tend to infinity. Subtracting
(tanh α) q²/4 + q/2 + 1/(4 tanh α) from the absolute collision wavenumber
leaves a remainder tending to zero. The signed gaps include both integer tails.
-/

/-! Fixed positive depth and unbounded signed Fourier gap. The two
conclusions are the absolute remainder limit and the quadratic law.
The cofinite filter on ℤ describes both tails at once. -/
noncomputable section
namespace HPTBW.P5
open General Real Paper Filter Topology

variable {ι : Type*} {l : Filter ι} {p : ι → ℝ} {a : ℝ}

/-- A real gap is allowed, with arbitrary changes of sign. -/
theorem expansion (ha : 0 < a) (hp : Tendsto (fun i => |p i|) l atTop) :
    Tendsto (fun i => |k a (p i)| - (tanh a * (p i)^2/4 + |p i|/2 + 1/(4*tanh a)))
      l (𝓝 0) := by
  have h := ((offset ha).comp hp).sub_const (1/(4*tanh a))
  rw [sub_self] at h
  apply h.congr'
  filter_upwards [hp.eventually (eventually_gt_atTop 1)] with i hi
  simp only [Function.comp_apply,abs_k ha hi,sq_abs,sub_add_eq_sub_sub]

theorem quadratic (ha : 0 < a) (hp : Tendsto (fun i => |p i|) l atTop) :
    Tendsto (fun i => |k a (p i)| / (p i)^2) l (𝓝 (tanh a/4)) := by
  have h0 := ((offset ha).comp hp).div_atTop
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hp)
  have h1 := (tendsto_const_nhds (x := (1:ℝ)/2)).div_atTop hp
  have h := (h0.add h1).add_const (tanh a/4)
  rw [zero_add,zero_add] at h
  apply h.congr'
  filter_upwards [hp.eventually (eventually_gt_atTop 1)] with i hi
  have hn : 0 < |p i| := zero_lt_one.trans hi
  simp only [Function.comp_apply,abs_k ha hi]
  rw [← sq_abs (p i)]
  field_simp
  ring

theorem int_abs_large : Tendsto (fun n : ℤ => |(n:ℝ)|) cofinite atTop := by
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨m,hm⟩ := exists_nat_gt b
  apply eventually_cofinite.mpr
  apply (Set.finite_Icc (-(m:ℤ)) (m:ℤ)).subset
  intro n hn
  change ¬ b ≤ |(n:ℝ)| at hn
  have h := abs_lt.mp ((lt_of_not_ge hn).trans hm)
  exact_mod_cast And.intro h.1.le h.2.le

/-- The root of Appendix B, (A9), with both signs of the integer gap.
The limit coefficient is strictly positive for every fixed a > 0. -/
theorem p5 (a : ℝ) (ha : 0 < a) :
    (∀ p : ℤ, 1 < |p| → ∀ q : ℝ,
      (Ω a 1 q = Ω a (-1) (q + (p:ℝ)) ∧ Ω a 1 q ≠ 0) ↔ q = k a p) ∧
    0 < tanh a / 4 ∧
    Tendsto (fun p : ℤ => |k a p| / (p:ℝ)^2) cofinite (𝓝 (tanh a / 4)) ∧
    Tendsto (fun p : ℤ => |k a p| -
      (tanh a * (p:ℝ)^2 / 4 + |(p:ℝ)| / 2 + 1/(4*tanh a))) cofinite (𝓝 0) := by
  refine ⟨?_,div_pos (tanh_pos ha) (by norm_num),
    quadratic (p := fun n : ℤ => (n:ℝ)) ha int_abs_large,
    expansion (p := fun n : ℤ => (n:ℝ)) ha int_abs_large⟩
  intro p hp q
  exact collision_iff ha (p := (p:ℝ)) (by exact_mod_cast hp) q

end HPTBW.P5
