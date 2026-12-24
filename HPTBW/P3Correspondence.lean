import HPTBW.Instability.Quintic.FiveMain

/-!
# P3 · Instability at the zero of the cubic coupling

Use `critical_zero` to identify the vanishing coefficient in (A29). In
`counterexample`, the depth stays fixed at the exact root while the amplitude
tends to zero. The real part divided by |ε|⁵ has a strictly positive limit.
-/

/-! Cubic Fredholm projections for the p=3 collision, CDT (20), (35),
(A28) and (A29). The association to the saved Mathematica expressions
is checked separately in verification/p3_cdt.py. -/
noncomputable section
namespace HPTBW.CDT
open Paper Five Filter Topology
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

/-- Surface and normalized velocity forcing at the opposite end of
a length-three path. d1,d2 are the two intermediate gaps. -/
def forcing (r0 r1 r2 d1 d2 H1 H2 H3 V1 V2 V3 : ℝ) : ℝ × ℝ :=
  let f1 := V1 + H1*r0
  let h1 := -(r1*f1 + V1*r0)/d1
  let v1 := r1*h1 - f1
  let f2 := V1*h1 + V2 + H1*v1 + H2*r0
  let h2 := -(r2*f2 + (V1*v1 + V2*r0))/d2
  let v2 := r2*h2 - f2
  (V1*h2 + V2*h1 + V3 + H1*v2 + H2*v1 + H3*r0, V1*v2 + V2*v1 + V3*r0)

def residual (r : ℝ) (z : ℝ × ℝ) := r*z.1 + z.2

theorem reciprocity (r0 r1 r2 r3 d1 d2 H1 H2 H3 V1 V2 V3 : ℝ) :
    residual r0 (forcing r3 r2 r1 d2 d1 H1 H2 H3 V1 V2 V3) =
    residual r3 (forcing r0 r1 r2 d1 d2 H1 H2 H3 V1 V2 V3) := by
  unfold residual forcing
  dsimp only
  ring

def path (a : ℝ) (i j k : ℤ) :=
  forcing (1-u0 a i) (1-u0 a j) (1-u0 a k) (gap a j) (gap a k)
    (etaC a 1 1) (etaC a 2 2) (etaC a 3 3) (velC a 1 1) (velC a 2 2) (velC a 3 3)

theorem rows {a : ℝ} (ha : 0 < a) :
    residual (1-u0 a (-4)) (path a (-1) (-2) (-3)) = P3.b3 a ∧
    residual (1-u0 a (-1)) (path a (-4) (-3) (-2)) = P3.b3 a := by
  have h : residual (1-u0 a (-4)) (path a (-1) (-2) (-3)) = P3.b3 a := by
    rw [Raw.cubic, ← idc0L3i3 a ha]
    simp only [c0L3i3,c0r2i2,c0h2i2,c0r1i1,c0h1i1,c0r0i0,sub_zero,residual,path,forcing]
  exact ⟨h, (reciprocity _ _ _ _ _ _ _ _ _ _ _ _).trans h⟩

/-- The left eigenvector in velocity units c₀ is (1,1/r). -/
def project (g q r : ℝ) (z : ℝ × ℝ) := -g*q*(z.1 + z.2/r)
def Sn (a : ℝ) := project (scale a) (P3.loc a+3) (1-u0 a (-4)) (path a (-1) (-2) (-3))
def Sm (a : ℝ) := project (scale a) (P3.loc a) (1-u0 a (-1)) (path a (-4) (-3) (-2))

private theorem proj (g q r : ℝ) (hr : r ≠ 0) (z : ℝ × ℝ) :
    project g q r z = -g*q/r * residual r z := by
  unfold project residual
  field_simp

theorem signed {a : ℝ} (ha : 0 < a) :
    Sn a = -scale a * (P3.loc a+3)^2 / wave a (P3.loc a+3) * P3.b3 a ∧
    Sm a = scale a * (P3.loc a)^2 / wave a (P3.loc a) * P3.b3 a := by
  obtain ⟨⟨hx,_⟩,he⟩ := P3.loc_spec ha
  unfold P3.balance at he
  have hy : 0 < P3.loc a + 3 := by linarith
  have hw := wave_pos ha hx
  have hv := wave_pos ha hy
  have rn : 1-u0 a (-4) = wave a (P3.loc a+3)/(P3.loc a+3) := by
    rw [u0,s0,show q0 a (-4) = P3.loc a+3 by norm_num [q0]; ring]
    field_simp
    linarith
  have rm : 1-u0 a (-1) = -wave a (P3.loc a)/P3.loc a := by
    rw [u0,s0,show q0 a (-1) = P3.loc a by norm_num [q0]]
    field_simp
    ring
  have hn : 1-u0 a (-4) ≠ 0 := by rw [rn]; positivity
  have hm : 1-u0 a (-1) ≠ 0 := by rw [rm]; exact div_ne_zero (neg_ne_zero.mpr hw.ne') hx.ne'
  unfold Sn Sm
  rw [proj _ _ _ hn,proj _ _ _ hm,(rows ha).1,(rows ha).2,rn,rm]
  constructor <;> field_simp

/-- A29 fixes a square. The sign of a chosen square root is irrelevant. -/
def A29 (a S : ℝ) : Prop :=
  Sn a * Sm a = -S^2 / (ω a (-(P3.loc a)) * ω a (-(P3.loc a+3)))

theorem square {a : ℝ} (ha : 0 < a) (S : ℝ) :
    A29 a S ↔ S^2 = (P3.normalized a (P3.b3 a))^2 := by
  have hx := (P3.loc_spec ha).1.1
  have hy : 0 < P3.loc a+3 := by linarith
  have hw := wave_pos ha hx
  have hv := wave_pos ha hy
  have hg := scale_pos ha
  unfold A29 P3.normalized
  rw [(signed ha).1,(signed ha).2,omega_neg ha hx,omega_neg ha hy]
  field_simp
  rw [neg_inj,eq_comm]

theorem zero_iff {a S : ℝ} (ha : 0 < a) (hs : A29 a S) : S = 0 ↔ P3.b3 a = 0 := by
  rw [← P3.normalized_zero ha (P3.b3 a), ← sq_eq_zero_iff, (square ha S).mp hs, sq_eq_zero_iff]

theorem critical_zero :
    starA ∈ Set.Ioo P3.left P3.right ∧ P3.Third starA (P3.loc starA) ∧
    Sn starA = 0 ∧ Sm starA = 0 ∧ ∀ S : ℝ, A29 starA S ↔ S = 0 := by
  refine ⟨fixed_depth.1,fixed_depth.2.2.1,?_,?_,?_⟩
  · rw [(signed star_pos).1,Five.star_zero,mul_zero]
  · rw [(signed star_pos).2,Five.star_zero,mul_zero]
  · intro S
    rw [square star_pos,(P3.normalized_zero star_pos _).mpr Five.star_zero,zero_pow (by decide : 2 ≠ 0),sq_eq_zero_iff]

/-- At a fixed zero of A29 a genuine periodic Bloch eigenvalue grows.
The Floquet exponent, but not the depth, changes with amplitude. -/
theorem counterexample :
    starA ∈ Set.Ioo P3.left P3.right ∧ P3.Third starA (P3.loc starA) ∧
    (∀ S : ℝ, A29 starA S ↔ S = 0) ∧ 0 < rate starA ∧
    (∃ S, Physical.Stokes starA S) ∧
    ∃ Λ : ℝ → ℂ,
      Tendsto Λ (𝓝 0) (𝓝 (Paper.freq starA (P3.loc starA))) ∧
      Tendsto (fun e => (Λ e).re / |e|^5) (𝓝[≠] 0) (𝓝 (rate starA)) ∧
      ∀ S, Physical.Stokes starA S →
        ∀ᶠ e in 𝓝[≠] (0:ℝ), Zone (mu starA cStar e) ∧ 0 < (Λ e).re ∧
          Physical.Eigen starA (S.c e) (S.η e) (S.u e) (mu starA cStar e) (Λ e) := by
  obtain ⟨h,_,ht,_,_,_,_,hr,hex,Λ,hl,hq,hS⟩ := critical_instability
  refine ⟨h,ht,critical_zero.2.2.2.2,hr,hex,Λ,hl,hq,?_⟩
  intro S hst
  filter_upwards [(hS S hst).1] with e he
  exact ⟨he.1,he.2.1,he.2.2.2⟩

end HPTBW.CDT
