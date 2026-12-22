import HPTBW.Variation
import HPTBW.Multiplier
noncomputable section
namespace HPTBW.Physical
open MeasureTheory AddCircle

/-- α(∂ + iμ)F = R as an equality in periodic L². -/
def Bloch (α μ : ℝ) (F : Fn) (R : L) : Prop :=
  ∃ d, WeakD (emb F) d ∧ (α:ℂ) • (d + (Complex.I * μ) • emb F) = R

theorem bloch_iff {α : ℝ} (ha : 0 < α) (μ : ℝ) (F : Fn) (R : L) :
    Bloch α μ F R ↔ ∀ j : ℤ,
      Complex.I * (α:ℂ) * ((j + μ : ℝ):ℂ) * cf F j = coeffL j R := by
  have hk (j : ℤ) : coeffL j (emb F) = cf F j := (cf_eq _ _).symm
  constructor
  · rintro ⟨d, hd, rfl⟩ j
    have hh := (weak_iff _ _).mp hd j
    rw [cf_emb, ← coeffL_eq] at hh
    rw [map_smul, map_add, map_smul, hk, hh]
    simp only [smul_eq_mul]
    push_cast
    ring
  intro h
  have hn : (α:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  refine ⟨(α:ℂ)⁻¹ • R - (Complex.I * μ) • emb F, (weak_iff _ _).mpr ?_, ?_⟩
  · intro j
    rw [cf_emb, ← coeffL_eq, map_sub, map_smul, map_smul, hk, ← h]
    simp only [smul_eq_mul]
    push_cast
    field_simp
    ring
  rw [sub_add_cancel, smul_inv_smul₀ hn]

def Domain (h : Fn) : Prop := ∃ g, WeakD (emb h) g

/-- Equations (19)–(20) in divergence form, with equalities in L². -/
def PhysEigen (α c : ℝ) (η u : Fn) (μ : ℝ) (z : ℂ) : Prop :=
  ∃ h r : Fn, Domain h ∧ Domain r ∧ (h ≠ 0 ∨ r ≠ 0) ∧
    Bloch α μ (var₁ c η u h r) (z • emb h) ∧
    Bloch α μ (var₂ c u r) (z • emb r + Complex.I • disp α μ (emb h))

def pair (h r : Fn) : Paper.Vector := fun j => (cf h j, cf r j)

theorem pair_H1 (h r : Fn) : Paper.H1 (pair h r) ↔ Domain h ∧ Domain r := by
  simp only [Domain, sobolev_iff, Paper.H1, pair, Sob, mul_add]
  constructor
  · intro hs
    exact ⟨hs.of_nonneg_of_le (fun _ => by positivity) (fun _ => le_add_of_nonneg_right (by positivity)),
      hs.of_nonneg_of_le (fun _ => by positivity) (fun _ => le_add_of_nonneg_left (by positivity))⟩
  exact fun h => h.1.add h.2

theorem pair_surj (v : Paper.Vector) (hv : Paper.H1 v) : ∃ h r, pair h r = v := by
  simp only [Paper.H1, mul_add] at hv
  let a := fun j => (v j).1
  let b := fun j => (v j).2
  have ha : Sob a := hv.of_nonneg_of_le (fun _ => by positivity)
    (fun _ => le_add_of_nonneg_right (by positivity))
  have hb : Sob b := hv.of_nonneg_of_le (fun _ => by positivity)
    (fun _ => le_add_of_nonneg_left (by positivity))
  refine ⟨syn a, syn b, ?_⟩
  funext j
  simp only [pair, cf_syn (sob_abs ha), cf_syn (sob_abs hb), a, b]

theorem pair_ne (h r : Fn) : pair h r ≠ 0 ↔ h ≠ 0 ∨ r ≠ 0 := by
  have h0 (j : ℤ) : cf 0 j = 0 := by simp [cf_eq]
  have hh : pair h r = 0 ↔ h = 0 ∧ r = 0 := by
    constructor
    · intro hq
      constructor <;> apply cf_inj <;> funext j <;> rw [h0]
      · exact congrArg Prod.fst (congrFun hq j)
      · exact congrArg Prod.snd (congrFun hq j)
    rintro ⟨rfl,rfl⟩
    funext j
    simp [pair,h0]
  rw [Ne, hh]
  tauto

private theorem cross_eq (f g : Fn) (a : Paper.Profile)
    (h : ∀ j, cf f j = (a j : ℂ)) (hg : Domain g) (j : ℤ) :
    cf (f*g) j = Paper.cross a (cf g) j := by
  rw [← (product_sum f g (sob_abs ((sobolev_iff g).mp hg)) j).tsum_eq]
  simp only [h, Paper.cross]

theorem pair_iff (α : ℝ) (ha : 0 < α) (S : Paper.Stokes) (e μ : ℝ) (z : ℂ)
    (η u : Fn) (hη : ∀ j, cf η j = (S.η e j : ℂ)) (hu : ∀ j, cf u j = (S.u e j : ℂ))
    (h r : Fn) (hh : Domain h) (hr : Domain r) :
    (Bloch α μ (var₁ (S.c e) η u h r) (z • emb h) ∧
     Bloch α μ (var₂ (S.c e) u r) (z • emb r + Complex.I • disp α μ (emb h))) ↔
    Paper.linearized α S e μ (pair h r) = z • pair h r := by
  rw [bloch_iff ha, bloch_iff ha, ← forall_and, funext_iff]
  apply forall_congr'
  intro j
  simp only [var₁, var₂, cf_sub, cf_smul, cross_eq u h _ hu hh, cross_eq u r _ hu hr,
    cross_eq η r _ hη hr, map_smul, map_add, smul_eq_mul, coeffL_eq, cf_emb, disp_cf,
    Paper.linearized, pair, Pi.smul_apply, Prod.smul_mk, Prod.mk.injEq]
  rw [sub_eq_iff_eq_add, mul_assoc Complex.I (Real.tanh _ : ℂ)]

theorem eigen_iff (α : ℝ) (ha : 0 < α) (S : Paper.Stokes) (e μ : ℝ) (z : ℂ)
    (η u : Fn) (hη : ∀ j, cf η j = (S.η e j : ℂ)) (hu : ∀ j, cf u j = (S.u e j : ℂ)) :
    PhysEigen α (S.c e) η u μ z ↔ Paper.Eigen α S e μ z := by
  constructor
  · rintro ⟨h,r,hh,hr,hn,hb⟩
    exact ⟨_, (pair_H1 h r).mpr ⟨hh,hr⟩, (pair_ne h r).mpr hn,
      (pair_iff α ha S e μ z η u hη hu h r hh hr).mp hb⟩
  rintro ⟨v,hv,hn,he⟩
  obtain ⟨h,r,rfl⟩ := pair_surj v hv
  obtain ⟨hh,hr⟩ := (pair_H1 h r).mp hv
  exact ⟨h,r,hh,hr,(pair_ne h r).mp hn,
    (pair_iff α ha S e μ z η u hη hu h r hh hr).mpr he⟩

end HPTBW.Physical
