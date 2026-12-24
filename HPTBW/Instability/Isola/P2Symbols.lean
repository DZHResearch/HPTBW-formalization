import HPTBW.Instability.Quadratic.Main
import HPTBW.Instability.Isola.P2Graph
/-! The spectral multiplier with independent detuning. The private coordinate
computations below follow SpectralFamily, with ν=1 before taking the slope. -/
noncomputable section
open Filter Topology
namespace HPTBW.Paper.Moving
open FullPencil
/-- Restrict the analytic multiplier to the physical real detuning t.
R is 1/q and G is K(q), where q = x − j − νt. -/
private theorem real_families {x : ℝ} (hx : 0 < x) (hx' : x < 1/2) (α ν : ℝ) :
    ∃ R G : ℂ → WOp, AnalyticAt ℂ R 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ u : WSeq, ∀ j : ℤ,
        R t u j = ((x - j - ν*t : ℝ) : ℂ)⁻¹ * u j ∧
        G t u j = (scaledK α (x - j - ν*t) : ℂ) * u j := by
  obtain ⟨T, hT, ht⟩ := tanh_family α x
  obtain ⟨F, hF, hf⟩ := reciprocal_family hx hx'
  let μ (t : ℂ) := -(x : ℂ) + ν*t
  have hμ : AnalyticAt ℂ μ 0 :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have he : μ 0 = -(x : ℂ) := by simp [μ]
  rw [← he] at hT hF ht hf
  have hlim : Tendsto (fun t : ℝ => μ t) (𝓝 0) (𝓝 (μ 0)) :=
    hμ.continuousAt.tendsto.comp (by simpa using (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto)
  refine ⟨fun t => -F (μ t), fun t => (Real.tanh α : ℂ)⁻¹ • (T (μ t) * F (μ t)),
    (hF.comp hμ).neg, (analyticAt_const (v := (Real.tanh α : ℂ)⁻¹)).smul
      ((hT.comp hμ).mul (hF.comp hμ)), ?_⟩
  filter_upwards [hlim.eventually ht, hlim.eventually hf] with t ht' hf'
  intro u j
  have hq : (j : ℂ) + μ t = -((x - j - ν*t : ℝ) : ℂ) := by
    unfold μ
    push_cast
    ring
  constructor
  · change -(F (μ t) u j) = _
    rw [hf', hq, one_div, inv_neg, neg_mul, neg_neg]
  · change (Real.tanh α : ℂ)⁻¹ * (T (μ t) (F (μ t) u) j) = _
    rw [ht', hf', hq, mul_neg, Complex.tanh_neg, ← Complex.ofReal_mul,
      ← Complex.ofReal_tanh, scaledK, Complex.ofReal_div, Complex.ofReal_mul]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_neg]
    ring

/-- Coordinate evaluation commutes with differentiation of the operator. -/
private theorem entry_deriv {F : ℂ → WOp} (hF : AnalyticAt ℂ F 0)
    (u : WSeq) (j : ℤ) :
    HasDerivAt (fun t : ℝ => F t u j) (deriv F 0 u j) 0 := by
  let L : WOp →L[ℂ] ℂ := (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 1 j).comp
    (ContinuousLinearMap.apply ℂ WSeq u)
  have h : HasDerivAt (fun t : ℂ => F t u j) (deriv F 0 u j) 0 :=
    L.hasFDerivAt.comp_hasDerivAt _ hF.differentiableAt.hasDerivAt
  exact HasDerivAt.comp_ofReal (e := fun t : ℂ => F t u j) (by simpa using h)


private theorem symbol_derivs {α x ν : ℝ} (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2)
    {R G : ℂ → WOp} (hR : AnalyticAt ℂ R 0) (hG : AnalyticAt ℂ G 0)
    (h : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ u : WSeq, ∀ j : ℤ,
        R t u j = ((x - j - ν*t : ℝ) : ℂ)⁻¹ * u j ∧
        G t u j = (scaledK α (x - j - ν*t) : ℂ) * u j)
    (u : WSeq) (j : ℤ) :
    deriv R 0 u j = ((ν/(x-j)^2 : ℝ) : ℂ) * u j ∧
    deriv G 0 u j = ((-ν * deriv (scaledK α) (x-j) : ℝ) : ℂ) * u j := by
  have hne : x - (j : ℝ) ≠ 0 := by
    intro hz
    have h0 := shift_bound hx hx' j
    rw [show (j : ℂ) - x = 0 by exact_mod_cast (show (j : ℝ) - x = 0 by linarith),
      norm_zero] at h0
    linarith
  have hd : HasDerivAt (fun t : ℝ => x - j - ν*t) (-ν) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul ν).const_sub (x - (j : ℝ))
  constructor
  · have h1 : HasDerivAt (fun t : ℝ => (x - j - ν*t)⁻¹) (ν/(x-j)^2) 0 := by
      simpa using hd.fun_inv (by simpa using hne)
    apply (entry_deriv hR u j).unique
    apply (h1.ofReal_comp.mul_const (u j)).congr_of_eventuallyEq
    filter_upwards [h] with t ht
    simpa only [Complex.ofReal_inv] using (ht u j).1
  · have h1 : HasDerivAt (fun t : ℝ => scaledK α (x - j - ν*t))
        (-ν * deriv (scaledK α) (x-j)) 0 := by
      have h2 : HasDerivAt (scaledK α) (deriv (scaledK α) (x-j)) (x-j-ν*0) := by
        simpa using (differentiable_scaledK ha hne).hasDerivAt
      simpa only [Function.comp_def, mul_comm] using h2.comp (0 : ℝ) hd
    apply (entry_deriv hG u j).unique
    apply (h1.ofReal_comp.mul_const (u j)).congr_of_eventuallyEq
    filter_upwards [h] with t ht
    exact (ht u j).2

theorem refl_slope (F : ℂ → WOp) (t : ℂ) :
    F 0 + t • dslope F 0 t = F t := by
  have h := sub_smul_dslope F 0 t
  rw [sub_zero] at h
  rw [h, add_sub_cancel]


def tile (A B C : WOp) : WOp2 :=
  let l := ContinuousLinearMap.fst ℂ W W
  let r := ContinuousLinearMap.snd ℂ W W
  (ContinuousLinearMap.inl ℂ W W).comp (A.comp l + B.comp r) +
    (ContinuousLinearMap.inr ℂ W W).comp (C.comp l + A.comp r)

theorem tile_apply (A B C : WOp) (u : W × W) :
    tile A B C u = (A u.1 + B u.2, C u.1 + A u.2) := by
  change (A u.1 + B u.2, (0:W)) + (0, C u.1 + A u.2) = _
  simp


def second (D K : WOp) (g : Data.Jet W) : WOp2 :=
  tile (D - g.1 • (1 : WOp) + wc g.2.2) (wc g.2.1) K

theorem second_apply (D K : WOp) (g : Data.Jet W) (u : W × W) :
    second D K g u =
    (D u.1 - g.1 • u.1 + wc g.2.2 u.1 + wc g.2.1 u.2,
     K u.1 + (D u.2 - g.1 • u.2 + wc g.2.2 u.2)) := by
  rw [second, tile_apply]
  rfl


private theorem second_analytic {p : Two} {D K : Two → WOp} {g : Two → Data.Jet W}
    (hd : AnalyticAt ℂ D p) (hk : AnalyticAt ℂ K p) (hg : AnalyticAt ℂ g p) :
    AnalyticAt ℂ (fun a => second (D a) (K a) (g a)) p := by
  have hg₁ := ((ContinuousLinearMap.fst ℂ ℂ (W × W)).analyticAt _).comp hg
  have hg₂ := ((ContinuousLinearMap.snd ℂ ℂ (W × W)).analyticAt _).comp hg
  have hm := (wc.analyticAt _).comp (((ContinuousLinearMap.fst ℂ W W).analyticAt _).comp hg₂)
  have hn := (wc.analyticAt _).comp (((ContinuousLinearMap.snd ℂ W W).analyticAt _).comp hg₂)
  have ha := ((hd.sub (hg₁.smul (analyticAt_const (v := (1 : WOp))))).add hn)
  have hl : AnalyticAt ℂ (fun _ => ContinuousLinearMap.fst ℂ W W) p := analyticAt_const
  have hr : AnalyticAt ℂ (fun _ => ContinuousLinearMap.snd ℂ W W) p := analyticAt_const
  have hi : AnalyticAt ℂ (fun _ => ContinuousLinearMap.inl ℂ W W) p := analyticAt_const
  have hj : AnalyticAt ℂ (fun _ => ContinuousLinearMap.inr ℂ W W) p := analyticAt_const
  exact (analytic_comp hi ((analytic_comp ha hl).add (analytic_comp hm hr))).add
    (analytic_comp hj ((analytic_comp hk hl).add (analytic_comp ha hr)))



structure Symbols (α x : ℝ) where
  R : ℂ → WOp
  G : ℂ → WOp
  hr : AnalyticAt ℂ R 0
  hg : AnalyticAt ℂ G 0
  exactAt : ∀ᶠ t : ℝ in 𝓝 0, ∀ u : W, ∀ j : ℤ,
    R t u j = ((x-j-1*t:ℝ):ℂ)⁻¹ * u j ∧
    G t u j = (scaledK α (x-j-1*t):ℂ)*u j

theorem symbols {α x : ℝ} (hx : 0 < x) (hx' : x < 1/2) : Nonempty (Symbols α x) := by
  obtain ⟨R,G,a,b,c⟩ := real_families hx hx' α 1
  exact ⟨R,G,a,b,c⟩

namespace Symbols
variable {α x : ℝ} (S : Symbols α x)
def time (p : Two) := p.1*p.2
def D (p : Two) : WOp2 :=
  tile (((x+wave α x:ℝ):ℂ) • dslope S.R 0 (time p)) 0 (dslope S.G 0 (time p))
def K (p : Two) : WOp2 := tile (dslope S.R 0 (time p)) 0 0
def L (p : Two) : WOp2 := tile (S.R (time p)) 0 0
def M (α : ℝ) (Y : ℂ → Data.Jet W) (p : Two) : WOp2 :=
  second 0 0 ((profileData α).G (Y p.1))

theorem base (u : W) (j : ℤ) :
    S.R 0 u j = ((x-j:ℝ):ℂ)⁻¹ * u j ∧ S.G 0 u j = (scaledK α (x-j):ℂ)*u j := by
  simpa using S.exactAt.self_of_nhds u j

theorem slope (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2) (u : W) (j : ℤ) :
    dslope S.R 0 0 u j = ((1/(x-j)^2:ℝ):ℂ)*u j ∧
    dslope S.G 0 0 u j = ((-1 * deriv (scaledK α) (x-j):ℝ):ℂ)*u j := by
  simpa using symbol_derivs ha hx hx' S.hr S.hg S.exactAt u j

private theorem tileA {A C : Two → WOp} (a : AnalyticAt ℂ A 0) (c : AnalyticAt ℂ C 0) :
    AnalyticAt ℂ (fun p => tile (A p) 0 (C p)) 0 := by
  have hl : AnalyticAt ℂ (fun _ => ContinuousLinearMap.fst ℂ W W) (0:Two) := analyticAt_const
  have hr : AnalyticAt ℂ (fun _ => ContinuousLinearMap.snd ℂ W W) (0:Two) := analyticAt_const
  have hi : AnalyticAt ℂ (fun _ => ContinuousLinearMap.inl ℂ W W) (0:Two) := analyticAt_const
  have hj : AnalyticAt ℂ (fun _ => ContinuousLinearMap.inr ℂ W W) (0:Two) := analyticAt_const
  exact (analytic_comp hi ((analytic_comp a hl).add (analytic_comp analyticAt_const hr))).add
    (analytic_comp hj ((analytic_comp c hl).add (analytic_comp a hr)))

theorem analytic : AnalyticAt ℂ S.D 0 ∧ AnalyticAt ℂ S.K 0 ∧ AnalyticAt ℂ S.L 0 := by
  have ht : AnalyticAt ℂ time 0 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).mul
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _)
  have hr : AnalyticAt ℂ S.R (time 0) := by simpa [time] using S.hr
  have hg : AnalyticAt ℂ S.G (time 0) := by simpa [time] using S.hg
  have hd := (hr.dslope 0).comp ht
  exact ⟨tileA ((analyticAt_const (v := ((x+wave α x:ℝ):ℂ))).smul hd) ((hg.dslope 0).comp ht),
    tileA hd analyticAt_const, tileA (hr.comp ht) analyticAt_const⟩

theorem split (p : Two) : S.L p = S.L 0 + (p.1*p.2) • S.K p := by
  apply ContinuousLinearMap.ext
  intro u
  have ht : time 0 = 0 := by simp [time]
  have h := (refl_slope S.R (time p)).symm
  simp only [L,K,tile_apply,ht,h,add_apply,smul_apply,zero_apply,add_zero,zero_add]
  rfl

theorem mass (hx : 0 < x) (v : Two) :
    S.L 0 (V α x (rows x v)) = -V α x v := by
  apply pairAt_ext
  intro j
  have ht : time 0 = 0 := by simp [time]
  have hw (u : W × W) : pairAt (S.L 0 u) j = ((x-j:ℝ):ℂ)⁻¹ • pairAt u j := by
    simp only [L,tile_apply,ht,zero_apply,add_zero,zero_add,pairAt,(S.base _ _).1]
    rfl
  rw [hw, show pairAt (-V α x v) j = -pairAt (V α x v) j from rfl, pairAt_V, pairAt_V,
    rows_apply]
  have h1 : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have h2 : ((x+2:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  split_ifs with h k
  · subst j
    rw [show x-((-2:ℤ):ℝ) = x+2 by norm_num]
    apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_neg,
      Prod.snd_neg] <;> field_simp
  · subst j
    rw [Int.cast_zero,sub_zero]
    apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_neg,
      Prod.snd_neg] <;> field_simp
  · simp

variable {Y : ℂ → Data.Jet W}
def family (S : Symbols α x) (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2)
    (hr : wave α x + wave α (x+2) = 2) (hY : Germ α Y) (F : FullPencil α x 0 Y) :
    Island.Family (W × W) where
  P := F.data ha hx hx' hr
  D := S.D
  K := S.K
  L := S.L
  M := M α Y
  ad := S.analytic.1
  ak := S.analytic.2.1
  al := S.analytic.2.2
  am := by
    apply second_analytic analyticAt_const analyticAt_const
    have hp : AnalyticAt ℂ (fun p : Two => p.1) 0 := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
    have hy : AnalyticAt ℂ Y (0:Two).1 := hY.1
    exact ((profileData α).analytic_G _).comp (hy.comp hp)
  mass := S.mass hx
  split := S.split

theorem rowZero (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2)
    (hY : Germ α Y) (t : ℝ) (F : FullPencil α x t Y) :
    (t:ℂ) • S.D 0 + M α Y 0 = F.M (0,0) := by
  apply ContinuousLinearMap.ext
  intro u
  have h (j : ℤ) := F.zero 0 u j
  have iden (j : ℤ) :
      let w := ((t:ℂ) • S.D 0 + M α Y 0) u
      (unpack w.1 j, unpack w.2 j) =
        (unpack (F.M (0,0) u).1 j, unpack (F.M (0,0) u).2 j) := by
    have d (v : W) :
        unpack (dslope S.R 0 0 v) j = ((1/(x-j)^2:ℝ):ℂ)*unpack v j ∧
        unpack (dslope S.G 0 0 v) j = ((-1 * deriv (scaledK α) (x-j):ℝ):ℂ)*unpack v j := by
      simp only [unpack,(S.slope ha hx hx' v j).1,(S.slope ha hx hx' v j).2,mul_div_assoc]
      trivial
    rw [h j]
    simp only [D,M,time,Prod.fst_zero,Prod.snd_zero,zero_mul,tile_apply,second_apply,
      hY.2.1,add_apply,smul_apply,zero_apply,add_zero,zero_add,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,un_sm,un_add,un_sub,show unpack 0 j = 0 by simp [unpack],(d _).1,(d _).2]
    push_cast
    apply Prod.ext <;> dsimp <;> ring
  exact Prod.ext (unpack_injective (funext fun j => congrArg Prod.fst (iden j)))
    (unpack_injective (funext fun j => congrArg Prod.snd (iden j)))

end Symbols
end HPTBW.Paper.Moving
