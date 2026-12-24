import HPTBW.Reduction.Residual
import HPTBW.Stokes.Existence
import HPTBW.Reduction.BaseInverse
import HPTBW.Reduction.SpectralFamily

/-!
# Analytic dependence of the full operator pencil

See `analytic_pencil` and `full_pencil`.
-/

noncomputable section
open Filter Topology
namespace HPTBW.Paper

private def tile (A B C : WOp) : WOp2 :=
  let l := ContinuousLinearMap.fst ℂ W W
  let r := ContinuousLinearMap.snd ℂ W W
  (ContinuousLinearMap.inl ℂ W W).comp (A.comp l + B.comp r) +
    (ContinuousLinearMap.inr ℂ W W).comp (C.comp l + A.comp r)

private theorem tile_apply (A B C : WOp) (u : W × W) :
    tile A B C u = (A u.1 + B u.2, C u.1 + A u.2) := by
  change (A u.1 + B u.2, (0:W)) + (0, C u.1 + A u.2) = _
  simp

def fullN : WOp2 := tile (wc phi) (wc phi) 0

theorem fullN_apply (u : W × W) :
    fullN u = (wc phi u.1 + wc phi u.2, wc phi u.2) := by
  rw [fullN, tile_apply, zero_apply, zero_add]

/-- A divided Fourier pencil in the full weighted space with its physical
normalization, zero-amplitude coefficient and exact residual identity. -/
structure FullPencil (α x ν : ℝ) (Y : ℂ → Data.Jet W) where
  T : WOp2
  M : Two → WOp2
  reg : ∀ z : ℂ, StrictAt M (0,z)
  base : ∀ (u : W × W) (j : ℤ),
    pairAt (T u) j = ((x-j:ℝ):ℂ)⁻¹ • pencil α x j (pairAt u j)
  zero : ∀ (z : ℂ) (u : W × W) (j : ℤ),
    let q := x - (j:ℝ)
    let G := (profileData α).G 0
    let d := z/(q:ℂ) + (((x+wave α x)*ν/q^2:ℝ):ℂ) - G.1
    let k := ((-ν * deriv (scaledK α) q : ℝ) : ℂ)
    (unpack (M (0,z) u).1 j, unpack (M (0,z) u).2 j) =
      (d * unpack u.1 j + unpack (wc G.2.2 u.1) j + unpack (wc G.2.1 u.2) j,
       k * unpack u.1 j + d * unpack u.2 j + unpack (wc G.2.2 u.2) j)
  factor : ∀ z₀ : ℂ, ∀ᶠ p : ℝ × ℂ in 𝓝 ((0:ℝ), z₀), ∀ (u : W × W) (j : ℤ),
    (linearized α (stokes α Y) p.1 (-x+ν*p.1^2) (emit α u) -
      (freq α x + (p.1:ℂ)^2*shift α p.2) • emit α u) j =
    (Complex.I * (scale α:ℂ) * ((x-j-ν*p.1^2:ℝ):ℂ)) •
      emit α ((T + (p.1:ℂ) • (fullN + (p.1:ℂ) • M (p.1,p.2))) u) j


private def second (D K : WOp) (g : Data.Jet W) : WOp2 :=
  tile (D - g.1 • (1 : WOp) + wc g.2.2) (wc g.2.1) K

private theorem second_apply (D K : WOp) (g : Data.Jet W) (u : W × W) :
    second D K g u =
    (D u.1 - g.1 • u.1 + wc g.2.2 u.1 + wc g.2.1 u.2,
     K u.1 + (D u.2 - g.1 • u.2 + wc g.2.2 u.2)) := by
  rw [second, tile_apply]
  rfl

/-- Composition of operator families is jointly analytic. -/
theorem analytic_comp {E B C : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C]
    {p : Two} {f : Two → B →L[ℂ] C} {g : Two → E →L[ℂ] B}
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) :
    AnalyticAt ℂ (fun a => (f a).comp (g a)) p :=
  ((ContinuousLinearMap.compL ℂ E B C).analyticAt_bilinear _).comp₂ hf hg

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

private theorem base_apply {α x : ℝ} (hx : 0 < x) (hx' : x < 1/2) {D K : WOp}
    (h : ∀ u : W, ∀ j : ℤ, D u j = (((x + wave α x)/(x-j)-1 : ℝ):ℂ)*u j ∧
      K u j = (scaledK α (x-j):ℂ)*u j) (u : W × W) (j : ℤ) :
    pairAt (tile D 1 K u) j = ((x - j : ℝ) : ℂ)⁻¹ • pencil α x j (pairAt u j) := by
  have hq : (x : ℂ) - j ≠ 0 :=
    sub_ne_zero.mpr (sub_ne_zero.mp (norm_pos_iff.mp (hx.trans_le (shift_bound hx hx' j)))).symm
  rw [tile_apply]
  change (D u.1 j + u.2 j, K u.1 j + D u.2 j) = _
  rw [(h _ _).1, (h _ _).2, (h _ _).1]
  simp only [pairAt, pencil, scaledK]
  push_cast
  apply Prod.ext <;> dsimp <;> simp only [div_eq_mul_inv, mul_inv_rev] <;> field_simp

private theorem un_diag {D : WOp} {u : W} {j : ℤ} {a : ℂ} (h : D u j = a * u j) :
    unpack (D u) j = a * unpack u j := by
  unfold unpack
  rw [h, mul_div_assoc]


private theorem expanded {α e : ℝ} {g y : Data.Jet W} (hy : y = (e:ℂ) • g)
    {D₀ K₀ D K : WOp} {a b : ℂ} (j : ℤ)
    (h : ∀ u : W, (D₀ + (e:ℂ)^2 • D) u j = a * u j ∧
      (K₀ + (e:ℂ)^2 • K) u j = b * u j) (u : W × W) :
    let U := (profileData α).flow e y
    let η := pr α e y
    emit α ((tile D₀ 1 K₀ + (e:ℂ) • (fullN + (e:ℂ) • second D K g)) u) j =
      (a * unpack u.1 j + unpack u.2 j + unpack (wc U u.1) j + unpack (wc η u.2) j -
        (e:ℂ)*y.1*unpack u.1 j,
       (c₀ α:ℂ) * (a * unpack u.2 j + b * unpack u.1 j + unpack (wc U u.2) j -
        (e:ℂ)*y.1*unpack u.2 j)) := by
  have hd (v : W) := un_diag (h v).1
  have hk (v : W) := un_diag (h v).2
  simp only [add_apply, smul_apply, un_sm, un_add] at hd hk
  dsimp only
  rw [← hd, ← hd, ← hk, hy]
  simp only [emit, add_apply, smul_apply, tile_apply, fullN_apply, second_apply,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    one_apply_eq_self, un_sm, un_add, un_sub, pr, Data.flow, Data.surface,
    profileData, map_smul, map_add]
  apply Prod.ext <;> dsimp <;> ring


theorem pencil_near_zero {x : ℝ} (hx : 0 < x) (hx' : x < 1/2) (ν : ℝ) (z : ℂ) :
    ∀ᶠ p : ℝ × ℂ in 𝓝 ((0:ℝ),z), ∀ j : ℤ, x - j - ν*p.1^2 ≠ 0 := by
  have ht : Tendsto (fun p : ℝ × ℂ => x - ν*p.1^2) (𝓝 ((0:ℝ),z)) (𝓝 x) := by
    have hc : Continuous (fun p : ℝ × ℂ => x - ν*p.1^2) := by fun_prop
    simpa using hc.tendsto ((0:ℝ),z)
  filter_upwards [ht.eventually (Ioo_mem_nhds hx (show x < 1 by linarith))] with p hp
  intro j he
  rcases le_or_gt j 0 with hj | hj
  · linarith [show (j:ℝ) ≤ 0 by exact_mod_cast hj, hp.1]
  · linarith [show (1:ℝ) ≤ j by exact_mod_cast (show 1 ≤ j by omega), hp.2]

/-- Assemble the divided operator on the full weighted space. The fixed point
identity gives the second-order Stokes coefficient without division by e. -/
theorem analytic_pencil {α x : ℝ} {Y : ℂ → Data.Jet W} (ha : 0 < α) (hx : 0 < x)
    (hx' : x < 1/2) (hY : Germ α Y) (ν : ℝ) :
    ∃ F : FullPencil α x ν Y, ∀ z : ℂ, AnalyticAt ℂ F.M (0,z) := by
  obtain ⟨D₀,K₀,D,K,hbase,h⟩ := spectral_family ha hx hx' ν (x + wave α x)
  obtain ⟨hy,hy₀,he,hs⟩ := hY
  let g (p : Two) := (profileData α).G (Y p.1)
  have haM (z : ℂ) : AnalyticAt ℂ (fun p => second (D p) (K p) (g p)) (0,z) := by
    apply second_analytic (h z).1 (h z).2.1
    have hp : AnalyticAt ℂ (fun p : Two => p.1) (0,z) :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
    have hy' : AnalyticAt ℂ Y ((0,z) : Two).1 := hy
    have hcomp : AnalyticAt ℂ (fun p : Two => Y p.1) (0,z) := hy'.comp hp
    exact ((profileData α).analytic_G _).comp hcomp
  refine ⟨⟨tile D₀ 1 K₀, fun p => second (D p) (K p) (g p),
    fun z => ⟨_, (haM z).hasStrictFDerivAt⟩, base_apply hx hx' hbase, ?_, ?_⟩, haM⟩
  · intro z u j
    have h₀ := (h z).2.2.1
    have hd (v : W) := un_diag (h₀ v j).1
    have hk (v : W) := un_diag (h₀ v j).2
    simp only [second_apply, g, hy₀, un_add, un_sub, un_sm, hd, hk]
    apply Prod.ext <;> dsimp <;> ring
  intro z
  have ht : Tendsto (fun p : ℝ × ℂ => p.1) (𝓝 ((0:ℝ),z)) (𝓝 0) :=
    continuous_fst.tendsto _
  have htc : Tendsto (fun e : ℝ => (e:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto (0:ℝ)
  filter_upwards [(h z).2.2.2, ht.eventually hs, ht.eventually (htc.eventually he),
    pencil_near_zero hx hx' ν z] with p hp hsym hfix hq
  intro u j
  rw [residual ha Y p.1 hsym x ν p.2 u j (hq j)]
  rw [expanded (α := α) hfix j (fun v => hp v j)]

theorem full_pencil {α x : ℝ} {Y : ℂ → Data.Jet W} (ha : 0 < α) (hx : 0 < x)
    (hx' : x < 1/2) (hY : Germ α Y) (ν : ℝ) : Nonempty (FullPencil α x ν Y) := by
  obtain ⟨F,_⟩ := analytic_pencil ha hx hx' hY ν
  exact ⟨F⟩

end HPTBW.Paper
