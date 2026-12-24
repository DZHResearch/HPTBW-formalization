import HPTBW.Instability.Isola.P2Columns

/-!
# Identification of the two-mode residual

See `near` and `identify`.
-/

noncomputable section
open Filter Topology
namespace HPTBW.Paper.Moving.Symbols
open Island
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



variable {α x : ℝ} {Y : ℂ → Data.Jet W} (S : Symbols α x)
  (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2)
  (hr : wave α x + wave α (x+2) = 2) (hY : Germ α Y) (F : FullPencil α x 0 Y)

def scaled (e t : ℝ) := Island.Family.atScale ((e:ℂ),(t:ℂ))
def symOK (S : Symbols α x) (s : ℝ) : Prop := ∀ u : W, ∀ j : ℤ,
    S.R s u j = ((x-j-s:ℝ):ℂ)⁻¹ * u j ∧
    S.G s u j = (scaledK α (x-j-s):ℂ)*u j

theorem near : ∀ᶠ s : ℝ in 𝓝 0, S.symOK s := by
  simpa [symOK] using S.exactAt

private theorem w_add (a b : W) (j : ℤ) : (a+b) j = a j + b j := rfl
private theorem w_sub (a b : W) (j : ℤ) : (a-b) j = a j - b j := rfl
private theorem w_mul (z : ℂ) (b : W) (j : ℤ) : (z • b) j = z * b j := rfl
private theorem w_zero (j : ℤ) : (0:W) j = 0 := rfl

set_option maxHeartbeats 1000000 in
theorem identify (e t : ℝ) (z : ℂ) (u : W × W) (j : ℤ)
    (hs : S.symOK (t*e^2)) (hy : SymJet (Y e))
    (hfix : Y e = (e:ℂ) • (profileData α).G (Y e)) (hq : x-j-t*e^2 ≠ 0) :
    let f := S.family ha hx hx' hr hY F
    (linearized α (stokes α Y) e (-x+t*e^2) (emit α u) -
      (freq α x + (e:ℂ)^2*shift α z) • emit α u) j =
    (Complex.I * (scale α:ℂ) * ((x-j-t*e^2:ℝ):ℂ)) •
      emit α (f.pencil (scaled e t) ((e:ℂ)^2*z) u) j := by
  intro f
  let s : ℂ := ((x+wave α x:ℝ):ℂ)
  let p := scaled e t
  let a := time p
  have he : a = ((t*e^2:ℝ):ℂ) := by simp [a,p,scaled,Island.Family.atScale,time]; ring
  let D₀ := s • S.R 0 - 1
  let D := ((t:ℂ)*s) • dslope S.R 0 a + z • S.R a
  let K := (t:ℂ) • dslope S.G 0 a
  let g := (profileData α).G (Y e)
  have hb : F.T = tile D₀ 1 (S.G 0) := by
    have hb' (v : W) (i : ℤ) : D₀ v i = (((x+wave α x)/(x-i)-1:ℝ):ℂ)*v i ∧
        S.G 0 v i = (scaledK α (x-i):ℂ)*v i := by
      refine ⟨?_,(S.base _ _).2⟩
      change s * S.R 0 v i - v i = _
      rw [(S.base _ _).1]
      unfold s
      push_cast
      simp only [div_eq_mul_inv]
      ring
    exact ContinuousLinearMap.ext fun v => pairAt_ext fun i =>
      (F.base v i).trans (base_apply hx hx' hb' v i).symm
  have hop : f.pencil p ((e:ℂ)^2*z) u =
      (tile D₀ 1 (S.G 0) + (e:ℂ) • (fullN + (e:ℂ) • second D K g)) u := by
    change (F.T + (e:ℂ) • (fullN + ((e:ℂ)*t) • S.D p + (e:ℂ) • M α Y p) +
      ((e:ℂ)^2*z) • S.L p) u = _
    rw [hb]
    simp only [M,Symbols.D,L,D,K,second_apply,tile_apply,add_apply,smul_apply,zero_apply,
      zero_add,add_zero,g,a,s,show p.1 = (e:ℂ) from rfl]
    apply Prod.ext <;> apply lp.ext <;> funext i <;>
      simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,w_add,
        w_sub,w_mul,w_zero] <;> ring
  have hdiag (v : W) : (D₀+(e:ℂ)^2 • D) v j =
      ((s+(e:ℂ)^2*z)/((x-j-t*e^2:ℝ):ℂ)-1)*v j ∧
      (S.G 0+(e:ℂ)^2 • K) v j = (scaledK α (x-j-t*e^2):ℂ)*v j := by
    have hi : (e:ℂ)^2*t = a := by rw [he]; push_cast; ring
    have h1 : D₀+(e:ℂ)^2 • D = (s+(e:ℂ)^2*z) • S.R a - 1 := by
      unfold D₀ D
      apply ContinuousLinearMap.ext
      intro w
      apply lp.ext
      funext i
      have hi' := congrArg (fun T : WOp => T w i) (refl_slope S.R a)
      simp only [add_apply,smul_apply,w_add,w_mul] at hi'
      simp only [add_apply,smul_apply,sub_apply,w_add,w_mul,w_sub]
      rw [← hi',← hi]
      ring
    have h2 : S.G 0+(e:ℂ)^2 • K = S.G a := by
      unfold K
      rw [smul_smul,hi,refl_slope]
    rw [h1,h2,he]
    refine ⟨?_,(hs v j).2⟩
    change (s+(e:ℂ)^2*z)*S.R _ v j - v j = _
    rw [(hs v j).1]
    simp only [div_eq_mul_inv]
    ring
  rw [residual ha Y e hy x t z u j hq,hop,expanded (α := α) hfix j hdiag]

end HPTBW.Paper.Moving.Symbols
