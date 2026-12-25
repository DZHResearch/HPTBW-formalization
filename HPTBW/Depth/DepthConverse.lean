import HPTBW.Depth.DepthReality

/-! Conversely, projection of a two-dimensional kernel onto the two
retained surface coordinates must be onto. The bordered inverse therefore
recovers two exact null vectors, forcing every reduced entry to vanish. -/
noncomputable section
namespace HPTBW.Depth
open Filter Topology Paper AllOp
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable {T : WOp2}

private theorem kernel_inj (hi : IsUnit (border 3 T)) {v : W × W}
    (h : T v = 0) (h₀ : v.1 0 = 0) (h₃ : v.1 (-3) = 0) : v = 0 := by
  apply (ContinuousLinearMap.isUnit_iff_bijective.mp hi).1
  rw [map_zero]
  have he (j : ℤ) : pairAt (border 3 T v) j = (0,0) := by
    rw [border_at,h]
    split
    next hj =>
      rcases hj with rfl|rfl
      · exact Prod.ext rfl h₀
      · exact Prod.ext rfl h₃
    next => rfl
  refine Prod.ext (lp.ext ?_) (lp.ext ?_)
  · funext j
    exact congrArg Prod.fst (he j)
  · funext j
    exact congrArg Prod.snd (he j)

private theorem projection (hi : IsUnit (border 3 T)) (h : DoubleKernel T) (x y : ℂ) :
    ∃ v : W × W, T v = 0 ∧ v.1 0 = x ∧ v.1 (-3) = y := by
  obtain ⟨l,r,hl,hr,hind,_⟩ := h
  let A := l.1 0
  let B := r.1 0
  let C := l.1 (-3)
  let D := r.1 (-3)
  have comb (s t : ℂ) : T (s • l + t • r) = 0 := by simp [hl,hr]
  have inj (s t : ℂ) (h0 : s*A + t*B = 0) (h3 : s*C + t*D = 0) : s = 0 ∧ t = 0 :=
    hind s t (kernel_inj hi (comb s t) h0 h3)
  have hd : A*D - B*C ≠ 0 := by
    intro he
    obtain ⟨_,ha⟩ := inj B (-A) (by ring) (by linear_combination -he)
    obtain ⟨_,hc⟩ := inj D (-C) (by linear_combination he) (by ring)
    exact one_ne_zero (inj 1 0 (by simp [neg_eq_zero.mp ha]) (by simp [neg_eq_zero.mp hc])).1
  let s := (x*D-y*B)/(A*D-B*C)
  let t := (y*A-x*C)/(A*D-B*C)
  refine ⟨s • l + t • r,comb s t,?_,?_⟩
  · change s*A + t*B = x
    unfold s t
    simp only [div_eq_mul_inv]
    linear_combination x * mul_inv_cancel₀ hd
  · change s*C + t*D = y
    unfold s t
    simp only [div_eq_mul_inv]
    linear_combination y * mul_inv_cancel₀ hd

private theorem null_column (hi : IsUnit (border 3 T)) (h : DoubleKernel T)
    (k : ℤ) (hk : k = 0 ∨ k = -3) :
    T (Ring.inverse (border 3 T) (0,lp.single 1 k (wt k:ℂ))) = 0 := by
  let f : W := lp.single 1 k (wt k:ℂ)
  obtain ⟨v,hv,h0,h3⟩ := projection hi h (f 0) (f (-3))
  have he (j : ℤ) : pairAt (border 3 T v) j = ((0:ℂ),f j) := by
    rw [border_at,hv]
    split
    next hj =>
      rcases hj with rfl|rfl
      · exact Prod.ext rfl h0
      · exact Prod.ext rfl h3
    next hj =>
      have hn : j ≠ k := fun eq => hj (eq.symm ▸ hk)
      exact Prod.ext rfl (show (0:ℂ) = f j by simp [f,lp.single_apply,hn])
  have hm : border 3 T v = (0,f) := by
    refine Prod.ext (lp.ext ?_) (lp.ext ?_)
    · funext j
      exact congrArg Prod.fst (he j)
    · funext j
      exact congrArg Prod.snd (he j)
  change T (Ring.inverse (border 3 T) (0,f)) = 0
  rw [← hm]
  change T ((Ring.inverse (border 3 T) * border 3 T) v) = 0
  rw [Ring.inverse_mul_cancel _ hi]
  exact hv

theorem kernel_zero {a : ℝ} {Y : Plane → Data.Jet W} (ha : 0 < a) (hY : WaveFamily a Y) :
    ∀ᶠ w : Params in 𝓝 ((a,0),0), DoubleKernel (pencil Y w) →
      entry Y 0 0 w = 0 ∧ entry Y (-3) (-3) w = 0 ∧ entry Y 0 (-3) w = 0 := by
  filter_upwards [border_unit ha hY] with w hi h
  have vanish (k j : ℤ) (hk : k = 0 ∨ k = -3) : entry Y k j w = 0 := by
    have hv : pencil Y w (col Y k w) = 0 := null_column hi h k hk
    simp [entry,complexEntry,raw,hv,unpack]
  exact ⟨vanish 0 0 (.inl rfl),vanish (-3) (-3) (.inr rfl),vanish 0 (-3) (.inl rfl)⟩

theorem kernel_iff {a : ℝ} {Y : Plane → Data.Jet W} (ha : 0 < a) (hY : WaveFamily a Y) :
    ∀ᶠ w : Params in 𝓝 ((a,0),0), DoubleKernel (pencil Y w) ↔
      entry Y 0 0 w = 0 ∧ entry Y (-3) (-3) w = 0 ∧ entry Y 0 (-3) w = 0 := by
  filter_upwards [kernel_zero ha hY,double_kernel ha hY] with w h k
  exact ⟨h,fun e => k e.1 e.2.1 e.2.2⟩

end HPTBW.Depth
