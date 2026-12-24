import HPTBW.Analyticity.ThirdCollision.A3Branch

/-!
# A3 · Analytic branches for the third collision

The two normalized eigenpairs are followed along the family of paths
specified in `Statement`. The path choice is part of the conclusion.
-/

/-! Creedon–Deconinck–Trichtchenko, §5, p.12. Analytic continuations
of (25), (28), (29) with p=3, in a fixed Floquet chart. -/
noncomputable section
namespace HPTBW.A3
open Paper AllOp Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def radiusSq (a x b : ℝ) :=
  rad (slope a x x) (slope a x (x+3)) (leftV a x) (rightV a (x+3)) b

def gamma (a x b q : ℝ) : ℂ :=
  let w := rightV a (x+3);
  -((slope a x (x+3):ℂ) * (root (leftV a x) w b q - w*b))

/-- The two labels refer to the limiting scaled roots, not the sign of
the physical growth rate. At a zero of H the eigenvalues may coincide. -/
def Family (a x : ℝ) : Prop :=
  0 < radiusSq a x 0 ∧
  ∃ M H : ℝ → ℝ, AnalyticAt ℝ M 0 ∧ AnalyticAt ℝ H 0 ∧
    M 0 = -x + index x ∧ H 0 = 0 ∧
    ∀ b : ℝ, 0 < radiusSq a x b →
      let μ := fun e => M e - H e * b
      let q := Real.sqrt (radiusSq a x b)
      AnalyticAt ℝ μ 0 ∧ μ 0 = -x + index x ∧
      gamma a x b q ≠ gamma a x b (-q) ∧
      Solution a x μ H q (gamma a x b q) ∧
      Solution a x μ H (-q) (gamma a x b (-q))

def Statement : Prop := ∀ a : ℝ, 0 < a →
  let x := P3.loc a
  let μ := -x + index x
  let n : ℤ := -3-index x
  let m : ℤ := -index x
  (∃ S, Physical.Stokes a S) ∧ 0 < x ∧ wave a x + wave a (x+3) = 3 ∧
    Zone μ ∧ m-n = 3 ∧ (n:ℝ)+μ = -(x+3) ∧ (m:ℝ)+μ = -x ∧
    Paper.freq a x ≠ 0 ∧ Paper.freq a x = -Complex.I * Ω a 1 (n+μ) ∧
    Paper.freq a x = -Complex.I * Ω a (-1) (m+μ) ∧ Family a x

private theorem distinct {a x b q : ℝ} (hd : slope a x (x+3) ≠ 0) (hq : 0 < q) :
    gamma a x b q ≠ gamma a x b (-q) := by
  intro h
  unfold gamma root at h
  dsimp only at h
  have h' := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hd) (neg_injective h)
  have he := congrArg Complex.im h'
  simp [Complex.mul_im] at he
  linarith

theorem family {a x : ℝ} (ha : 0 < a) (hx : 0 < x)
    (hr : wave a x + wave a (x+3) = 3) (R : Reduction a x) : Family a x := by
  let A := block R.l 0
  let D := block R.r (-3)
  let B := block R.l (-3)
  have cross : Center.Crossing A D B (slope a x x) (slope a x (x+3))
      (leftV a x) (rightV a (x+3)) := by
    simpa using crossing (p:=3) ha hx (by norm_num) (by simpa using hr) R.l R.r
  have hA := block_real ha hx R.hY R.l R.l (.inl rfl) (.inl rfl)
  have hD := block_real ha hx R.hY R.r R.r (.inr rfl) (.inr rfl)
  have hB := block_real ha hx R.hY R.l R.r (.inl rfl) (.inr rfl)
  obtain ⟨z,y,j,s⟩ := cross.recenter hA hD hB
  let C := Center.shift z y B
  let H := coupling C
  have hH : AnalyticAt ℂ H 0 := coupling_an s.hC
  have h0 : H 0 = 0 := s.C0
  have hreal : ∀ᶠ e : ℝ in 𝓝 0, conj (H e) = H e := by
    have ht : Tendsto (fun e : ℝ => ((0:ℂ),e,(0:ℝ))) (𝓝 0) (𝓝 (0:Morse.Z)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
    filter_upwards [ht.eventually s.realC] with e h
    simpa only [Morse.rp,map_zero,Complex.ofReal_zero] using! h.symm
  have hM : AnalyticAt ℝ (floquet x y) 0 :=
    (analyticAt_const.add (real_an j.ay)).neg.add analyticAt_const
  have hM0 : floquet x y 0 = -x + index x := by simp [floquet,j.y0]
  have hh0 : realPart H 0 = 0 := by simp [realPart,h0]
  refine ⟨?_,floquet x y,realPart H,hM,real_an hH,hM0,hh0,?_⟩
  · simpa [radiusSq,rad] using neg_pos.mpr (one_div_neg.mpr cross.sign)
  intro b hb μ q
  have hq : 0 < q := Real.sqrt_pos.mpr hb
  have he : q^2 = radiusSq a x b := Real.sq_sqrt hb.le
  have both (r : ℝ) (hn : r ≠ 0) (hs : r^2 = radiusSq a x b) :
      Solution a x μ (realPart H) r (gamma a x b r) := by
    obtain ⟨t,g,hk,ht,hg⟩ := kernel (b:=b) s hn hs
    let Y (e : ℂ) := H e*b + y e
    have hY : AnalyticAt ℂ Y 0 := (hH.mul analyticAt_const).add j.ay
    have hY0 : Y 0 = 0 := by simp [Y,h0,j.y0]
    have hy : floquet x Y = μ := by
      funext e
      simp [μ,floquet,Y,realPart,Complex.mul_re]
      ring
    have hj : ∀ᶠ e : ℝ in 𝓝 0, conj (z e) = z e ∧ conj (Y e) = Y e ∧ conj (H e) = H e := by
      filter_upwards [j.real hA hD,hreal] with e h hc
      exact ⟨h.1,by simp [Y,hc,h.2],hc⟩
    have h := branch ha hx hr R j.az hY hH hk.1 hk.2.1 j.z0 hY0 h0 hk.2.2.1 hj hk.2.2.2
    rw [ht,hg,hy,show (root (leftV a x) (rightV a (x+3)) b r).im = r by
      simp [root]] at h
    exact h
  refine ⟨hM.sub ((real_an hH).mul analyticAt_const),by simp [μ,hM0,hh0],
    distinct (mul_ne_zero_iff.mp cross.sign.ne).2 hq,both q hq.ne' he,
    both (-q) (neg_ne_zero.mpr hq.ne') (by rw [neg_sq,he])⟩

/-- No spectral germ, nonvanishing coefficient or Stokes existence input. -/
theorem a3 : Statement := by
  intro a ha x μ n m
  obtain ⟨⟨hx,_⟩,he⟩ := P3.loc_spec ha
  have hr : wave a x + wave a (x+3) = 3 := sub_eq_zero.mp he
  obtain ⟨Y,hY⟩ := symmetric_germ ha
  change Germ a Y at hY
  obtain ⟨l,r,h⟩ := reconstruct ha hx hr hY
  obtain ⟨hz,hd,hn,hm,hne,hl,hr'⟩ := collision a x ha hx hr
  exact ⟨⟨Physical.decode (stokes a Y),(Physical.stokes_iff ha _).mpr
    (Physical.from_fourier ha (hY.branch ha))⟩,hx,hr,hz,hd,hn,hm,hne,hl,hr',
    family ha hx hr ⟨Y,hY,l,r,h⟩⟩

end HPTBW.A3
