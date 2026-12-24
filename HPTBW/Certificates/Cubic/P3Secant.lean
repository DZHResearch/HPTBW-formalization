import HPTBW.Certificates.Cubic.P3Location

/-! Interval rules for divided differences. A witness c describes the
actual difference even when the inputs coincide. No derivative of the
implicitly determined collision location is presupposed. -/
noncomputable section
open Set
namespace HPTBW.P3.Secant

abbrev R (x : ℝ) (l h : ℤ) := Bound univ (fun _ => x) l h

structure J (t x y : ℝ) (l h r s : ℤ) : Prop where
  fst : R x l h
  snd : R y l h
  delta : ∃ c, R c r s ∧ y - x = c * t

variable {x y t u v : ℝ} {l h r s i j k m : ℤ}

theorem pair (a : R x l h) (b : R y l h) : J (y-x) x y l h D D :=
  ⟨a,b,1,by simpa [R] using num univ 1,by ring⟩

theorem cst (t : ℝ) (a : R x l h) : J t x x l h 0 0 :=
  ⟨a,a,0,by simpa [R] using num univ 0,by ring⟩

theorem cint (t : ℝ) (n : ℤ) : J t (n:ℝ) (n:ℝ) (D*n) (D*n) 0 0 := cst t (num univ n)

theorem sum (a : J t x y l h r s) (b : J t u v i j k m) (p q d e : ℤ)
    (val : ∀ {w z}, R w l h → R z i j → R (w + z) p q)
    (der : ∀ {w z}, R w r s → R z k m → R (w + z) d e) :
    J t (x+u) (y+v) p q d e := by
  obtain ⟨f,hf,ef⟩ := a.delta
  obtain ⟨g,hg,eg⟩ := b.delta
  exact ⟨val a.fst b.fst,val a.snd b.snd,_,der hf hg,by linarith⟩

theorem prod (a : J t x y l h r s) (b : J t u v i j k m) (p q d e : ℤ)
    (val : ∀ {w z}, R w l h → R z i j → R (w * z) p q)
    (der : ∀ {w z f g}, R w l h → R z i j → R f r s → R g k m → R (w*g + f*z) d e) :
    J t (x*u) (y*v) p q d e := by
  obtain ⟨f,hf,ef⟩ := a.delta
  obtain ⟨g,hg,eg⟩ := b.delta
  refine ⟨val a.fst b.fst,val a.snd b.snd,_,der a.fst b.snd hf hg,?_⟩
  rw [show y = x+f*t by linarith, show v = u+g*t by linarith]
  ring

theorem minus (a : J t x y l h r s) (p q d e : ℤ)
    (val : ∀ {w}, R w l h → R (-w) p q)
    (der : ∀ {f}, R f r s → R (-f) d e) :
    J t (-x) (-y) p q d e := by
  obtain ⟨f,hf,ef⟩ := a.delta
  exact ⟨val a.fst,val a.snd,_,der hf,by linarith⟩

theorem nz (a : R x l h) (hl : 0 < l ∨ h < 0) : x ≠ 0 := by
  rcases hl with h | h
  · exact (pos a h 0 trivial).ne'
  · exact (negative a h 0 trivial).ne

theorem inv (a : J t x y l h r s) (p q d e : ℤ)
    (nz' : 0 < l ∨ h < 0)
    (val : ∀ {w}, R w l h → R w⁻¹ p q)
    (der : ∀ {w z f}, R w p q → R z p q → R f r s → R (-(w*z*f)) d e) :
    J t x⁻¹ y⁻¹ p q d e := by
  obtain ⟨f,hf,ef⟩ := a.delta
  have hx := nz a.fst nz'
  have hy := nz a.snd nz'
  refine ⟨val a.fst,val a.snd,_,der (val a.fst) (val a.snd) hf,?_⟩
  field_simp
  linarith

theorem sqrt (a : J t x y l h r s) (p q d e : ℤ)
    (hl : 0 < l)
    (val : ∀ {w}, R w l h → R (Real.sqrt w) p q)
    (der : ∀ {w z f}, R w p q → R z p q → R f r s → R (f * (w+z)⁻¹) d e) :
    J t (Real.sqrt x) (Real.sqrt y) p q d e := by
  obtain ⟨f,hf,ef⟩ := a.delta
  have hx : 0 < x := pos a.fst hl 0 trivial
  have hy : 0 < y := pos a.snd hl 0 trivial
  refine ⟨val a.fst,val a.snd,_,der (val a.fst) (val a.snd) hf,?_⟩
  have hz : 0 < Real.sqrt x + Real.sqrt y := by positivity
  field_simp
  linarith [Real.sq_sqrt hx.le,Real.sq_sqrt hy.le]

private theorem thStep (a : R x l h) (b : R y l h) (hxy : x < y) :
    ∃ w, R w l h ∧ Real.tanh y - Real.tanh x =
      (1 - Real.tanh w ^ 2) * (y-x) := by
  obtain ⟨w,hw,he⟩ := exists_hasDerivAt_eq_slope Real.tanh (fun r => 1 - Real.tanh r ^ 2)
    hxy continuous_tanh.continuousOn (fun r _ => hasDerivAt_tanh r)
  refine ⟨w,⟨continuousOn_const,fun _ _ => ?_⟩,((eq_div_iff (sub_pos.mpr hxy).ne').mp he).symm⟩
  exact ⟨(a.spec 0 trivial).1.trans (mul_le_mul_of_nonneg_left hw.1.le dp.le),
    (mul_le_mul_of_nonneg_left hw.2.le dp.le).trans (b.spec 0 trivial).2⟩

theorem tanh (a : J t x y l h r s) (p q d e : ℤ)
    (val : ∀ {w}, R w l h → R (Real.tanh w) p q)
    (der : ∀ {w f}, R w p q → R f r s → R (((1:ℤ) + -(w*w)) * f) d e) :
    J t (Real.tanh x) (Real.tanh y) p q d e := by
  obtain ⟨f,hf,ef⟩ := a.delta
  have hm : ∃ w, R w l h ∧ Real.tanh y - Real.tanh x =
      (1 - Real.tanh w ^ 2) * (y-x) := by
    rcases lt_trichotomy x y with h|h|h
    · exact thStep a.fst a.snd h
    · exact ⟨x,a.fst,by rw [h]; ring⟩
    · obtain ⟨w,hw,he⟩ := thStep a.snd a.fst h
      exact ⟨w,hw,by linarith⟩
  obtain ⟨w,hw,he⟩ := hm
  refine ⟨val a.fst,val a.snd,_,der (val hw) hf,?_⟩
  rw [he,ef]
  push_cast
  ring

theorem implicit {a b : ℝ} {F : ℝ → ℝ → ℝ}
    (L : R x i j) (H : R y i j) (ha : F a x = 0) (hb : F b y = 0)
    (A : J (b-a) (F a x) (F b x) l h r s)
    {i' j' : ℤ} (X : J (y-x) (F b x) (F b y) i' j' k m)
    (d e : ℤ) (hk : 0 < k)
    (der : ∀ {f g}, R f r s → R g k m → R (-f * g⁻¹) d e) :
    J (b-a) x y i j d e := by
  obtain ⟨f,hf,ef⟩ := A.delta
  obtain ⟨g,hg,eg⟩ := X.delta
  have gn := nz hg (.inl hk)
  refine ⟨L,H,_,der hf hg,?_⟩
  field_simp
  linarith

theorem thbox {I : Set ℝ} {f : ℝ → ℝ} {r' s' : ℤ} (a : Bound I f l h)
    (L : R (Real.tanh (scaled l)) r s) (H : R (Real.tanh (scaled h)) r' s') :
    Bound I (fun z => Real.tanh (f z)) r s' := by
  refine ⟨continuous_tanh.comp_continuousOn a.cont, fun z hz => ?_⟩
  obtain ⟨hl,hh⟩ := a.spec z hz
  rw [mul_comm] at hl hh
  have u : scaled l ≤ f z := (div_le_iff₀ dp).mpr hl
  have v : f z ≤ scaled h := (le_div_iff₀ dp).mpr hh
  exact ⟨(L.spec 0 trivial).1.trans (mul_le_mul_of_nonneg_left (tanh_strictMono.monotone u) dp.le),
    (mul_le_mul_of_nonneg_left (tanh_strictMono.monotone v) dp.le).trans (H.spec 0 trivial).2⟩

end HPTBW.P3.Secant

