import HPTBW.HigherOrder.Operator.SchurSlice

/-!
# Crossing slopes of the two modes

See `rightV` and `crossing`.
-/
noncomputable section
namespace HPTBW.AllOp
open Filter Topology Paper Five Morse
set_option maxHeartbeats 1000000
variable {p : ℕ} {a x : ℝ} {Y : YType} {k : ℤ}

def slope (a x q : ℝ) := 2*(1-(x+wave a x)/q)/q
def drift (a x q : ℝ) := deriv (scaledK a) q - ((x+wave a x)/q)*slope a x q

private theorem dz_flat {q : ℝ} (_hq : 0 < q) (a x : ℝ) :
    HasDerivAt (fun z => flat a x q z 0) (slope a x q) 0 := by
  have e := (((hasDerivAt_id' (0:ℝ)).const_add (x+wave a x)).div_const q).const_sub 1
  have h := (e.pow 2).const_sub (scaledK a q)
  simp only [flat,add_zero,slope]
  convert h using 1
  norm_num
  ring

private theorem dy_flat {q : ℝ} (hq : 0 < q) (ha : 0 < a) (x : ℝ) :
    HasDerivAt (fun y => flat a x q 0 y) (drift a x q) 0 := by
  have hq' := (hasDerivAt_id' (0:ℝ)).const_add q
  have he := ((hasDerivAt_const (0:ℝ) (x+wave a x)).div hq' (by simpa using hq.ne')).const_sub 1
  have hk := ((differentiable_scaledK ha (show q+0 ≠ 0 by simpa using hq.ne')).hasDerivAt.comp 0 hq')
  have h := hk.sub (he.pow 2)
  simp only [flat,add_zero,drift,slope]
  convert h using 1
  · rfl
  · norm_num; ring

theorem partials (ha : 0 < a) (c : Col p a x Y k) {j : ℤ} (hj : 0 < x-j)
    (hr : j = 0 ∨ j = -(p:ℤ)) :
    block c j 0 = (if j = k then (flat a x (x-j) 0 0:ℂ) else 0) ∧
    dz (block c j) 0 = (if j = k then (slope a x (x-j):ℂ) else 0) ∧
    Center.dy (block c j) = (if j = k then (drift a x (x-j):ℂ) else 0) := by
  have e := flat_block ha c hj hr
  have h0 := e.self_of_nhds
  simp only [Prod.fst_zero,Prod.snd_zero,Complex.ofReal_zero] at h0
  refine ⟨h0,?_,?_⟩
  · have h := dz_slice (p:=0) (z:=0) (block_an c hj)
    have h' : HasDerivAt (fun t : ℝ => block c j (t,0,0)) (dz (block c j) 0) 0 := by
      have hh : HasDerivAt (fun t : ℂ => block c j (t,0,0)) (dz (block c j) 0) ((0:ℝ):ℂ) := by
        rw [Complex.ofReal_zero]; exact h
      exact hh.comp_ofReal
    have ht : Tendsto (fun z : ℝ => (z,(0:ℝ))) (𝓝 0) (𝓝 0) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    apply h'.unique
    split
    · next he =>
      apply (dz_flat hj a x).ofReal_comp.congr_of_eventuallyEq
      filter_upwards [ht.eventually e] with t h
      simpa [he] using h
    · next he =>
      apply (hasDerivAt_const _ (0:ℂ)).congr_of_eventuallyEq
      filter_upwards [ht.eventually e] with t h
      simpa [he] using h
  · have h := Center.Joint.slice_y (block_an c hj)
    have h' : HasDerivAt (fun t : ℝ => block c j (0,0,t)) (Center.dy (block c j)) 0 := by
      have hh : HasDerivAt (fun t : ℂ => block c j (0,0,t)) (Center.dy (block c j)) ((0:ℝ):ℂ) := by
        rw [Complex.ofReal_zero]; exact h
      exact hh.comp_ofReal
    have ht : Tendsto (fun y : ℝ => ((0:ℝ),y)) (𝓝 0) (𝓝 0) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    apply h'.unique
    split
    · next he =>
      apply (dy_flat hj ha x).ofReal_comp.congr_of_eventuallyEq
      filter_upwards [ht.eventually e] with t h
      simpa [he] using h
    · next he =>
      apply (hasDerivAt_const _ (0:ℂ)).congr_of_eventuallyEq
      filter_upwards [ht.eventually e] with t h
      simpa [he] using h

def leftV (a x : ℝ) := 1 + deriv (wave a) x
def rightV (a x : ℝ) := 1 - deriv (wave a) x

theorem crossing (ha : 0 < a) (hx : 0 < x) (hp : 1 < (p:ℝ))
    (hr : wave a x + wave a (x+p) = p)
    (l : Col p a x Y 0) (r : Col p a x Y (-(p:ℤ))) :
    Center.Crossing (block l 0) (block r (-(p:ℤ))) (block l (-(p:ℤ)))
      (slope a x x) (slope a x (x+p)) (leftV a x) (rightV a (x+p)) := by
  have hy : 0 < x+(p:ℝ) := by linarith
  have ho : 0 < x-((0:ℤ):ℝ) := by simpa
  have ht : 0 < x-(Int.cast (-(p:ℤ)) : ℝ) := by simpa
  have hne : (-(p:ℤ)) ≠ 0 := by
    have : 1 < p := by exact_mod_cast hp
    omega
  have L := partials ha l ho (.inl rfl)
  have R := partials (j:=-(p:ℤ)) ha r ht (.inr rfl)
  have B := partials (j:=-(p:ℤ)) ha l ht (.inr rfl)
  have hq : x - (Int.cast (-(p:ℤ)) : ℝ) = x + p := by push_cast; ring
  rw [hq,ite_eq_left rfl,ite_eq_left rfl,ite_eq_left rfl] at R
  rw [hq,ite_eq_right hne,ite_eq_right hne,ite_eq_right hne] at B
  simp only [ite_true,Int.cast_zero,sub_zero] at L
  have he : x+wave a x = (x+p)-wave a (x+p) := by linarith
  have hh (q : ℝ) (h : 0 < q) : scaledK a q = (wave a q / q)^2 := by
    rw [div_pow,wave_sq ha h,scaledK]
    have := tanh_pos ha
    field_simp
  have hL : drift a x x = -slope a x x * leftV a x := by
    unfold drift slope leftV
    field_simp
    linarith only [dispersion_derivative ha hx]
  have hR : drift a x (x+p) = -slope a x (x+p) * rightV a (x+p) := by
    unfold drift slope rightV
    rw [he]
    field_simp
    linarith only [dispersion_derivative ha hy]
  refine ⟨block_an l ho,block_an r ht,block_an l ht,?_,?_,B.1,L.2.1,R.2.1,B.2.1,
    ?_,?_,B.2.2,?_,?_⟩
  · rw [L.1,flat,add_zero,add_zero,hh _ hx]
    push_cast
    have := Complex.ofReal_ne_zero.mpr hx.ne'
    field_simp
    ring
  · rw [R.1,flat,add_zero,add_zero,hh _ hy,he]
    have h : (wave a (x+p)/(x+p))^2 - (1-(x+p-wave a (x+p))/(x+p))^2 = 0 := by
      field_simp; ring
    rw [h,Complex.ofReal_zero]
  · rw [L.2.2,L.2.1,hL]; push_cast; rfl
  · rw [R.2.2,R.2.1,hR]; push_cast; rfl
  · apply mul_neg_of_neg_of_pos
    · apply div_neg_of_neg_of_pos _ hx
      apply mul_neg_of_pos_of_neg (by norm_num)
      rw [sub_neg,lt_div_iff₀ hx]
      linarith [wave_pos ha hx]
    · apply div_pos _ hy
      apply mul_pos (by norm_num)
      rw [sub_pos,div_lt_iff₀ hy]
      linarith [wave_pos ha hy]
  · unfold leftV rightV
    linarith [wave_deriv_pos ha hx,wave_deriv_pos ha hy]

end HPTBW.AllOp
