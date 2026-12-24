import HPTBW.ArcMeasured
import HPTBW.ThreeBeta
import HPTBW.P3Signed

/-! Critical gap three. The maximum over the entire fixed physical
window and both endpoints come from the same joint Schur centre. -/
noncomputable section
namespace HPTBW.AllOp
open Filter Topology Set Paper
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

theorem measured_law {p n : ℕ} {a x B : ℝ} {Y : Five.YType}
    {l : Col p a x Y 0} {r : Col p a x Y (-(p:ℤ))}
    (ha : 0 < a) (hx : 0 < x) (hp : 1 < (p:ℝ)) (hY : Germ a Y) (h : Arc.Full l r)
    (s : Center.Crossing (block l 0) (block r (-(p:ℤ))) (block l (-(p:ℤ)))
      (slope a x x) (slope a x (x+p)) (leftV a x) (rightV a (x+p)))
    (ht : ∀ z y, Center.Joint (block l 0) (block r (-(p:ℤ))) z y →
      Tendsto (fun e => betaAt l z y e / e^n) (𝓝[≠] 0) (𝓝 B)) :
    Arc.Measured a x n B (halfWidth p a x B) ∧
    ∀ S, Physical.Stokes a S → GrowthLaw a x S n (scale a * (|B| * coefficient p a x)) := by
  obtain ⟨z,y,hj,G,hG,hM⟩ := s.attained
    (block_real ha hx hY l l (.inl rfl) (.inl rfl))
    (block_real ha hx hY r r (.inr rfl) (.inr rfl))
    (block_real ha hx hY l r (.inl rfl) (.inr rfl))
  have hb := ht z y hj
  refine ⟨Arc.measured_of_limit ha hx hY h s (slope_sum ha hx hp) hj hb,
    law_of_limit (l:=l) (r:=r) (z:=z) (y:=y) ha hY hG hM ?_ hb⟩
  intro S hS
  filter_upwards [h S hS,scalar_iff ha hx hY l r] with u hu he
  exact ⟨hu.1,he.trans hu.2.1⟩

theorem third_collision {a : ℝ} (ha : 0 < a) : General.loc (3:ℕ) a = P3.loc a := by
  symm
  apply (General.loc_iff (by norm_num : 1 < ((3:ℕ):ℝ)) ha (P3.loc_spec ha).1.1).mpr
  simpa [General.sumWave] using sub_eq_zero.mp (P3.loc_spec ha).2

def fifthRate := scale Five.starA *
  (|P3.b5 Five.starA| * coefficient 3 Five.starA (P3.loc Five.starA))

def fifthHalfWidth := halfWidth 3 Five.starA (P3.loc Five.starA) (P3.b5 Five.starA)

theorem fifthRate_eq : fifthRate = Five.rate Five.starA := by
  rw [fifthRate,abs_of_pos Five.star_fifth,coefficient,one_div,Real.sqrt_inv,
    Five.rate,P3.amplitude,div_eq_mul_inv (P3.b5 Five.starA)]
  norm_num [P3.product,P3.slope,slope]

theorem fifth_measured :
    Arc.Measured Five.starA (P3.loc Five.starA) 5 (P3.b5 Five.starA) fifthHalfWidth ∧
    ∀ S, Physical.Stokes Five.starA S → GrowthLaw Five.starA (P3.loc Five.starA) S 5 fifthRate := by
  have h := physical_reduction (p:=3) Five.star_pos (by norm_num)
  dsimp only at h
  rw [third_collision Five.star_pos] at h
  obtain ⟨_,Y,hY,l,r,he⟩ := h
  have hx := (P3.loc_spec Five.star_pos).1.1
  have hc := crossing (p:=3) Five.star_pos hx (by norm_num)
    (by simpa using sub_eq_zero.mp (P3.loc_spec Five.star_pos).2) l r
  exact measured_law (l:=l) (r:=r) Five.star_pos hx (by norm_num) hY he hc
    (fun _ _ hj => five_beta hY l r hc hj)

theorem third_measured {a : ℝ} (ha : 0 < a) (hx : 1/2 < P3.loc a) :
    Arc.Measured a (P3.loc a) 3 (P3.b3 a) (halfWidth 3 a (P3.loc a) (P3.b3 a)) ∧
    ∀ S, Physical.Stokes a S →
      GrowthLaw a (P3.loc a) S 3 (scale a * (|P3.b3 a| * coefficient 3 a (P3.loc a))) := by
  have h := physical_reduction (p:=3) ha (by norm_num)
  dsimp only at h
  rw [third_collision ha] at h
  obtain ⟨_,Y,hY,l,r,he⟩ := h
  have hx' := (P3.loc_spec ha).1.1
  have hc := crossing (p:=3) ha hx' (by norm_num)
    (by simpa using sub_eq_zero.mp (P3.loc_spec ha).2) l r
  exact measured_law (l:=l) (r:=r) ha hx' (by norm_num) hY he hc
    (fun _ _ hj => three_beta ha hx hY l r hc hj)

theorem sixth_measured :
    Arc.Measured Six.starA (P4.loc Six.starA) 6 (P4.b6 Six.starA)
      (halfWidth 4 Six.starA (P4.loc Six.starA) (P4.b6 Six.starA)) ∧
    ∀ S, Physical.Stokes Six.starA S → GrowthLaw Six.starA (P4.loc Six.starA) S 6 sixthRate := by
  have h := physical_reduction (p:=4) Six.star_pos (by norm_num)
  dsimp only at h
  rw [same_collision] at h
  obtain ⟨_,Y,hY,l,r,he⟩ := h
  have hx := lt_trans zero_lt_one Six.star_half.1
  have hc := crossing (p:=4) Six.star_pos hx (by norm_num)
    (by simpa using Six.fixed_depth.2.2.2.1) l r
  exact measured_law (l:=l) (r:=r) Six.star_pos hx (by norm_num) hY he hc
    (fun _ _ hj => six_beta hY l r hc hj)

theorem no_positive_cubic (S : Physical.Family) (hS : Physical.Stokes Five.starA S) :
    ¬ ∃ C, 0 < C ∧ GrowthLaw Five.starA (P3.loc Five.starA) S 3 C := by
  rintro ⟨C,hC,h⟩
  have hl := (third_measured Five.star_pos Five.star_half).2 S hS
  rw [Five.star_zero,abs_zero,zero_mul,mul_zero] at hl
  exact hC.ne (hl.unique h)

theorem fifth_isola :
    Five.starA ∈ Ioo P3.left P3.right ∧ 0 < Five.starA ∧
    Resonance 3 Five.starA (P3.loc Five.starA) ∧
    P3.b3 Five.starA = 0 ∧
    0.0534433 < P3.b5 Five.starA ∧ P3.b5 Five.starA < 0.0534442 ∧
    Arc.Isola Five.starA (P3.loc Five.starA) 5 (P3.b5 Five.starA) ∧
    Arc.Measured Five.starA (P3.loc Five.starA) 5 (P3.b5 Five.starA) fifthHalfWidth ∧
    0 < fifthHalfWidth ∧ 0 < fifthRate ∧ fifthRate = Five.rate Five.starA ∧
    (∃ S, Physical.Stokes Five.starA S) ∧
    (∀ S, Physical.Stokes Five.starA S →
      GrowthLaw Five.starA (P3.loc Five.starA) S 5 fifthRate ∧
      ¬ ∃ C, 0 < C ∧ GrowthLaw Five.starA (P3.loc Five.starA) S 3 C) ∧
    ∃ Λ : ℝ → ℂ,
      Tendsto Λ (𝓝 0) (𝓝 (Paper.freq Five.starA (P3.loc Five.starA))) ∧
      Tendsto (fun e => (Λ e).re / |e|^5) (𝓝[≠] 0) (𝓝 fifthRate) ∧
      ∀ S, Physical.Stokes Five.starA S → ∀ᶠ e in 𝓝[≠] (0:ℝ),
        Zone (Five.mu Five.starA Five.cStar e) ∧ 0 < (Λ e).re ∧
        Physical.MatrixEigen Five.starA (S.c e) (S.η e) (S.u e) (Five.mu Five.starA Five.cStar e) (Λ e) ∧
        Physical.Eigen Five.starA (S.c e) (S.η e) (S.u e) (Five.mu Five.starA Five.cStar e) (Λ e) := by
  obtain ⟨ha,hp,_,hz,hl,hu,_,hr,hs,Λ,ht,hrate,hΛ⟩ := Five.critical_instability
  have hc := physical_collision (p:=3) (by norm_num) hp
  rw [third_collision hp] at hc
  rw [← fifthRate_eq] at hr hrate
  obtain ⟨hm,hg⟩ := fifth_measured
  have hw : 0 < fifthHalfWidth := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := hm
    exact h.mpr Five.star_fifth.ne'
  exact ⟨ha,hp,hc,hz,hl,hu,hm.isola,hm,hw,hr,fifthRate_eq,hs,
    fun S hS => ⟨hg S hS,no_positive_cubic S hS⟩,Λ,ht,hrate,fun S hS => (hΛ S hS).1⟩

/-- Direct transfer from the isolated zero of the notebook's signed coefficient. -/
theorem isolated_fifth_isola {a : ℝ} (ha : a ∈ P3.Secant.window) (h : CDT.signedS3 a = 0) :
    Arc.Measured a (P3.loc a) 5 (P3.b5 a) (halfWidth 3 a (P3.loc a) (P3.b5 a)) ∧
    0 < Five.rate a ∧ (∃ S, Physical.Stokes a S) ∧
    ∀ S, Physical.Stokes a S → GrowthLaw a (P3.loc a) S 5 (Five.rate a) := by
  have hp : 0 < a := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1.18615) ha.1
  rw [(CDT.unique_A29 ha (CDT.notebook_A29 hp)).mp h, ← fifthRate_eq]
  exact ⟨fifth_measured.1, by rw [fifthRate_eq]; exact Five.rate_pos,
    Five.critical_instability.2.2.2.2.2.2.2.2.1,fifth_measured.2⟩

end HPTBW.AllOp
