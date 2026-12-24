import HPTBW.ArcMain

/-! Recover the exact transverse scale hidden by the existential in
`Arc.Isola`. Both endpoints and the full width refer to the same two
graphs in the physical Bloch window. -/
noncomputable section
namespace HPTBW.Arc
open Filter Topology Set Island Morse AllOp Paper
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

def axisScale (a d v w : ℝ) := Real.sqrt (-(a*d)*(v-w)^2/4)

private theorem measured_axis {P R B K : Discriminant.Scalar} {m M : Field2} {b : ℝ → ℝ} {v w : ℝ}
    (s : Discriminant.Reduction P R B K m M b v w) :
    Nonempty (Axis b M (axisScale (Discriminant.dz P Discriminant.O)
      (Discriminant.dz R Discriminant.O) v w)) := by
  obtain ⟨U,V,H,au,av,ah,hu,hv,hh,eq⟩ := s.expansion
  have hH : 0 < H 0 := by
    rw [show (0:Plane) = Discriminant.O from rfl,hh]
    exact div_pos (mul_pos (neg_pos.mpr s.sign) (sq_pos_of_ne_zero (sub_ne_zero.mpr s.split)))
      (by norm_num)
  let g : Field2 := fun p => V p/(2*H p)
  let c : Field2 := Peak.cap U V H
  have hc : c 0 = 1 := by simp [c,Peak.cap,show U 0 = 1 from hu,show V 0 = 0 from hv]
  have ag : AnalyticAt ℝ g 0 :=
    av.div (analyticAt_const.mul ah) (mul_ne_zero (by norm_num) hH.ne')
  have ac : AnalyticAt ℝ c 0 :=
    au.add ((av.pow 2).div (analyticAt_const.mul ah) (mul_ne_zero (by norm_num) hH.ne'))
  have hc0 : 0 < c 0 := hc.symm ▸ zero_lt_one
  let q : Field2 := fun p => Real.sqrt (H p/c p)
  have aq : AnalyticAt ℝ q 0 := (analytic_sqrt (div_pos hH hc0)).comp
    (f := fun p => H p/c p) (ah.div ac hc0.ne')
  let F : Field2 := fun p => (p.2 - b p.1 * g p)*q p
  have ab : AnalyticAt ℝ (fun p : Plane => b p.1) 0 := s.analytic_b.comp (f := Prod.fst) analyticAt_fst
  have af : AnalyticAt ℝ F 0 := (analyticAt_snd.sub (ab.mul ag)).mul aq
  have hq0 : q 0 = axisScale (Discriminant.dz P Discriminant.O)
      (Discriminant.dz R Discriminant.O) v w := by
    unfold q axisScale
    rw [hc,div_one,show H 0 = _ from hh]
  rw [← hq0]
  refine ⟨⟨F,af,by simp [F,s.b0],?_,Real.sqrt_pos.mpr (div_pos hH hc0),
    ⟨g,q,ag.continuousAt,aq.continuousAt,by simp [g,show V 0 = 0 from hv],rfl,fun _ => rfl⟩,?_⟩⟩
  · have hq : DifferentiableAt ℝ (fun t => q (0,t)) (0:ℝ) :=
      (aq.comp (f := fun t => (0,t)) (analyticAt_const.prod analyticAt_id)).differentiableAt
    rw [show sectionAt F 0 = fun t => t*q (0,t) by ext; simp [sectionAt,F,s.b0]]
    simpa using! (hasDerivAt_id' (0:ℝ)).mul hq.hasDerivAt
  filter_upwards [eq,ah.continuousAt.eventually (lt_mem_nhds hH),
    ac.continuousAt.eventually (lt_mem_nhds hc0)] with p he hp hcp
  have hq : q p ^ 2 = H p / c p := Real.sq_sqrt (div_pos hp hcp).le
  have hd : M p = (F p ^ 2 - b p.1 ^ 2)*c p := by
    unfold F
    rw [mul_pow,hq]
    have hcp' := hcp.ne'
    have h₁ : ((p.2-b p.1*g p)^2*(H p/c p)-b p.1^2)*c p =
        (p.2-b p.1*g p)^2 * H p - b p.1^2*c p := by field_simp
    rw [h₁,← neg_neg (M p),he]
    unfold Peak.disc g c Peak.cap
    field_simp
    ring
  have hneg (x : ℝ) : x * c p < 0 ↔ x < 0 := by
    simpa using (mul_lt_mul_iff_left₀ hcp (b := x) (c := 0))
  rw [hd,hneg,sub_neg,sq_lt_sq,mul_eq_zero,
    or_iff_left hcp.ne',sub_eq_zero,sq_eq_sq_iff_abs_eq_abs]
  exact ⟨Iff.rfl,Iff.rfl⟩

private theorem measured_chart {A D C : Center.Entry} {a d v w : ℝ}
    (s : Center.Centered A D C a d v w) (hv : 0 < v+w) :
    0 < axisScale a d v w ∧ ∃ j : Chart (Center.det A D C) (Center.beta C) (axisScale a d v w),
      Simple j.u j.interval.lo j.interval.hi := by
  obtain ⟨m,H,R,ψ,h⟩ := s.toCrossing.normal
  have r := s.reduction h
  have he := measured_axis r
  rw [Center.restr_z s.hA,Center.restr_z s.hD,s.Az,s.Dz,Complex.ofReal_re,Complex.ofReal_re] at he
  obtain ⟨axis⟩ := he
  obtain ⟨i⟩ := axis.band r.analytic_b r.b0
  have ha := s.toCrossing.analytic_det
  exact ⟨axis.pos,⟨_,i,_,_,h.upper_lim,h.lower_lim,
    branches h ha s.reflects (neg_pos.mpr s.sign) i,h.exhaust ha s.reflects⟩,
    simple h ha s.reflects (neg_pos.mpr s.sign) i (mixed s.toCrossing hv)⟩

def Measured (a x : ℝ) (n : ℕ) (B W : ℝ) : Prop :=
  ∃ (A D lo hi : ℝ → ℝ) (u v : Plane → ℂ),
    AnalyticAt ℝ A 0 ∧ AnalyticAt ℝ D 0 ∧ A 0 = 0 ∧ D 0 = 0 ∧
    Tendsto u (𝓝 0) (𝓝 0) ∧ Tendsto v (𝓝 0) (𝓝 0) ∧
    Simple u lo hi ∧
    0 ≤ W ∧ (0 < W ↔ B ≠ 0) ∧
    Tendsto (fun e => lo e/|e|^n) (𝓝[≠] 0) (𝓝 (-W)) ∧
    Tendsto (fun e => hi e/|e|^n) (𝓝[≠] 0) (𝓝 W) ∧
    Tendsto (fun e => (hi e - lo e)/|e|^n) (𝓝[≠] 0) (𝓝 (2*W)) ∧
    (B ≠ 0 → ∀ᶠ e in 𝓝[≠] (0:ℝ), lo e < hi e) ∧
    ∀ S, Physical.Stokes a S →
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ e in 𝓝 (0:ℝ),
        Window a x S A D lo hi u v r δ e ∧
        Loop (lo e) (hi e) (graph a x (S.c e) (A e) e u) (graph a x (S.c e) (A e) e v)

variable {p : ℕ} {a x : ℝ} {Y : Five.YType}
    {l : Col p a x Y 0} {r : Col p a x Y (-(p:ℤ))}

theorem Measured.isola {n : ℕ} {B W : ℝ} (h : Measured a x n B W) : Isola a x n B := by
  obtain ⟨A,D,lo,hi,u,v,ha,hd,hA,hD,hu,hv,hs,hw,hp,hl,hr,_,ho,he⟩ := h
  exact ⟨A,D,lo,hi,u,v,W,ha,hd,hA,hD,hu,hv,hs,hw,hp,hl,hr,ho,he⟩

theorem measured_of_limit {z y : ℂ → ℂ} {n : ℕ} {B : ℝ} {a₀ d v w : ℝ}
    (ha : 0 < a) (hx : 0 < x) (hY : Germ a Y) (h : Full l r)
    (s : Center.Crossing (block l 0) (block r (-(p:ℤ))) (block l (-(p:ℤ))) a₀ d v w)
    (hv : 0 < v+w)
    (hj : Center.Joint (block l 0) (block r (-(p:ℤ))) z y)
    (ht :
      Tendsto (fun e => betaAt l z y e / e^n) (𝓝[≠] 0) (𝓝 B)) :
    Measured a x n B (|B| / axisScale a₀ d v w) := by
  have hL := block_real ha hx hY l l (.inl rfl) (.inl rfl)
  have hR := block_real ha hx hY r r (.inr rfl) (.inr rfl)
  have hC := block_real ha hx hY l r (.inl rfl) (.inr rfl)
  have hs : Center.Centered (Center.shift z y (block l 0))
      (Center.shift z y (block r (-(p:ℤ)))) (Center.shift z y (block l (-(p:ℤ)))) a₀ d v w :=
    ⟨hj.crossing s,hj.reflects_shift hL hR hL,hj.reflects_shift hL hR hR,
      hj.reflects_shift hL hR hC,by simpa [Center.shift,Center.offset] using hj.eqn⟩
  obtain ⟨hL,j,hi⟩ := measured_chart hs hv
  obtain ⟨h₁,h₂⟩ := j.interval.limits n B ht
  refine ⟨realPart z,realPart y,j.interval.lo,j.interval.hi,j.u,j.v,
    real_an hj.az,real_an hj.ay,by simp [realPart,hj.z0],by simp [realPart,hj.y0],
    j.up,j.dn,hi,by positivity,by rw [div_pos_iff_of_pos_right hL,abs_pos],
    by rwa [← neg_div] ,h₂,?_,?_,?_⟩
  · simpa only [← sub_div,neg_div,sub_neg_eq_add,← two_mul] using (h₂.sub h₁)
  · intro hB
    filter_upwards [ht.eventually_ne hB,j.interval.open_iff.filter_mono nhdsWithin_le_nhds]
      with e hn he
    exact he.2.mpr fun h0 => hn (by rw [show betaAt l z y e = 0 from h0,zero_div])
  · intro S hS
    filter_upwards [windows j ha hS (matching ha hx hY h hS hj)] with r hr
    filter_upwards [hr] with δ hδ
    filter_upwards [hδ,hi] with e hw hs
    exact ⟨hw,hw.loop ha hs⟩

end HPTBW.Arc

namespace HPTBW.AllOp

def halfWidth (p : ℕ) (a x B : ℝ) :=
  |B| / Arc.axisScale (slope a x x) (slope a x (x+p)) (leftV a x) (rightV a (x+p))

end HPTBW.AllOp
