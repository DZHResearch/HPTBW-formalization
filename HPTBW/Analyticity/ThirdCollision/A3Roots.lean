import HPTBW.Analyticity.ThirdCollision.A3Scale

/-!
# Reduced roots and kernel vectors for the third collision

See `Kernel` and `kernel`.
-/

noncomputable section
namespace HPTBW.A3
open Filter Topology Morse Center
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

def rad (a d v w b : ℝ) := -(1/(a*d)) - ((v-w)*b/2)^2
def mid (v w b : ℝ) := (v+w)*b/2
def root (v w b q : ℝ) : ℂ := (mid v w b:ℂ) + Complex.I*q

def Kernel (A D C : Entry) (b : ℂ) (t g : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ t 0 ∧ AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧
    ∀ᶠ e in 𝓝 (0:ℂ), let u := path C b (e,t e)
      g e * A u + C u = 0 ∧ g e * C u + D u = 0

private theorem solve {L R B : P → ℂ} {a d v w b q : ℝ}
    (had : a*d < 0) (hq : q ≠ 0) (hs : q^2 = rad a d v w b)
    (hL : AnalyticAt ℂ L (0,root v w b q)) (hR : AnalyticAt ℂ R (0,root v w b q))
    (hB : AnalyticAt ℂ B (0,root v w b q))
    (h0 : ∀ᶠ u in 𝓝 (root v w b q), L (0,u) = a*(u-v*b) ∧
      R (0,u) = d*(u-w*b) ∧ B (0,u) = 1) :
    ∃ t : ℂ → ℂ, AnalyticAt ℂ t 0 ∧ t 0 = root v w b q ∧
    ∀ᶠ e in 𝓝 (0:ℂ), L (e,t e)*R (e,t e) - B (e,t e)^2 = 0 := by
  let z := root v w b q
  let F (p : P) := L p * R p - B p^2
  have hn : (a:ℂ)*d ≠ 0 := by exact_mod_cast had.ne
  have hi : (q:ℂ)^2 = -(1/((a:ℂ)*d)) - (((v:ℂ)-w)*b/2)^2 := by
    unfold rad at hs
    exact_mod_cast hs
  have eq : (fun u => F (0,u)) =ᶠ[𝓝 z] fun u =>
      ((a:ℂ)*d)*((u-(mid v w b:ℂ))^2+(q:ℂ)^2) := by
    filter_upwards [h0] with u h
    simp only [F,h.1,h.2.1,h.2.2,hi,mid]
    push_cast
    obtain ⟨ha,hd⟩ := mul_ne_zero_iff.mp hn
    field_simp
    ring
  have hz : F (0,z) = 0 := by
    rw [eq.eq_of_nhds]
    simp [z,root,add_sub_cancel_left,mul_pow,Complex.I_sq]
  have hd := ((((hasDerivAt_id' z).sub_const (mid v w b:ℂ)).pow 2).add_const
    ((q:ℂ)^2)).const_mul ((a:ℂ)*d)
  have hn' : z - (mid v w b:ℂ) ≠ 0 := by
    simpa [z,root] using mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hq)
  obtain ⟨t,ht,ht0,ht',_⟩ := analyticRoot_slice F z _ (by
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
    exact mul_ne_zero hn (mul_ne_zero (by norm_num) hn')) hz
    ((hL.mul hR).sub (hB.pow 2)) (hd.congr_of_eventuallyEq eq)
  exact ⟨t,ht,ht0,ht'⟩

theorem kernel {A D C : Entry} {a d v w b q : ℝ}
    (s : Centered A D C a d v w) (hq : q ≠ 0) (hs : q^2 = rad a d v w b) :
    ∃ t g : ℂ → ℂ, Kernel A D C b t g ∧ t 0 = root v w b q ∧
      g 0 = -((d:ℂ)*(root v w b q-w*b)) := by
  let u := root v w b q
  obtain ⟨L,hL,eL,zL⟩ := scaled (s:=0) s.hA s.hC s.C0
    (s.eqn.mono fun e h => by rw [h.1,mul_zero]) b u
  obtain ⟨R,hR,eR,zR⟩ := scaled (s:=0) s.hD s.hC s.C0
    (s.eqn.mono fun e h => by rw [h.2,mul_zero]) b u
  obtain ⟨B,hB,eB,zB⟩ := scaled (s:=1) s.hC s.hC s.C0
    (.of_forall fun e => (mul_one _).symm) b u
  have h0 : ∀ᶠ t in 𝓝 u, L (0,t) = a*(t-v*b) ∧ R (0,t) = d*(t-w*b) ∧ B (0,t) = 1 := by
    filter_upwards [zL,zR,zB] with t l r c
    rw [l,r,c,s.Ay,s.Dy,s.Cy,s.Az,s.Dz,s.Cz]
    exact ⟨by ring,by ring,by ring⟩
  obtain ⟨t,ht,ht0,he⟩ := solve s.sign hq hs hL hR hB h0
  let i (e : ℂ) := (e,t e)
  have hi : AnalyticAt ℂ i 0 := analyticAt_id.prod ht
  have hi0 : i 0 = (0,u) := Prod.ext rfl ht0
  have hb : B (i 0) = 1 := hi0.symm ▸ h0.self_of_nhds.2.2
  have hn : B (i 0) ≠ 0 := hb ▸ one_ne_zero
  have hr : R (i 0) ≠ 0 := by
    have h : L (i 0)*R (i 0) - B (i 0)^2 = 0 := he.self_of_nhds
    intro hh
    simp [hb,hh] at h
  refine ⟨t,fun e => -R (i e) / B (i e),⟨ht,(hR.comp_of_eq hi hi0).neg.div
    (hB.comp_of_eq hi hi0) hn,div_ne_zero (neg_ne_zero.mpr hr) hn,?_⟩,ht0,?_⟩
  · have ht' := hi.continuousAt.tendsto
    rw [hi0] at ht'
    filter_upwards [he,ht'.eventually eL,ht'.eventually eR,ht'.eventually eB,
      (hB.comp_of_eq hi hi0).continuousAt.eventually_ne hn] with e h l r c hne
    change L (i e)*R (i e) - B (i e)^2 = 0 at h
    change B (i e) ≠ 0 at hne
    change -R (i e) / B (i e) * A (path C b (i e)) + C (path C b (i e)) = 0 ∧
      -R (i e) / B (i e) * C (path C b (i e)) + D (path C b (i e)) = 0
    rw [l,r,c]
    constructor
    · field_simp
      linear_combination -coupling C (i e).1 * h
    · field_simp
      ring
  · dsimp only
    rw [hb,div_one,hi0,h0.self_of_nhds.2.1]

end HPTBW.A3
