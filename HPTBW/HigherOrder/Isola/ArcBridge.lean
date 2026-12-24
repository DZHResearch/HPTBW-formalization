import HPTBW.HigherOrder.Isola.ArcLoop
import HPTBW.HigherOrder.Growth.QuarticLaw

/-!
# Endpoints in the unfolded coordinate

In `Isola`, the two endpoint offsets divided by |ε|ⁿ tend to −W and W.
The strict positivity of W depends on nonvanishing of the coupling B.
-/

noncomputable section
namespace HPTBW.Arc
open Filter Topology Set Island Morse AllOp Paper
open scoped ComplexConjugate
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

/-- The offsets are in the unfolded coordinate X=x+D(e)+t.
The centre shifts and both graphs work for every physical family. -/
def Isola (a x : ℝ) (n : ℕ) (B : ℝ) : Prop :=
  ∃ (A D lo hi : ℝ → ℝ) (u v : Plane → ℂ) (W : ℝ),
    AnalyticAt ℝ A 0 ∧ AnalyticAt ℝ D 0 ∧ A 0 = 0 ∧ D 0 = 0 ∧
    Tendsto u (𝓝 0) (𝓝 0) ∧ Tendsto v (𝓝 0) (𝓝 0) ∧
    Simple u lo hi ∧
    0 ≤ W ∧ (0 < W ↔ B ≠ 0) ∧
    Tendsto (fun e => lo e/|e|^n) (𝓝[≠] 0) (𝓝 (-W)) ∧
    Tendsto (fun e => hi e/|e|^n) (𝓝[≠] 0) (𝓝 W) ∧
    (B ≠ 0 → ∀ᶠ e in 𝓝[≠] (0:ℝ), lo e < hi e) ∧
    ∀ S, Physical.Stokes a S →
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ e in 𝓝 (0:ℝ),
        Window a x S A D lo hi u v r δ e ∧
        Loop (lo e) (hi e) (graph a x (S.c e) (A e) e u) (graph a x (S.c e) (A e) e v)

variable {p : ℕ} {a x : ℝ} {Y : Five.YType}
    {l : Col p a x Y 0} {r : Col p a x Y (-(p:ℤ))}

def Full (l : Col p a x Y 0) (r : Col p a x Y (-(p:ℤ))) : Prop :=
  ∀ S, Physical.Stokes a S → ∀ᶠ u : RealPt in 𝓝 0,
    let μ := zoneMu (-(x+u.2.1))
    let z := lam a x Y (embed u)
    Zone μ ∧
    (determinant l r (embed u) = 0 ↔ Physical.Eigen a (S.c u.1) (S.η u.1) (S.u u.1) μ z) ∧
    (determinant l r (embed u) = 0 ↔ Physical.MatrixEigen a (S.c u.1) (S.η u.1) (S.u u.1) μ z)

def realPart (z : ℂ → ℂ) (e : ℝ) := (z e).re

theorem real_an {z : ℂ → ℂ} (h : AnalyticAt ℂ z 0) : AnalyticAt ℝ (realPart z) 0 :=
  (Complex.reCLM.analyticAt _).comp
    (h.restrictScalars.comp_of_eq (Complex.ofRealCLM.analyticAt _) (by simp))

theorem matching {S : Physical.Family} {z y : ℂ → ℂ}
    (ha : 0 < a) (hx : 0 < x) (hY : Germ a Y) (h : Full l r)
    (hS : Physical.Stokes a S)
    (hj : Center.Joint (block l 0) (block r (-(p:ℤ))) z y) :
    Matches a x S (realPart z) (realPart y) (Center.shift z y (scalar l r)) := by
  let φ : Z → RealPt := fun t =>
    (t.2.1,t.2.2+realPart y t.2.1,t.1+(realPart z t.2.1:ℂ))
  have ht : Tendsto (fun t : Z => t.2.1) (𝓝 0) (𝓝 0) := by
    exact continuousAt_fst.tendsto.comp (continuousAt_snd (p := (0:Z))).tendsto
  have hφ : Tendsto φ (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt φ 0 := by
      have hz : ContinuousAt (fun t : Z => realPart z t.2.1) 0 :=
        by simpa only [Function.comp_def] using! (real_an hj.az).continuousAt.tendsto.comp ht
      have hy : ContinuousAt (fun t : Z => realPart y t.2.1) 0 :=
        by simpa only [Function.comp_def] using! (real_an hj.ay).continuousAt.tendsto.comp ht
      unfold φ
      fun_prop
    have h0 : φ 0 = 0 := by simp [φ,realPart,hj.z0,hj.y0]
    simpa only [h0] using hc.tendsto
  have hr := hj.real (block_real ha hx hY l l (.inl rfl) (.inl rfl))
    (block_real ha hx hY r r (.inr rfl) (.inr rfl))
  filter_upwards [hφ.eventually (h S hS),hφ.eventually (scalar_iff ha hx hY l r),
    hφ.eventually (frequency_eq (x:=x) ha hY hS),ht.eventually hr] with t hp he hq hreal
  have iden : Center.shift z y (scalar l r) (lift t) =
      scalar l r ((φ t).2.2,(φ t).1,(φ t).2.1) := by
    simp only [Center.shift,Center.offset,Function.comp_apply,Morse.lift,rp,φ,realPart,
      Complex.ofReal_add,Complex.conj_eq_iff_re.mp hreal.1,Complex.conj_eq_iff_re.mp hreal.2]
  dsimp only at hp
  rw [hq] at hp
  rw [iden,he]
  exact ⟨hp.2.1.symm,hp.2.2.symm⟩

theorem of_limit {n : ℕ} {B : ℝ} {a₀ d v w : ℝ}
    (ha : 0 < a) (hx : 0 < x) (hY : Germ a Y) (h : Full l r)
    (s : Center.Crossing (block l 0) (block r (-(p:ℤ))) (block l (-(p:ℤ))) a₀ d v w)
    (hv : 0 < v+w)
    (hlim : ∀ z y : ℂ → ℂ, Center.Joint (block l 0) (block r (-(p:ℤ))) z y →
      Tendsto (fun e => betaAt l z y e / e^n) (𝓝[≠] 0) (𝓝 B)) :
    Isola a x n B := by
  obtain ⟨z,y,hj,hs⟩ := s.recenter (block_real ha hx hY l l (.inl rfl) (.inl rfl))
    (block_real ha hx hY r r (.inr rfl) (.inr rfl))
    (block_real ha hx hY l r (.inl rfl) (.inr rfl))
  obtain ⟨L,hL,j,hi⟩ := chart hs hv
  have ht := hlim z y hj
  obtain ⟨h₁,h₂⟩ := j.interval.limits n B ht
  refine ⟨realPart z,realPart y,j.interval.lo,j.interval.hi,j.u,j.v,|B|/L,
    real_an hj.az,real_an hj.ay,by simp [realPart,hj.z0],by simp [realPart,hj.y0],
    j.up,j.dn,hi,by positivity,by rw [div_pos_iff_of_pos_right hL,abs_pos],
    by rwa [← neg_div] ,h₂,?_,?_⟩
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
