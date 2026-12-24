import HPTBW.Instability.Isola.P2Fixed
import HPTBW.Reduction.Factory

/-! Analytic invariant graph. p=(ε,r), μ=μ₀+εr.  Later r=εt.
The graph equation contains no root selection, so remains regular at both edges. -/
noncomputable section
open Filter Topology
namespace HPTBW.Island
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
abbrev Col (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] := Two →L[ℂ] X
abbrev Mat := Two →L[ℂ] Two

structure Family (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] where
  P : PencilData X
  D : Two → X →L[ℂ] X
  M : Two → X →L[ℂ] X
  L : Two → X →L[ℂ] X
  K : Two → X →L[ℂ] X
  ad : AnalyticAt ℂ D 0
  am : AnalyticAt ℂ M 0
  al : AnalyticAt ℂ L 0
  ak : AnalyticAt ℂ K 0
  split : ∀ p, L p = L 0 + (p.1*p.2) • K p
  mass : ∀ v, L 0 (P.V (P.R v)) = -P.V v

section
variable {E F G Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
theorem ac {f : Z → F →L[ℂ] G} {g : Z → E →L[ℂ] F} {p : Z}
    (a : AnalyticAt ℂ f p) (b : AnalyticAt ℂ g p) :
    AnalyticAt ℂ (fun z => (f z).comp (g z)) p :=
  ((ContinuousLinearMap.compL ℂ E F G).analyticAt_bilinear _).comp₂ a b
end

namespace Family
variable (F : Family X)
def U (p : Two) := F.P.N + p.2 • F.D p + p.1 • F.M p
def W := -(Ring.inverse (F.P.T + F.P.V.comp F.P.J)).comp F.P.Q
def R := F.P.R.comp F.P.J
def H (p : Two) (y : Col X) := (F.P.N + p.2 • F.D p).comp F.P.V + y
def step (p : Two) (H : Col X) : Col X :=
  let A := F.W.comp H
  let B := F.R.comp H
  (F.M p).comp F.P.V + (F.U p).comp A +
    (p.2 • (F.K p).comp F.P.V + (F.L p).comp A).comp B

theorem analyticU : AnalyticAt ℂ F.U 0 :=
  (analyticAt_const.add (((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).smul F.ad)).add
    (((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).smul F.am)

theorem graph :
    ∃ G : Two → Col X, AnalyticAt ℂ G 0 ∧ G 0 = F.P.N.comp F.P.V ∧
    ∀ᶠ p in 𝓝 (0:Two), G p = F.H p (p.1 • F.step p (G p)) := by
  let f (u : Two × Col X) := F.step u.1 (F.H u.1 u.2)
  have hf : AnalyticAt ℂ f (0,0) := by
    let o : Two × Col X := (0,0)
    have a : AnalyticAt ℂ (fun u : Two × Col X => u.1) o :=
      (ContinuousLinearMap.fst ℂ Two (Col X)).analyticAt _
    have b := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp a
    have hy : AnalyticAt ℂ (fun u : Two × Col X => u.2) o :=
      (ContinuousLinearMap.snd ℂ Two (Col X)).analyticAt _
    have hv : AnalyticAt ℂ (fun _ => F.P.V) o := analyticAt_const
    have h : AnalyticAt ℂ (fun u => F.H u.1 u.2) o :=
      (ac (analyticAt_const.add (b.smul (F.ad.comp (f := fun u : Two × Col X => u.1) (x := o) a))) hv).add hy
    have ha := ac (analyticAt_const (v := F.W)) h
    have hb := ac (analyticAt_const (v := F.R)) h
    exact ((ac (F.am.comp (f := fun u : Two × Col X => u.1) (x := o) a) hv).add (ac (F.analyticU.comp (f := fun u : Two × Col X => u.1) (x := o) a) ha)).add
      (ac ((b.smul (ac (F.ak.comp (f := fun u : Two × Col X => u.1) (x := o) a) hv)).add (ac (F.al.comp (f := fun u : Two × Col X => u.1) (x := o) a) ha)) hb)
  obtain ⟨y,hy,hy0,he,_⟩ := p2_fixed f hf
  refine ⟨fun p => F.H p (y p), ?_, by simp [H,hy0], ?_⟩
  · exact (ac (analyticAt_const.add
      (((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).smul F.ad)) analyticAt_const).add hy
  filter_upwards [he] with p hp
  exact congrArg (F.H p) hp

theorem W_spec (u : X) : F.P.J (F.W u) = 0 ∧ F.P.T (F.W u) = -F.P.Q u := by
  have h : F.P.T (F.W u) + F.P.V (F.P.J (F.W u)) = -F.P.Q u := by
    let S := F.P.T + F.P.V.comp F.P.J
    change S (-(Ring.inverse S (F.P.Q u))) = _
    rw [map_neg]
    change -((S * Ring.inverse S) (F.P.Q u)) = _
    rw [Ring.mul_inverse_cancel _ F.P.unit]
    rfl
  have hj := congrArg F.P.J h
  rw [map_add, F.P.jt, F.P.jv, zero_add, map_neg, F.P.Q_apply, map_sub,
    F.P.jv, sub_self, neg_zero] at hj
  rw [hj,map_zero,add_zero] at h
  exact ⟨hj,h⟩

def lift (p : Two) (G : Col X) := F.P.V + p.1 • F.W.comp G

theorem jl (p : Two) (G : Col X) (v : Two) : F.P.J (F.lift p G v) = v := by
  simp [lift, F.P.jv, (F.W_spec _).1]

def atScale (p : Two) : Two := (p.1,p.1*p.2)

def small (p : Two) (G : Col X) : Mat :=
  F.R.comp (p.2 • (F.D (atScale p)).comp F.P.V + F.step (atScale p) G)

theorem small_spec (p : Two) (G : Col X)
    (hg : G = F.H (atScale p) (p.1 • F.step (atScale p) G)) (v : Two) :
    F.R (G v) = p.1 • F.small p G v := by
  have h := congrArg (fun A : Col X => F.R (A v)) hg
  simp only [R,H,atScale,ContinuousLinearMap.comp_apply,add_apply,smul_apply,
    map_add,map_smul,F.P.jnv,map_zero,zero_add] at h
  change F.P.R (F.P.J (G v)) = _
  rw [h]
  simp only [small,R,atScale,ContinuousLinearMap.comp_apply,add_apply,smul_apply,
    map_add,map_smul,smul_add,smul_smul]

theorem intertwine (p : Two) (G : Col X)
    (hg : G = F.H p (p.1 • F.step p G)) (v : Two) :
    F.P.T (F.lift p G v) + p.1 • F.U p (F.lift p G v) +
      p.1 • F.L p (F.lift p G (F.R (G v))) = 0 := by
  have h := congrArg (fun A : Col X => A v) hg
  have k : F.L p (F.P.V (F.R (G v))) =
      -F.P.V (F.P.J (G v)) + (p.1*p.2) • F.K p (F.P.V (F.R (G v))) := by
    rw [F.split p,add_apply, smul_apply, show F.L 0 (F.P.V (F.R (G v))) = _ from F.mass (F.P.J (G v))]
  have hs : F.U p (F.lift p G v) + F.L p (F.lift p G (F.R (G v))) = F.P.Q (G v) := by
    simp only [H,step,ContinuousLinearMap.comp_apply,add_apply,smul_apply] at h
    simp only [lift,ContinuousLinearMap.comp_apply,add_apply,smul_apply,map_add,map_smul,k]
    rw [F.P.Q_apply]
    conv_rhs => lhs; rw [h]
    simp only [U,add_apply,smul_apply]
    module
  simp only [lift,add_apply,smul_apply,ContinuousLinearMap.comp_apply,map_add,map_smul,
    F.P.tv,zero_add,(F.W_spec _).2] at hs ⊢
  rw [add_assoc, ← smul_add, hs, smul_neg, neg_add_cancel]

end Family
end HPTBW.Island
