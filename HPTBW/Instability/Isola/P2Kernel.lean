import HPTBW.Instability.Isola.P2Graph

/-!
# Kernel equivalence after rescaling

See `ker_iff` and `scaled_iff`.
-/

noncomputable section
open Filter Topology
namespace HPTBW.Island.Family
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable (F : Family X) {G : Two → Col X}

def pencil (p : Two) (z : ℂ) := F.P.T + p.1 • F.U p + z • F.L p

def test (p : Two) (y : Col X) (z : ℂ) :=
  F.pencil p z + ((F.L p).comp (F.lift p y)).comp
    ((p.1 • F.R.comp y - z • (1 : Mat) - F.P.R).comp F.P.J)

theorem analyticSmall (hg : AnalyticAt ℂ G 0) (t : ℂ) :
    AnalyticAt ℂ (fun p => F.small p (G (atScale p))) (0,t) := by
  have a : AnalyticAt ℂ (fun p : Two => p.1) (0,t) := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
  have b : AnalyticAt ℂ (fun p : Two => p.2) (0,t) := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _
  have h : AnalyticAt ℂ atScale (0,t) := a.prod (a.mul b)
  have h0 : atScale (0,t) = 0 := by simp [atScale]
  have hv : AnalyticAt ℂ (fun _ => F.P.V) ((0:ℂ),t) := analyticAt_const
  have g := hg.comp_of_eq h h0
  have l := ac (analyticAt_const (v := F.W)) g
  have r := ac (analyticAt_const (v := F.R)) g
  exact ac analyticAt_const ((b.smul (ac (F.ad.comp_of_eq h h0) hv)).add
    (((ac (F.am.comp_of_eq h h0) hv).add (ac (F.analyticU.comp_of_eq h h0) l)).add
      (ac (((a.mul b).smul (ac (F.ak.comp_of_eq h h0) hv)).add
        (ac (F.al.comp_of_eq h h0) l)) r)))

theorem regular (hg : AnalyticAt ℂ G 0) :
    ∀ᶠ u : Two × ℂ in 𝓝 (0,0), IsUnit (F.test u.1 (G u.1) u.2) := by
  let o : Two × ℂ := (0,0)
  have a : AnalyticAt ℂ (fun u : Two × ℂ => u.1) o :=
    (ContinuousLinearMap.fst ℂ Two ℂ).analyticAt _
  have b := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp a
  have c : AnalyticAt ℂ (fun u : Two × ℂ => u.2) o :=
    (ContinuousLinearMap.snd ℂ Two ℂ).analyticAt _
  have g := hg.comp_of_eq a (show o.1 = 0 from rfl)
  have l := F.al.comp_of_eq a (show o.1 = 0 from rfl)
  have u := F.analyticU.comp_of_eq a (show o.1 = 0 from rfl)
  have h : AnalyticAt ℂ (fun u : Two × ℂ => F.test u.1 (G u.1) u.2) o :=
    ((analyticAt_const.add (b.smul u)).add (c.smul l)).add
      (ac (ac l (analyticAt_const.add (b.smul (ac analyticAt_const g))))
        (ac (((b.smul (ac analyticAt_const g)).sub (c.smul analyticAt_const)).sub
          analyticAt_const) analyticAt_const))
  have hu : IsUnit (F.test o.1 (G o.1) o.2) := by
    convert F.P.unit using 1
    apply ContinuousLinearMap.ext
    intro v
    simp [test,o,pencil,lift,F.mass]
  exact h.continuousAt.eventually (Units.isOpen.eventually_mem hu)

theorem lift_eq (p : Two) (y : Col X) (z : ℂ)
    (hg : y = F.H p (p.1 • F.step p y)) (v : Two) :
    F.pencil p z (F.lift p y v) =
      F.L p (F.lift p y (z • v - p.1 • F.R (y v))) := by
  simp only [pencil,add_apply,smul_apply,map_sub,map_smul]
  rw [eq_neg_of_add_eq_zero_left (F.intertwine p y hg v)]
  abel

theorem ker_iff (rs : ∀ v, F.P.R (F.P.S v) = v)
    (p : Two) (y : Col X) (z : ℂ)
    (hg : y = F.H p (p.1 • F.step p y)) (hu : IsUnit (F.test p y z)) :
    (∃ u : X, u ≠ 0 ∧ F.pencil p z u = 0) ↔
      ∃ v : Two, v ≠ 0 ∧ p.1 • F.R (y v) = z • v := by
  constructor
  · rintro ⟨u,hn,hk⟩
    let v := F.P.J u
    let d := p.1 • F.R (y v) - z • v
    let w := v - F.P.S d
    have he : F.test p y z u = F.test p y z (F.lift p y w) := by
      have hr : F.P.R w = F.P.R v - d := by unfold w; rw [map_sub,rs]
      simp only [test,add_apply,ContinuousLinearMap.comp_apply,sub_apply,smul_apply,
        one_apply_eq_self,F.jl,F.lift_eq p y z hg,hk,zero_add,hr]
      change F.L p (F.lift p y (d - F.P.R v)) = _
      simp only [map_sub,map_smul]
      module
    have hi : Function.Injective (F.test p y z) := by
      suffices Function.LeftInverse (⇑(Ring.inverse (F.test p y z))) (⇑(F.test p y z)) from this.injective
      intro a
      change (Ring.inverse (F.test p y z) * F.test p y z) a = _
      rw [Ring.inverse_mul_cancel _ hu]
      rfl
    have h := hi he
    have hv : v = w := (congrArg F.P.J h).trans (F.jl _ _ _)
    refine ⟨v, fun hz => hn (h.trans (by rw [← hv,hz,map_zero])), ?_⟩
    have hs : F.P.S d = 0 := by exact sub_eq_self.mp hv.symm
    exact sub_eq_zero.mp ((rs d).symm.trans (by rw [hs,map_zero]))
  · rintro ⟨v,hv,he⟩
    refine ⟨F.lift p y v, fun h => hv ((F.jl p y v).symm.trans (by rw [h,map_zero])), ?_⟩
    rw [F.lift_eq p y z hg,he,sub_self,map_zero,map_zero]

theorem scaled_iff (rs : ∀ v, F.P.R (F.P.S v) = v)
    (p : Two) (y : Col X) (z : ℂ) (hp : p.1 ≠ 0)
    (hg : y = F.H (atScale p) (p.1 • F.step (atScale p) y))
    (hu : IsUnit (F.test (atScale p) y (p.1^2*z))) :
    (∃ u : X, u ≠ 0 ∧ F.pencil (atScale p) (p.1^2*z) u = 0) ↔
      ∃ v : Two, v ≠ 0 ∧ F.small p y v = z • v := by
  rw [F.ker_iff rs _ _ _ hg hu]
  apply exists_congr
  intro v
  rw [F.small_spec p y hg, show (atScale p).1 = p.1 from rfl,smul_smul,← pow_two,
    mul_smul,smul_right_inj (pow_ne_zero 2 hp)]

end HPTBW.Island.Family
