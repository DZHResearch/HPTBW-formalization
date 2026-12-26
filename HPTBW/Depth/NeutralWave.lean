import HPTBW.Depth.DepthWave
import HPTBW.HigherOrder.Peak.PhysicalPeak

/-! Real even waves on a common depth-amplitude rectangle. The real
slice below only packages values for the Fourier and physical operators. -/
noncomputable section
namespace HPTBW.Depth
open Filter Topology Paper AllOp
open scoped ComplexConjugate
set_option maxHeartbeats 1200000

def sliceJet (Y : Plane → Data.Jet W) (a : ℝ) : Five.YType :=
  fun z => Y (a,z.re)

def branchAt (Y : Plane → Data.Jet W) (a : ℝ) :=
  Physical.decode (stokes a (sliceJet Y a))

def NeutralWindow (Y : Plane → Data.Jet W) (r : ℝ → ℝ) : Prop :=
  ∃ δ ρ : ℝ, 0 < δ ∧ 0 < ρ ∧ ∀ᶠ e in 𝓝 (0:ℝ),
    let a := r e
    let S := branchAt Y a
    0 < a ∧ 0 < S.c e ∧ Physical.Steady a e S ∧
    localGrowth a (P3.loc a) S δ ρ e = {0}

namespace Neutral
variable {a : ℝ} {Y : Plane → Data.Jet W}

private theorem extend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : Plane → E} (hf : AnalyticAt ℝ f (a,0)) (hg : AnalyticAt ℝ g (a,0))
    (h : ∀ᶠ b in 𝓝 a, ∀ᶠ e in 𝓝 (0:ℝ), f (b,e) = g (b,e)) :
    ∀ᶠ u in 𝓝 (a,(0:ℝ)), f u = g u := by
  obtain ⟨r,hr,ha⟩ := Metric.mem_nhds_iff.mp
    (hf.eventually_analyticAt.and hg.eventually_analyticAt)
  filter_upwards [Metric.ball_mem_nhds (a,(0:ℝ)) hr,
    (continuousAt_fst (p:=(a,(0:ℝ)))).tendsto.eventually h] with u hu he
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at hu
  let I := Metric.ball (0:ℝ) r
  have hm (e : ℝ) (ht : e ∈ I) : (u.1,e) ∈ Metric.ball (a,(0:ℝ)) r := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hu.1,ht⟩
  have hF : AnalyticOnNhd ℝ (fun e => f (u.1,e)) I :=
    fun e ht => (ha (hm e ht)).1.comp (f:=fun e => (u.1,e)) (analyticAt_const.prod analyticAt_id)
  have hG : AnalyticOnNhd ℝ (fun e => g (u.1,e)) I :=
    fun e ht => (ha (hm e ht)).2.comp (f:=fun e => (u.1,e)) (analyticAt_const.prod analyticAt_id)
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_ball _ _).isPreconnected
    (Metric.mem_ball_self hr) he hu.2

theorem symmetry_joint (ha : 0 < a) (hy : WaveFamily a Y) :
    ∀ᶠ v in 𝓝 (a,(0:ℝ)), SymJet (Y v) := by
  let f := fun v => (conj (Y v).1,reflectW (Y v).2.1,reflectW (Y v).2.2)
  let g := fun v => (conjW (Y v).2.1,conjW (Y v).2.2)
  have h1 : AnalyticAt ℝ (fun v => (Y v).1) (a,0) := analyticAt_fst.comp hy.1
  have h2 : AnalyticAt ℝ (fun v => (Y v).2) (a,0) := analyticAt_snd.comp hy.1
  have h3 : AnalyticAt ℝ (fun v => (Y v).2.1) (a,0) := analyticAt_fst.comp h2
  have h4 : AnalyticAt ℝ (fun v => (Y v).2.2) (a,0) := analyticAt_snd.comp h2
  have hr := (reflectW.analyticAt (Y (a,0)).2.1).restrictScalars (𝕜:=ℝ)
  have af : AnalyticAt ℝ f (a,0) :=
    ((Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (f:=fun v => (Y v).1) h1).prod
      ((hr.comp (f:=fun v => (Y v).2.1) h3).prod ((reflectW.analyticAt _).restrictScalars.comp (f:=fun v => (Y v).2.2) h4))
  have ag : AnalyticAt ℝ g (a,0) :=
    ((conjW.analyticAt _).comp (f:=fun v => (Y v).2.1) h3).prod ((conjW.analyticAt _).comp (f:=fun v => (Y v).2.2) h4)
  have eq : ∀ᶠ b in 𝓝 a, ∀ᶠ e in 𝓝 (0:ℝ), SymJet (Y (b,e)) := by
    filter_upwards [lt_mem_nhds ha,hy.2] with b hb he
    obtain ⟨Z,hZ⟩ := symmetric_germ hb
    filter_upwards [he Z hZ,hZ.2.2.2] with e h h'
    rw [h]; exact h'
  have hf := extend af hy.1 (eq.mono fun _ h => h.mono fun _ he =>
    Prod.ext he.1 (Prod.ext he.2.1 he.2.2.1))
  have hg := extend ag h2 (eq.mono fun _ h => h.mono fun _ he =>
    Prod.ext he.2.2.2.1 he.2.2.2.2)
  filter_upwards [hf,hg] with v h k
  exact ⟨congrArg Prod.fst h,congrArg (fun y => y.2.1) h,congrArg (fun y => y.2.2) h,
    congrArg Prod.fst k,congrArg Prod.snd k⟩

def WaveAt (Y : Plane → Data.Jet W) (v : Plane) : Prop :=
  0 < v.1 ∧ 0 < (branchAt Y v.1).c v.2 ∧ SymJet (sliceJet Y v.1 v.2) ∧
  Steady v.1 v.2 (stokes v.1 (sliceJet Y v.1))

theorem wave_at (ha : 0 < a) (hy : WaveFamily a Y)
    (hw : ∀ᶠ v : Plane in 𝓝 (a,0), Y v = (v.2:ℂ) • (profileData v.1).G (Y v)) :
    ∀ᶠ v in 𝓝 (a,(0:ℝ)), WaveAt Y v := by
  have ht : ContinuousAt (fun v => 1 + v.2 * (Y v).1.re) (a,(0:ℝ)) :=
    continuousAt_const.add (continuousAt_snd.mul (Complex.continuous_re.continuousAt.comp hy.1.continuousAt.fst))
  filter_upwards [hw,symmetry_joint ha hy,
    (continuousAt_fst (p:=(a,(0:ℝ)))).eventually (lt_mem_nhds ha),
    ht.eventually (lt_mem_nhds (show 0 < 1 + (0:ℝ) * (Y (a,0)).1.re by simp))] with v h hs hv hp
  have he : sliceJet Y v.1 v.2 = Y v := by simp [sliceJet]
  refine ⟨hv,?_,he.symm ▸ hs,steady_germ hv (by rw [he]; exact hs) (by rw [he]; exact h)⟩
  change 0 < c₀ v.1 * (1 + v.2 * (sliceJet Y v.1 v.2).1.re)
  rw [he]
  exact mul_pos (carrier_c₀_pos hv) hp

end Neutral
end HPTBW.Depth
