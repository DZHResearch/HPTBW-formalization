import HPTBW.Reduction.Realize

/-! Analyticity of the exact Schur determinant in amplitude and spectral displacement. -/
noncomputable section
namespace HPTBW.Paper.FullPencil

private theorem det_of_analytic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (P : PencilData X) (z : ℂ) (hM : AnalyticAt ℂ P.M (0,z)) :
    AnalyticAt ℂ P.blocks.det (0,z) := by
  let p : Two := (0,z)
  have he : AnalyticAt ℂ (fun t : Two => t.1) p :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
  have hU : AnalyticAt ℂ P.U p := analyticAt_const.add (he.smul hM)
  have hV : AnalyticAt ℂ (fun _ => P.V) p := analyticAt_const
  have hJ : AnalyticAt ℂ (fun _ => P.J) p := analyticAt_const
  have hR : AnalyticAt ℂ (fun _ => P.R) p := analyticAt_const
  have hQ : AnalyticAt ℂ (fun _ => P.Q) p := analyticAt_const
  have hA : AnalyticAt ℂ P.blocks.A p :=
    analytic_comp hR (analytic_comp hJ (analytic_comp hM hV))
  have hB : AnalyticAt ℂ P.blocks.B p :=
    analytic_comp hR (analytic_comp hJ (analytic_comp hU hQ))
  have hC : AnalyticAt ℂ P.blocks.C p := analytic_comp hU hV
  have hD : AnalyticAt ℂ P.blocks.D p :=
    analyticAt_const.add (he.smul (analytic_comp hU hQ))
  have hu : IsUnit (P.blocks.D p) := (P.regular z).2.2.2.2
  have hI : AnalyticAt ℂ (fun t => Ring.inverse (P.blocks.D t)) p :=
    (analyticAt_inverse (𝕜 := ℂ) hu.unit).comp (f := P.blocks.D) hD
  have hred : AnalyticAt ℂ P.blocks.reduced p :=
    hA.sub (analytic_comp hB (analytic_comp hI hC))
  have hev (v : Two) : AnalyticAt ℂ (fun t => P.blocks.reduced t v) p :=
    ((ContinuousLinearMap.apply ℂ Two v).analyticAt _).comp hred
  have h₁ := hev Blocks.e₁
  have h₂ := hev Blocks.e₂
  let l := ContinuousLinearMap.fst ℂ ℂ ℂ
  let r := ContinuousLinearMap.snd ℂ ℂ ℂ
  exact (((l.analyticAt _).comp h₁).mul ((r.analyticAt _).comp h₂)).sub
    (((l.analyticAt _).comp h₂).mul ((r.analyticAt _).comp h₁))

theorem analytic_det {α x ν : ℝ} {Y : ℂ → Data.Jet W} (F : FullPencil α x ν Y)
    (ha : 0 < α) (hx : 0 < x) (hx' : x < 1/2) (hr : wave α x + wave α (x+2) = 2)
    (z : ℂ) (h : AnalyticAt ℂ F.M (0,z)) :
    AnalyticAt ℂ (F.data ha hx hx' hr).blocks.det (0,z) :=
  det_of_analytic (F.data ha hx hx' hr) z h

end HPTBW.Paper.FullPencil
