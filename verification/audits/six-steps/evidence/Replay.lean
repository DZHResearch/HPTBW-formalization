import Lean
import Lean.Replay
open Lean

def project (m : Name) := Name.isPrefixOf `HPTBW m

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut mods := #[`HPTBW.Physical, `HPTBW.Instability.Quadratic.Conjecture, `HPTBW.Reduction.AnalyticDet, `HPTBW.Reduction.AnalyticSplit, `HPTBW.Instability.Quadratic.Assembly, `HPTBW.Reduction.BaseInverse, `HPTBW.PhysicalSpace.BranchEquiv, `HPTBW.Stokes.Carrier, `HPTBW.Stokes.CarrierSquares, `HPTBW.Stokes.CarrierSymm, `HPTBW.Fourier.CircleBase, `HPTBW.Fourier.CircleDeriv, `HPTBW.Fourier.CircleProduct, `HPTBW.Foundations.Collision, `HPTBW.Reduction.Complement, `HPTBW.Instability.Quadratic.Coupling, `HPTBW.Instability.Quadratic.Direct, `HPTBW.Instability.Quadratic.Drift, `HPTBW.Instability.Quadratic.Endpoints, `HPTBW.PhysicalSpace.EquationEight, `HPTBW.Instability.Quadratic.EvenRoot, `HPTBW.PhysicalSpace.Evolution, `HPTBW.Stokes.Existence, `HPTBW.Instability.Quadratic.Extend, `HPTBW.Reduction.Factory, `HPTBW.Analysis.Fixed, `HPTBW.Foundations.Fourier, `HPTBW.Reduction.FullPencil, `HPTBW.Reduction.Gap, `HPTBW.Instability.Quadratic.Growth, `HPTBW.Stokes.Harmonic, `HPTBW.Analysis.Implicit, `HPTBW.Instability.Quadratic.Indirect, `HPTBW.Instability.Quadratic.Limits, `HPTBW.Instability.Quadratic.Main, `HPTBW.Instability.Quadratic.Mirror, `HPTBW.Foundations.Model, `HPTBW.PhysicalSpace.Multiplier, `HPTBW.Fourier.Multipliers, `HPTBW.Stokes.Normal, `HPTBW.PhysicalSpace.Operator, `HPTBW.Instability.Quadratic.Parity, `HPTBW.PhysicalSpace.PhysicalCollision, `HPTBW.PhysicalSpace.PhysicalEigen, `HPTBW.PhysicalSpace.PhysicalPDE, `HPTBW.PhysicalSpace.PhysicalSteady, `HPTBW.Fourier.ProductRule, `HPTBW.Reduction.Projections, `HPTBW.Instability.Quadratic.QuarticBound, `HPTBW.Stokes.Raw, `HPTBW.Stokes.RealGerm, `HPTBW.Reduction.Realize, `HPTBW.Reduction.Residual, `HPTBW.Foundations.Resonance, `HPTBW.Reduction.Reverse, `HPTBW.Reduction.Schur, `HPTBW.Stokes.Second, `HPTBW.PhysicalSpace.Shifted, `HPTBW.Instability.Quadratic.Sign, `HPTBW.Fourier.SmallCircle, `HPTBW.Fourier.SmoothCircle, `HPTBW.Reduction.SpectralFamily, `HPTBW.Instability.Quadratic.SpectralPair, `HPTBW.Analysis.Split, `HPTBW.Stokes.Steady, `HPTBW.Instability.Quadratic.Transfer, `HPTBW.Stokes.Uniqueness, `HPTBW.PhysicalSpace.Variation, `HPTBW.Instability.Quadratic.Via, `HPTBW.Stokes.Waves, `HPTBW.Fourier.Weak, `HPTBW.Fourier.Weight, `HPTBW.Fourier.WeightedConv, `HPTBW.Fourier.Wiener]
  let mut imports : Array Import := #[]
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut i := 0
  while i < mods.size do
    let m := mods[i]!
    i := i+1
    let f ← findOLean m
    let parts ← readModuleDataParts #[f]
    let some (md,_) := parts[0]? | throw <| IO.userError "empty olean"
    for dep in md.imports do
      if project dep.module then
        unless mods.contains dep.module do mods := mods.push dep.module
      else
        unless imports.any (fun a => a.module == dep.module) do imports := imports.push dep
    for n in md.constNames, c in md.constants do
      cs := cs.insert n c
  IO.println s!"Project modules: {mods.size}, constants: {cs.size}, external direct imports: {imports.size}"
  if mods.size != 74 then throw <| IO.userError "wrong module count"
  IO.println s!"{mods}"
  let env ← importModules imports {} 0
  let mut skipped := 0
  for (_,ci) in cs do
    if ci.isUnsafe || ci.isPartial then skipped := skipped+1
  IO.println s!"Unsafe or partial constants skipped by Lean.Replay: {skipped}"
  let out ← env.toKernelEnv.replay cs
  for n in [`HPTBW.Physical.any_wavenumber, `HPTBW.Paper.any_wavenumber] do
    unless (out.find? n).isSome do throw <| IO.userError s!"missing {n}"
    IO.println s!"Checked {n}"
  IO.println "Project kernel replay successful"



