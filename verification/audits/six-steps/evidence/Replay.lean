import Lean
import Lean.Replay
open Lean

def project (m : Name) := m == `Physical || m == `Conjecture || Name.isPrefixOf `HPTBW m

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut mods := #[`Physical, `Conjecture, `HPTBW.AnalyticDet, `HPTBW.AnalyticSplit, `HPTBW.Assembly, `HPTBW.BaseInverse, `HPTBW.BranchEquiv, `HPTBW.Carrier, `HPTBW.CarrierSquares, `HPTBW.CarrierSymm, `HPTBW.CircleBase, `HPTBW.CircleDeriv, `HPTBW.CircleProduct, `HPTBW.Collision, `HPTBW.Complement, `HPTBW.Coupling, `HPTBW.Direct, `HPTBW.Drift, `HPTBW.Endpoints, `HPTBW.EquationEight, `HPTBW.EvenRoot, `HPTBW.Evolution, `HPTBW.Existence, `HPTBW.Extend, `HPTBW.Factory, `HPTBW.Fixed, `HPTBW.Fourier, `HPTBW.FullPencil, `HPTBW.Gap, `HPTBW.Growth, `HPTBW.Harmonic, `HPTBW.Implicit, `HPTBW.Indirect, `HPTBW.Limits, `HPTBW.Main, `HPTBW.Mirror, `HPTBW.Model, `HPTBW.Multiplier, `HPTBW.Multipliers, `HPTBW.Normal, `HPTBW.Operator, `HPTBW.Parity, `HPTBW.PhysicalCollision, `HPTBW.PhysicalEigen, `HPTBW.PhysicalPDE, `HPTBW.PhysicalSteady, `HPTBW.ProductRule, `HPTBW.Projections, `HPTBW.QuarticBound, `HPTBW.Raw, `HPTBW.RealGerm, `HPTBW.Realize, `HPTBW.Residual, `HPTBW.Resonance, `HPTBW.Reverse, `HPTBW.Schur, `HPTBW.Second, `HPTBW.Shifted, `HPTBW.Sign, `HPTBW.SmallCircle, `HPTBW.SmoothCircle, `HPTBW.SpectralFamily, `HPTBW.SpectralPair, `HPTBW.Split, `HPTBW.Steady, `HPTBW.Transfer, `HPTBW.Uniqueness, `HPTBW.Variation, `HPTBW.Via, `HPTBW.Waves, `HPTBW.Weak, `HPTBW.Weight, `HPTBW.WeightedConv, `HPTBW.Wiener]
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



