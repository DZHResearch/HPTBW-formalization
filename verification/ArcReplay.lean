import Lean
import Lean.Replay
open Lean

def project (m : Name) := Name.isPrefixOf `HPTBW m

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut mods := #[`HPTBW.HigherOrder.Isola.ArcSolvability, `HPTBW.MovingNeutral, `HPTBW.ExceptionalIsland,
    `HPTBW.Certificates.Cubic.P3Original]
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
  IO.println s!"{mods}"
  let env ← importModules imports {} 0
  let mut skipped := 0
  for (_,ci) in cs do
    if ci.isUnsafe || ci.isPartial then
      IO.println s!"Skipped {ci.name}"
      skipped := skipped+1
    if let .axiomInfo _ := ci then throw <| IO.userError s!"project axiom {ci.name}"
  IO.println s!"Unsafe or partial constants skipped by Lean.Replay: {skipped}"
  if skipped != 0 then throw <| IO.userError "incomplete replay"
  let out ← env.toKernelEnv.replay cs
  for n in [`HPTBW.P4.critical_sixth,
      `HPTBW.Six.fixed_depth,
      `HPTBW.Six.jac_ne,
      `HPTBW.Six.second,
      `HPTBW.Six.fourth,
      `HPTBW.Six.sixth,
      `HPTBW.Six.offdiag,
      `HPTBW.Six.centered,
      `HPTBW.Six.eigen_of_det,
      `HPTBW.Six.reduction,
      `HPTBW.Six.critical_instability,
      `HPTBW.General.Leading.finite_exceptional_depths,
      `HPTBW.General.highest_jet,
      `HPTBW.General.Column.first,
      `HPTBW.AllOp.reduction,
      `HPTBW.AllOp.physical_reduction,
      `HPTBW.AllOp.symmetry,
      `HPTBW.AllOp.scalar_iff,
      `HPTBW.AllOp.crossing,
      `HPTBW.Center.Crossing.recenter,
      `HPTBW.Center.Crossing.normal,
      `HPTBW.Discriminant.Reduction.expansion,
      `HPTBW.AllOp.beta_limit,
      `HPTBW.AllOp.six_beta,
      `HPTBW.AllOp.physical_peak,
      `HPTBW.AllOp.physical_rate,
      `HPTBW.AllOp.general_order,
      `HPTBW.AllOp.physical_collision,
      `HPTBW.AllOp.quartic_counterexample,
      `HPTBW.AllOp.no_positive_quartic,
      `HPTBW.Arc.axis,
      `HPTBW.Arc.Axis.levels,
      `HPTBW.Arc.Axis.edge_limit,
      `HPTBW.Arc.Axis.band,
      `HPTBW.Arc.Division.local_quotient,
      `HPTBW.Arc.divided,
      `HPTBW.Arc.unique,
      `HPTBW.Arc.direction,
      `HPTBW.Arc.mixed,
      `HPTBW.Arc.branches,
      `HPTBW.Arc.simple,
      `HPTBW.Arc.chart,
      `HPTBW.Arc.windows,
      `HPTBW.Arc.Window.loop,
      `HPTBW.Arc.matching,
      `HPTBW.Arc.of_limit,
      `HPTBW.AllOp.slope_sum,
      `HPTBW.AllOp.arcs,
      `HPTBW.AllOp.six_arcs,
      `HPTBW.AllOp.general_isola,
      `HPTBW.AllOp.sixth_isola,
      `HPTBW.AllOp.fifth_isola,
      `HPTBW.AllOp.isolated_fifth_isola,
      `HPTBW.AllOp.fifth_measured,
      `HPTBW.AllOp.sixth_measured,
      `HPTBW.AllOp.three_beta,
      `HPTBW.AllOp.five_beta,
      `HPTBW.AllOp.beta_parity,
      `HPTBW.AllOp.exceptional_isola,
      `HPTBW.Degenerate.even_order,
      `HPTBW.P3.cubic_slope,
      `HPTBW.Depth.rop_an,
      `HPTBW.Depth.tangent_an,
      `HPTBW.Depth.joint_fixed_wave,
      `HPTBW.Depth.kernel_iff,
      `HPTBW.Depth.joint_third,
      `HPTBW.AllOp.critical_drift,
      `HPTBW.Depth.moving_zero,
      `HPTBW.Depth.moving_neutral,
      `HPTBW.General.eliminate,
      `HPTBW.General.internal,
      `HPTBW.General.last_gap,
      `HPTBW.General.compatibility,
      `HPTBW.General.perturbation,
      `HPTBW.General.operator_test,
      `HPTBW.General.fourth_compatible] do
    unless (out.find? n).isSome do throw <| IO.userError s!"missing {n}"
    IO.println s!"Checked {n}"
  IO.println "Project kernel replay successful"
