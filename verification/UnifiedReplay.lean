import Lean
import Lean.Replay
open Lean

def project (m : Name) := Name.isPrefixOf `HPTBW m

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut mods := #[`HPTBW.Certificates.Cubic.P3Signed, `HPTBW.Instability.SixthOrder.SixMain, `HPTBW.HigherOrder.Coupling.LeadingExtract, `HPTBW.HigherOrder.Operator.AllOp, `HPTBW.HigherOrder.Discriminant.Discriminant, `HPTBW.HigherOrder.Center.CenterCrossing, `HPTBW.HigherOrder.Center.CenterReflection, `HPTBW.HigherOrder.Morse.MorseGrowth, `HPTBW.P2, `HPTBW.Certificates.Cubic.P3Original, `HPTBW.Instability.SixthOrder.SixBeta, `HPTBW.HigherOrder.Growth.HighOrder, `HPTBW.HigherOrder.Growth.QuarticLaw]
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
  for n in [`HPTBW.P3.Secant.slope_lower,
      `HPTBW.P3.Secant.increasing,
      `HPTBW.CDT.notebook_signed,
      `HPTBW.CDT.notebook_A29,
      `HPTBW.CDT.unique_zero,
      `HPTBW.CDT.unique_A29,
      `HPTBW.CDT.unique_notebook,
      `HPTBW.CDT.notebook_sign,
      `HPTBW.CDT.isolated_counterexample,
      `HPTBW.P4.critical_sixth,
      `HPTBW.Six.fixed_depth,
      `HPTBW.Six.jac_ne,
      `HPTBW.Six.second,
      `HPTBW.Six.fourth,
      `HPTBW.Six.sixth,
      `HPTBW.Six.offdiag,
      `HPTBW.Six.centered,
      `HPTBW.Six.Detuned.diagonal,
      `HPTBW.Six.eigen_of_det,
      `HPTBW.Six.realize,
      `HPTBW.Six.unstable_root,
      `HPTBW.Six.reduction,
      `HPTBW.Six.critical_instability,
      `HPTBW.General.Leading.finite_exceptional_depths,
      `HPTBW.General.Leading.all_gaps,
      `HPTBW.General.Leading.coupling_analytic,
      `HPTBW.General.Leading.physical_eq,
      `HPTBW.General.physical_nonzero,
      `HPTBW.General.loc_analytic,
      `HPTBW.General.loc_shallow,
      `HPTBW.General.loc_correction,
      `HPTBW.General.slice_limit,
      `HPTBW.General.slice_nonzero,
      `HPTBW.General.Leading.slice_germ,
      `HPTBW.General.highest_jet,
      `HPTBW.General.Column.first,
      `HPTBW.General.Leading.Path.coupling_jet,
      `HPTBW.General.Leading.Path.coupling_limit,
      `HPTBW.General.Leading.growth_law,
      `HPTBW.Peak.Form.maximum,
      `HPTBW.Peak.growth,
      `HPTBW.Peak.generic,
      `HPTBW.AllOp.gap_zero,
      `HPTBW.AllOp.weighted_gap,
      `HPTBW.AllOp.reduction,
      `HPTBW.Discriminant.Reduction.expansion,
      `HPTBW.Discriminant.Reduction.maximum,
      `HPTBW.Center.Crossing.recenter,
      `HPTBW.Center.Crossing.normal,
      `HPTBW.Center.realGerm,
      `HPTBW.Morse.normal,
      `HPTBW.Physical.any_wavenumber,
      `HPTBW.Physical.branch_equivalence,
      `HPTBW.Physical.spectrum_iff,
      `HPTBW.Physical.spectral_pair,
      `HPTBW.Physical.p2,
      `HPTBW.Physical.p2_oval,
      `HPTBW.Physical.p2_ellipse,
      `HPTBW.Five.critical_instability,
      `HPTBW.CDT.square,
      `HPTBW.CDT.signed,
      `HPTBW.CDT.original_eq,
      `HPTBW.CDT.original_signed,
      `HPTBW.CDT.original_sign,
      `HPTBW.Center.secants,
      `HPTBW.Center.transfer_center,
      `HPTBW.Center.Joint.beta_transfer,
      `HPTBW.Six.match_limit,
      `HPTBW.AllOp.six_entry,
      `HPTBW.AllOp.six_beta,
      `HPTBW.AllOp.obstruction,
      `HPTBW.AllOp.eigen_of_zero,
      `HPTBW.AllOp.physical_reduction,
      `HPTBW.AllOp.symmetry,
      `HPTBW.AllOp.scalar_iff,
      `HPTBW.AllOp.crossing,
      `HPTBW.Center.Crossing.attained,
      `HPTBW.Center.Crossing.maximum,
      `HPTBW.AllOp.island,
      `HPTBW.AllOp.physical_peak,
      `HPTBW.AllOp.physical_rate,
      `HPTBW.AllOp.beta_limit,
      `HPTBW.AllOp.law_of_limit,
      `HPTBW.AllOp.all_depths,
      `HPTBW.AllOp.general_order,
      `HPTBW.AllOp.physical_collision,
      `HPTBW.AllOp.simultaneous,
      `HPTBW.AllOp.same_collision,
      `HPTBW.AllOp.quartic_counterexample,
      `HPTBW.AllOp.sixthRate_eq,
      `HPTBW.AllOp.GrowthLaw.unique,
      `HPTBW.AllOp.no_positive_quartic] do
    unless (out.find? n).isSome do throw <| IO.userError s!"missing {n}"
    IO.println s!"Checked {n}"
  IO.println "Project kernel replay successful"
