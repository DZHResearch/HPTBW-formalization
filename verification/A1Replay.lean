import Lean
import Lean.Replay
open Lean

def project (m : Name) := m == `Physical || m == `Conjecture || Name.isPrefixOf `HPTBW m

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut mods := #[`HPTBW.A1]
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
  if mods.size != 103 then throw <| IO.userError "wrong project module count"
  IO.println s!"{mods}"
  let env ← importModules imports {} 0
  let mut skipped := 0
  for (_,ci) in cs do
    if let .axiomInfo _ := ci then throw <| IO.userError s!"project axiom {ci.name}"
    if ci.isUnsafe || ci.isPartial then skipped := skipped+1
  IO.println s!"Unsafe or partial constants skipped by Lean.Replay: {skipped}"
  if skipped != 0 then throw <| IO.userError "incomplete replay"
  let out ← env.toKernelEnv.replay cs
  for n in [`HPTBW.Island.reductionOfGraph,
      `HPTBW.Island.local_spec,
      `HPTBW.Physical.p2,
      `HPTBW.Physical.pair_synthW,
      `HPTBW.Physical.readN_apply,
      `HPTBW.A1.chart,
      `HPTBW.A1.vec_eq,
      `HPTBW.A1.vec_snd,
      `HPTBW.A1.Chart.raw_analytic,
      `HPTBW.A1.Chart.lift,
      `HPTBW.A1.Chart.complexRoot,
      `HPTBW.A1.matchAll,
      `HPTBW.A1.toMode,
      `HPTBW.A1.Chart.dataBranch,
      `HPTBW.A1.splitRoots,
      `HPTBW.A1.sameSignRoots,
      `HPTBW.A1.DataBranch.eigen,
      `HPTBW.A1.Chart.spectrum,
      `HPTBW.A1.Chart.necessary,
      `HPTBW.A1.Chart.constantSign,
      `HPTBW.A1.edgePath,
      `HPTBW.A1.crossing,
      `HPTBW.A1.Chart.branches,
      `HPTBW.A1.Chart.sufficient,
      `HPTBW.A1.Chart.interior,
      `HPTBW.Physical.a1] do
    unless (out.find? n).isSome do throw <| IO.userError s!"missing {n}"
    IO.println s!"Checked {n}"
  IO.println "Project kernel replay successful"
