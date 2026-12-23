import Lean
import Lean.Replay
open Lean

def project (m : Name) := m == `Physical || m == `Conjecture || Name.isPrefixOf `HPTBW m

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut mods := #[`HPTBW.A3]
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
  for n in [`HPTBW.A3.scaled,
      `HPTBW.A3.kernel,
      `HPTBW.A3.reconstruct,
      `HPTBW.A3.analytic_mix,
      `HPTBW.A3.initial,
      `HPTBW.A3.collision,
      `HPTBW.A3.physical,
      `HPTBW.A3.synthesis_coeff,
      `HPTBW.A3.same_mode,
      `HPTBW.A3.branch,
      `HPTBW.A3.family,
      `HPTBW.A3.a3,
      `HPTBW.AllOp.crossing,
      `HPTBW.Center.Crossing.recenter,
      `HPTBW.AllOp.germMatches,
      `HPTBW.symmetric_germ] do
    unless (out.find? n).isSome do throw <| IO.userError s!"missing {n}"
    IO.println s!"Checked {n}"
  IO.println "Project kernel replay successful"
