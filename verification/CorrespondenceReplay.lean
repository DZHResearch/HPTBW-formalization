import Lean
import Lean.Replay
open Lean

def project (m : Name) := m == `Physical || m == `Conjecture || Name.isPrefixOf `HPTBW m

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut mods := #[`HPTBW.P3Correspondence]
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
  for n in [`HPTBW.P3.critical_fifth, `HPTBW.Five.fixed_depth, `HPTBW.Five.jac_ne,
      `HPTBW.Five.second, `HPTBW.Five.fourth, `HPTBW.Five.offdiag, `HPTBW.Five.centered,
      `HPTBW.Five.Detuned.diagonal, `HPTBW.Five.realize, `HPTBW.Five.eigen_of_det,
      `HPTBW.Five.two_roots, `HPTBW.Physical.spectrum_iff, `HPTBW.Five.reduction,
      `HPTBW.Five.critical_instability, `HPTBW.CDT.reciprocity, `HPTBW.CDT.rows, `HPTBW.CDT.signed, `HPTBW.CDT.square, `HPTBW.CDT.zero_iff, `HPTBW.CDT.critical_zero, `HPTBW.CDT.counterexample] do
    unless (out.find? n).isSome do throw <| IO.userError s!"missing {n}"
    IO.println s!"Checked {n}"
  IO.println "Project kernel replay successful"
