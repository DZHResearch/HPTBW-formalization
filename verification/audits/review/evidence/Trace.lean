import Physical
open Lean

-- Read-only query for the elaborated types and proof terms.
#eval show CoreM Unit from do
  let env ← getEnv
  let modName := fun n => (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!) |>.getD Name.anonymous
  let localDecl := fun n => let m := modName n; Name.isPrefixOf `HPTBW m || m == `Physical || m == `Conjecture
  let mut todo := #[`HPTBW.Physical.any_wavenumber]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.checked.get.find? n | throwError "missing {n}"
    let t := info.type.getUsedConstants
    let p := match info with
      | .defnInfo v => v.value.getUsedConstants
      | .thmInfo v => v.value.getUsedConstants
      | .opaqueInfo v => v.value.getUsedConstants
      | .inductInfo v => v.ctors.toArray
      | _ => #[]
    let a := t.filter localDecl
    let b := p.filter localDecl
    IO.println s!"{modName n}\t{n}\t{String.intercalate "|" (a.toList.map toString)}\t{String.intercalate "|" (b.toList.map toString)}"
    todo := todo ++ a ++ b
#print axioms HPTBW.Physical.any_wavenumber

