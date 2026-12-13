-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Files
import Vive.Source.Paths

namespace Vive.Source

/-- Display an unambiguous declared module name or the shortest import
    qualifier chain. In a public view, visit re-exports first. -/
def Files.hiddenTypeNames (files : Files) (origin : String) (published : Symbols := {})
    (preferExports := false) : Symbols := Id.run do
  let scopes := files.importPlan.scopes
  let declared := fun file => (files.preambles[file]?.bind (·.owner?)).map (· ++ ".")
  -- A module name can coincide with another file's declaration or
  -- import qualifier. Mark it ambiguous only for distinct identities.
  let claim (stems : Std.HashMap String (Option String)) (name file : String) :=
    let owner := some file
    stems.insert name (if stems.getD name owner == owner then owner else none)
  let mut stems := {}
  let mut paths := ({} : Symbols).insert origin ""
  let mut queue := #[origin]
  for i in [:scopes.size] do
    -- Selected procedure providers have no import qualifier. Traverse
    -- them after the real lexical paths so those paths keep precedence.
    if i == queue.size then
      let providers := (files.dependencies.getD origin []).filter (!paths.contains ·)
      let roots := providers.map fun dep =>
        let stem := (System.FilePath.mk dep).fileStem.getD dep ++ "."
        ((declared dep).getD stem,dep)
      for (label,dep) in roots do stems := claim stems label dep
      let dir := (System.FilePath.mk origin).parent.getD "."
      let roots := roots.map fun (label,dep) =>
        (if stems.getD label none == some dep then label else relativeImport dep dir ++ "::",dep)
      for (label,dep) in roots.mergeSort (fun a b => a.1 ≤ b.1) do
        if paths.contains dep then continue
        paths := paths.insert dep label
        if scopes.contains dep then queue := queue.push dep
    let some file := queue[i]? | break
    if let some name := declared file then stems := claim stems name file
    let qualifiers := (scopes.getD file {}).qualifiers
    let public_ := if !preferExports || qualifiers.size < 2 then {} else
      let imports := (files.preambles.getD file {}).items
      Std.HashSet.ofArray (imports.filterMap fun row => if row.public_ then row.alias else none)
    let order := fun (a b : String × String) =>
      if public_.isEmpty || public_.contains a.1 == public_.contains b.1 then decide (a.1 < b.1)
      else public_.contains a.1
    for (alias,dep) in qualifiers.toArray.qsort order do
      let path := paths[file]! ++ alias ++ "."
      stems := claim stems path dep
      if paths.contains dep then continue
      paths := paths.insert dep path
      if scopes.contains dep then queue := queue.push dep
  let mut names := published
  for (file,scope) in files.names do
    let header := declared file
    let owner := header.filter (fun name => stems.getD name none == some file)
    let moduleName := files.owners[file]?.map (fun n => if n.isEmpty then "" else n ++ ".")
    let some stem := moduleName <|> owner <|> paths[file]? | continue
    for (name,id) in scope.own.nominals do
      if header.isNone && published.contains id then continue
      names := names.insert id (stem ++ name)
  return names

end Vive.Source
