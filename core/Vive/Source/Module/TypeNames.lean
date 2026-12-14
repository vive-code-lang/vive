-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Files
import Vive.Source.Paths

namespace Vive.Source

/-- Display an unambiguous declared module name or the shortest import
    qualifier chain. Only re-export qualifiers belong to a public view. -/
def Files.hiddenTypeNames (files : Files) (origin : String) (published : Symbols := {})
    (preferExports := false) : Symbols := Id.run do
  let scopes := files.importPlan.scopes
  let declared := fun file => (files.preambles[file]?.bind (·.owner?)).map (· ++ ".")
  -- A module name can coincide with another file's declaration or
  -- import qualifier. Mark it ambiguous only for distinct identities.
  let claim (stems : Std.HashMap String (Option String)) (name file : String) :=
    let owner := some file
    stems.insert name (if stems.getD name owner == owner then owner else none)
  let here := System.FilePath.mk origin
  let localName := (declared origin).getD (here.fileStem.getD "_source" ++ ".")
  let mut stems := claim {} localName origin
  let mut shadow := false
  let mut paths := ({} : Symbols).insert origin ""
  let mut queue := #[origin]
  for i in [:scopes.size] do
    -- A lexical view can still need selected procedure providers. A public
    -- view needs prefixes only for type owners outside the re-export graph.
    if i == queue.size then
      let remaining := if preferExports then
          files.names.fold (init := []) fun owners file scope =>
            if scope.own.nominals.isEmpty then owners else file :: owners
        else files.dependencies.getD origin []
      let roots := (remaining.filter (!paths.contains ·)).map fun dep =>
        let stem := (System.FilePath.mk dep).fileStem.getD dep ++ "."
        ((declared dep).getD stem,dep)
      for (label,dep) in roots do stems := claim stems label dep
      let dir := (System.FilePath.mk origin).parent.getD "."
      let roots := roots.map fun (label,dep) =>
        (if stems.getD label none == some dep then label else relativeImport dep dir ++ "::",dep)
      for (label,dep) in roots.mergeSort (fun a b => a.1 ≤ b.1) do
        if paths.contains dep then continue
        paths := paths.insert dep label
        if !preferExports && scopes.contains dep then queue := queue.push dep
    let some file := queue[i]? | break
    if let some name := declared file then stems := claim stems name file
    let qualifiers := (scopes.getD file {}).qualifiers
    let edges := if !preferExports then qualifiers.toArray else
      (files.preambles.getD file {}).items.filterMap fun row => do
        guard row.public_
        let alias ← row.alias
        return (alias,← qualifiers[alias]?)
    for (alias,dep) in edges.qsort (fun a b => a.1 < b.1) do
      let path := paths[file]! ++ alias ++ "."
      stems := claim stems path dep
      if path == localName then shadow := true
      if paths.contains dep then continue
      paths := paths.insert dep path
      if scopes.contains dep then queue := queue.push dep
  -- Generic contracts can qualify a captured local type with this file's
  -- name. An import with the same qualifier already owns that spelling.
  if shadow then paths := paths.insert origin (here.fileName.getD origin ++ "::")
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
