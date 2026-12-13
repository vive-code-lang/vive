-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.FileSignature

/-! Observe the declaring file of each short name used by a draft caller.
    A procedure may arrive through a transitive file import or have a
    different worker symbol under a named module. -/
namespace Migration
open Vive Lean

private def sourceNames (files : Source.Files) (families : Source.FamilyMap)
    (file : String) : List String := Id.run do
  let frame := files.preparedFrames.getD file {}
  let own := frame.scope
  let mut names := Std.HashSet.ofList (own.calls.typeOrigins.keys ++ own.codes.direct.keys ++
    own.codes.staticTables.keys ++ own.tables.keys ++ (families.getD file {}).keys)
  for (n,c) in own.calls.own do
    if c.origin.words.head? != some "private" then
      names := names.insert (c.frame.member.elim n (·.protocol))
  for n in (files.frameImports.getD file {}).ownInputs.keys do names := names.insert (n.drop 2)
  if let some m := files.declaredModule? file then
    let (_,public_) := Source.FileNames.ofModule m ""
    names := (names.insertMany public_.procedures.keys).insertMany public_.types.bindings.keys
  return names.toList

def fileNames (files : Source.Files) : Array (String × List String) :=
  let available := files.availableFamilies.toOption.getD {}
  files.texts.toArray.map fun (file,_) => (file,sourceNames files available file)

/-- The expanded rows include generic members that do not yet have a
    closed instance. Checked targets include methods and implicit calls. -/
def bindings (files : Source.Files) (path : String) (checked : Core.Checked) (source label : String) : Json := Id.run do
  let frame := files.preparedFrames.getD path {}
  let env := (files.frameImports.getD path {}).includeProvider frame.localScope
  let exports := fileNames files
  let mut used : Std.HashSet String := {}
  for p in checked.procs do
    if p.decl.origin == label then
      for l in p.decl.body do used := used.insertMany (Source.Targets.ofInstruction l.content)
  let text := source ++ frame.expansion.elim "" (fun e => "\n" ++ e.source)
  let words := Std.HashSet.ofList (text.split fun c => !c.isAlphanum && c != '_')
  let types := env.calls.nominals
  let names := {types with provider? := fun n => (env.codes.group? n).map Surface.Frame.CodeGroup.family <|> types.provider? n}
  let mut selected := #[]
  for name in words do
    if !Identifier.valid name then continue
    if let some target := names.opened? name then
      selected := selected.push #["types",name,target]
      used := used.insert target
    if let .ok (target,_) := env.calls.prefixTarget env.shapes default name then
      if target != name then
        selected := selected.push #["calls",name,target]
        used := used.insert target
    if env.calls.contains name || (env.calls.firstMember? name).isSome || (env.codes.group? name).isSome ||
        (env.codes.namedRows? name).isSome || (env.templates.lookup? name).isSome ||
        env.knowsType name || (env.inputTemplates.lookup? (".." ++ name)).isSome then
      used := used.insert name
  for alias in frame.localNames.aliases do used := used.insert alias.target
  let origins := used.toList.filterMap fun name => do
    let origin ← (env.calls.find? name).bind (·.modulePath) <|>
      (env.templates.lookup? name).map (·.file) <|>
      (env.inputTemplates.lookup? (".." ++ name)).map (·.file)
    return (name,origin)
  return Json.mkObj [("exports",toJson exports), ("reexports",toJson files.publicEdges.toList),
    ("origins",toJson origins),
    ("selected",toJson selected), ("used",toJson used.toList)]

end Migration
