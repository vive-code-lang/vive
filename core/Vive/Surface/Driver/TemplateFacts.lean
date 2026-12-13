-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Files
import Vive.Surface.Driver.CallJson
import Vive.Surface.Driver.FrameSignature
import Vive.Surface.Frame.Family.StaticWord

namespace Vive.Surface.Driver
open Lean

private def roleFacts (r : Frame.PlaceTypes) (spell : String → String) : Json :=
  let named := r.named.toList.map fun (name,ty) =>
    let row := Json.mkObj <| [("type",toJson (spell ty)),("edit",toJson (r.editInputs.contains name))] ++
      Json.opt "local" (r.forBody.named[name]?.map spell)
    (name,reportOpening row r.inputOpenings[name]?)
  Json.mkObj <| Json.opt "default" (r.defaultType.map spell) ++ [("named",Json.mkObj named)]

/-- A default can mix fixed code reads with caller-supplied terms.
    Resolve each literal read in the same catalog used during expansion. -/
private def defaultConstants (f : Frame.DeclarationFamily) (b : Source.HeaderBindings) : List (String × Json) := Id.run do
  let mut items := []
  for i in [:f.parameters.size] do
    let some text := f.parameters[i]!.default? | continue
    unless text.contains ':' || text.contains '.' do continue
    let .ok ts := lex f.file text f.firstLine | continue
    let earlier := f.parameters.extract 0 i
    let codes := b.books f.file
    for j in [:ts.size] do
      if j > 0 && [".",":"].contains ts[j-1]!.text then continue
      let first := ts[j]!
      if earlier.any (·.key == first.text) then continue
      let extra ← match Frame.Codes.codeAt? first.text ts j codes with
        | some label => pure label.extra
        | none =>
          let (name,n) := Frame.Logical.signatureAt ts j
          unless name.text.endsWith ".len" do continue
          pure n
      let term := ts.extract j (j+1+extra)
      let .ok value := Frame.StaticWord.named (.pure (.ok codes)) f.file term first.toSite | continue
      items := (String.join (term.toList.map (·.text)),integerJson value.number) :: items
  return items

/-- Both file and package views use the defining header reader. The package
    contract keeps canonical identities. File queries display lexical names. -/
def templateFacts (files : Source.Files) (selected : Source.Symbols)
    (display? : Option Frame.TypeNames := none) : Except String (Json × List String) := do
  if selected.isEmpty then return (Json.mkObj [],[])
  let spell := display?.elim id (·.resolve)
  let wanted := Std.HashSet.ofList selected.values
  let mut facts : Std.HashMap String Json := {}
  let mut types := []
  for (file,names) in files.names do
    let defs := files.families.getD file {}
    let groups := (files.frameImports.getD file {}).ownInputs
    for (name,symbol) in names.own.templates do
      unless wanted.contains symbol do continue
      let some f := defs[name]? <|> groups[name]? | continue
      let captures := templateCaptures f names.nominals
      types := captures.values ++ types
      let schema := templateSchema f (display?.getD {}) (captures := captures)
      let mut row := schema.setObjVal! "arithmetic" (toJson f.arithmetic.text)
      if display?.isNone then row := row.setObjVal! "name" (toJson symbol)
      if f.assembly || display?.isNone then row := row.setObjVal! "assembly" (toJson f.assembly)
      if let some g := f.inputs? then types := g.val.map (·.ty) ++ types
      let bindings := (files.readerInputs?.map (·.bindings file)).get!
      let constants := defaultConstants f bindings
      unless constants.isEmpty do row := row.setObjVal! "constants" (Json.mkObj constants)
      unless f.roles.isEmpty do
        let roles ← bindings.enter (.family f.arithmetic f.definitionId f.roles) {}
        row := row.setObjVal! "roles" (roleFacts roles spell)
        types := roles.defaultType.toList ++ roles.named.values ++ types
      facts := facts.insert symbol row
  let rows := selected.toList.filterMap fun (name,id) => facts[id]?.map (name,·)
  return (Json.mkObj rows,typeRoots types)

end Vive.Surface.Driver
