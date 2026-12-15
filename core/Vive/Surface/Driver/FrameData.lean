-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.CallJson
import Vive.Surface.Driver.FrameInput
import Vive.Surface.Driver.TemplateFacts

namespace Vive.Surface.Driver.FrameRequest
open Lean

/-- Indexed cells, including packed bytes and offsets, live in the checked
    lookup worker. Source line counts would miscount empty and unequal rows. -/
private def tables (i : Input) (published : Source.Symbols) : Json := Id.run do
  let mut sizes : Std.HashMap String Nat := {}
  for p in i.checked.procs do
    if let some (.step (.lookup _ t) ..) := (p.code[0]? : Option Core.Instr) then
      sizes := sizes.insert p.decl.name t.words.size
  let cells := fun symbol ty => json [("type",.str ty),("length",toJson sizes[symbol]!)]
  let labels := published.labels
  let preferred := Source.preferredNames published
  let mut rows := []
  for m in i.root :: i.dependencies do
    for d in m.declarations do
      let (symbol,info) ← match d.tableHeader with
        | ["static","table",name] =>
          pure (name,json [("columns",toJson d.body[0]!.words.length),("length",toJson d.body.size)])
        | ["table",name,ty] => pure (name,cells name ty)
        | ["table",name,ty,"offsets",index,width] =>
          let bounds := cells index width
          let bounds := (preferred[index]?).elim bounds (fun n => bounds.setObjVal! "name" (.str n))
          pure (name,(cells name ty).setObjVal! "offsets" bounds)
        | _ => continue
      let fields := if d.isPrivate then [] else labels.columnNames symbol
      for name in labels.spellings symbol ++ fields do rows := (name,info) :: rows
  return json rows

private def codeFamily (g : Frame.CodeGroup) : Json :=
  let members := g.members.map fun (name,value) =>
    json [("name",.str name),("value",integerJson value)]
  let info := json [("members",.arr members)]
  let columns := g.attributes.bind fun a => Frame.CodeColumns.schema? a.declaration
  columns.elim info (fun fields => info.setObjVal! "columns" (toJson fields))

def exportedData (i : Input) (types : Frame.TypeNames) (qualified : Frame.TypeBindings) : Except String (List (String × Json) × List String) := do
  let file := i.root.file.get!
  let names := i.files.exports.getD file {}
  let mut result := []
  unless names.tables.isEmpty do result := [("tables",tables i names.tables)]
  unless names.protocols.isEmpty do
    let ordered := names.protocols.toList.map fun (name,siblings) => (name,toJson siblings)
    result := ("protocols",json ordered) :: result
  unless names.codes.isEmpty do
    let catalog := (i.files.frameImports.getD file {}).codes
    let codes := names.codes.toList.filterMap fun (label,symbol) => do
      -- A variant already publishes its readable alternatives as a nominal.
      guard (!names.nominals.contains label)
      let group ← catalog.group? label <|> catalog.provider? symbol
      return (label,codeFamily group)
    unless codes.isEmpty do result := ("codes",json codes) :: result
  if names.templates.isEmpty then return (result,[])
  let (forms,roots) ← templateFacts i.files names.templates (some types) qualified
  return (("templates",forms) :: result,roots)

end Vive.Surface.Driver.FrameRequest
