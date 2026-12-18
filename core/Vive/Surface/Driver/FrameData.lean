-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.FrameFacts
import Vive.Surface.Driver.FrameInput
import Vive.Surface.Driver.TemplateFacts

namespace Vive.Surface.Driver.FrameRequest
open Lean

/-- Indexed cells, including packed bytes and offsets, live in the checked
    lookup worker. Source line counts would miscount empty and unequal rows. -/
private def tables (i : Input) (published : Source.Symbols) (links : SelectionNames) : Json := Id.run do
  let mut values : Std.HashMap String (Array UInt64) := {}
  for p in i.checked.procs do
    if let some (.step (.lookup _ t) ..) := (p.code[0]? : Option Core.Instr) then
      values := values.insert p.decl.name t.words
  let cells := fun symbol ty =>
    Compiler.indexedCells ty (values[symbol]!.map toString)
  let labels := published.labels
  let preferred := Source.preferredNames published
  let mut rows := []
  for m in i.root :: i.dependencies do
    for d in m.declarations do
      if d.isCodeColumn then continue
      let head := d.tableHeader
      let symbol ← match head with
        | ["static","table",name] | "table" :: name :: _ => pure name
        | _ => continue
      let fields := if d.isPrivate then [] else labels.columnNames symbol
      let exposed := labels.spellings symbol ++ fields
      if exposed.isEmpty then continue
      let key := links.spell symbol
      let table := fun ty => (cells symbol ty).setObjVal! "name" (.str key)
      let info ← match head with
        | ["static","table",_] => pure (Compiler.staticTableShape d key)
        | ["table",_,ty] => pure (table ty)
        | ["table",_,ty,"offsets",index,width] =>
          let bounds := cells index width
          let bounds := (preferred[index]?).elim bounds (fun n => bounds.setObjVal! "name" (.str n))
          pure ((table ty).setObjVal! "offsets" bounds)
        | _ => continue
      for name in exposed do rows := (name,info) :: rows
  return json rows

def exportedData (i : Input) (links : SelectionNames) (types : Frame.TypeNames) (qualified : Frame.TypeBindings) : Except String (List (String × Json) × List String) := do
  let file := i.root.file.get!
  let names := i.files.exports.getD file {}
  let mut result := []
  unless names.tables.isEmpty do result := [("tables",tables i names.tables links)]
  unless names.protocols.isEmpty do
    let ordered := names.protocols.toList.map fun (name,siblings) => (name,toJson siblings)
    result := ("protocols",json ordered) :: result
  unless names.codes.isEmpty do
    let labels := names.codes.labels
    let variants := Std.HashSet.ofList (i.checked.records.filterMap fun r =>
      if r.cases.isEmpty then none else some r.name)
    let mut codes := []
    for m in i.root :: i.dependencies do
      for d in m.declarations do
        let "codes" :: key :: _ := d.words | continue
        -- A variant already publishes its readable alternatives as a nominal.
        if variants.contains key then continue
        let aliases := labels.spellings key
        if aliases.isEmpty then continue
        let row ← Compiler.codeFamily (links.spell key) d
        for label in aliases do codes := (label,row) :: codes
    unless codes.isEmpty do result := ("codes",json codes) :: result
  if names.templates.isEmpty then return (result,[])
  let (forms,roots) ← definitionFacts i.files names.templates (some types) qualified links
  return (("templates",forms) :: result,roots)

end Vive.Surface.Driver.FrameRequest
