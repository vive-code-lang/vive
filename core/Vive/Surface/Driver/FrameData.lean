-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.CallJson
import Vive.Surface.Driver.FrameInput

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
      for name in labels symbol do rows := (name,info) :: rows
  return json rows

def exportedData (i : Input) : List (String × Json) :=
  let public_ := i.files.exports.getD i.root.file.get! {}
  if public_.tables.isEmpty then [] else [("tables",tables i public_.tables)]

end Vive.Surface.Driver.FrameRequest
