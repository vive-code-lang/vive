-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Files
import Lean.Data.Json

namespace Vive.Compiler
open Lean

/-- A client can name the exposed fields and every declared state.
    Ordinals describe the storage without revealing private field names. -/
def frameLayout (f : FrameSyntax.Frame) : Json :=
  let positions := fun (names : List String) => f.fields.zipIdx.filter fun (field,_) => names.contains field.name
  let exposed := (positions f.exposed).map fun (field,n) => (field.name,toJson n)
  let states := f.states.map fun (name,live) => (name,toJson ((positions live).map Prod.snd))
  let slots := f.fields.map fun field => (Frontend.Layouts.memberType field.kind).getD "vacant"
  Json.mkObj [("slots",toJson slots),("exposed",Json.mkObj exposed),("states",Json.mkObj states)]

/-- Named frames share one vocabulary across files, even when an import
    selects only a procedure with no branded slots. -/
def namedFrameFacts (files : Source.Files) (modules : List Source.Module) : Except String (List (String × Json)) := do
  let bound := files.texts.head?.bind fun src => files.frameImports[src.1]?
  let frames ← match bound with
    | some imports => pure imports.frames.values
    | none => Frontend.Layouts.frames modules -- A physical file can skip the header pass.
  return frames.map fun f => (f.name,frameLayout f)

def frameSection (frames : List (String × Json)) (entries? : Option (Array Source.Declaration) := none) :
    List (String × Json) := Id.run do
  if frames.isEmpty then return []
  let mut rows := frames
  if let some entries := entries? then
    let names := entries.toList.flatMap fun d => d.procedure.get!.frame.entry.filterMap fun
      | .group token => (FrameSyntax.reference token).toOption.map Prod.fst
      | .slot slot => slot.brand.map (·.frame)
      | .capability _ => none
    rows := frames.filter fun row => names.contains row.1
  return if rows.isEmpty then [] else [("frames",Json.mkObj rows)]

end Vive.Compiler
