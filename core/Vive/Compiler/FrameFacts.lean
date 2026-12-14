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
  let slots := f.fields.map fun field => field.type.getD "vacant"
  Json.mkObj [("slots",toJson slots),("exposed",Json.mkObj exposed),("states",Json.mkObj states)]

/-- Named frames share one vocabulary across files, even when an import
    selects only a procedure with no branded slots. -/
def namedFrames (files : Source.Files) (modules : List Source.Module) : Except String (List FrameSyntax.Frame) :=
  let bound := files.texts.head?.bind fun src => files.frameImports[src.1]?
  match bound with
    | some imports => pure imports.frames.values
    | none => Frontend.Layouts.frames modules -- A physical file can skip the header pass.

/-- Review the types of precisely the layouts included in the query. -/
def frameSection (frames : List FrameSyntax.Frame) (entries? : Option (Array Source.Declaration) := none) :
    List (String × Json) × List String := Id.run do
  if frames.isEmpty then return ([],[])
  let mut rows := frames
  if let some entries := entries? then
    let names := entries.toList.flatMap fun d => d.procedure.get!.frame.entry.filterMap fun
      | .group token => (FrameSyntax.reference token).toOption.map Prod.fst
      | .slot slot => slot.brand.map (·.frame)
      | .capability _ => none
    rows := frames.filter fun row => names.contains row.name
  if rows.isEmpty then return ([],[])
  let facts := rows.map fun f => (f.name,frameLayout f)
  let slots := rows.flatMap fun f => f.fields.filterMap fun x =>
    x.type.filter fun ty => (Core.TypeExpr.builtinAtom ty).isNone
  return ([("frames",Json.mkObj facts)],slots)

end Vive.Compiler
