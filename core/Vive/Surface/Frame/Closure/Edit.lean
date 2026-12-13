-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Pending
import Vive.Surface.Frame.TypeAnnotation

/-! A resident editor can finish locally or leave its enclosing function.
    Only an editor with an enclosing exit needs a tagged worker result.
    Failure to enter the worker remains its ordinary refusal. -/
namespace Vive.Surface.Frame

inductive EditExit where
  | resume
  | leave (ok explicit : Bool)
  deriving BEq, Inhabited

def EditExit.tag : EditExit → String
  | .resume => "Yield"
  | .leave true true => "Return"
  | .leave false true => "Fail"
  | .leave true false => "Done"
  | .leave false false => "Refuse"

structure EditTarget where
  place : String
  owner : LogicalExits
  success : List String
  failure : List String
  leaves : Array EditExit := #[]

def EditTarget.nested (stem : String) (outer : Option EditTarget) (frame : Source.Signature)
    (owner : LogicalExits) : EditTarget := Id.run do
  let place := stem ++ "_exit"
  if let some e := outer then return {e with place,leaves := #[]}
  let types := Std.HashMap.ofList (frame.formals.map fun f => (f.name,f.type.getD "word"))
  let row := fun (roles : List String) => roles.map (types.getD · "word")
  return {place,owner,success := row owner.success,failure := row owner.failure}

def EditTarget.leaving (e : EditTarget) (arm : EditExit) :=
  if e.leaves.contains arm then e else {e with leaves := e.leaves.push arm}

def EditTarget.types (e : EditTarget) (ok : Bool) := if ok then e.success else e.failure

structure EditResult where
  destination : Source.Formal
  outputs : List Source.Formal
  arms : List (EditExit × List String)
  anchor? : Option String

/-- The retained resident stays in the frame. Fresh local results live
    inside the worker and travel only in the yielding alternative. -/
def EditTarget.result? (e : EditTarget) (ty : String) (frame : Source.Signature)
    (types : Std.HashMap String String) (continues : Bool) : Option EditResult := do
  guard (!e.leaves.isEmpty)
  let outputs := frame.formals.filter fun f => !f.live && frame.logical.any (·.success.contains f.name)
  let leaves := e.leaves.toList ++ if continues then [.resume] else []
  let arms := leaves.map fun arm => (arm, match arm with
    | .leave ok true => e.types ok
    | .leave _ false => []
    | .resume => outputs.map (fun f => f.type.getD "word"))
  let roots := (arms.flatMap Prod.snd).flatMap fun field =>
    ((field.splitOn "@")[1]?).elim [] (·.splitOn "|")
  let roots := roots.eraseDups
  let anchor? := roots.head?.bind (types[·]?)
  let anchor? := anchor?.map fun source =>
    let base := unanchored source
    if base.startsWith "ref<" then (base.drop 4).dropRight 1 else base
  let ty := if roots.isEmpty then ty else ty ++ "@" ++ String.intercalate "|" roots
  return ⟨{name := e.place,type := some ty,live := false}, outputs, arms, anchor?⟩

def EditResult.declaration (r : EditResult) :=
  let cases := r.arms.map fun (arm,types) =>
    arm.tag :: types.zipIdx.map fun (ty,i) => "v" ++ toString i ++ ":" ++ unanchored ty
  let anchor := r.anchor?.elim [] (fun ty => ["anchored",ty])
  ["private","variant",unanchored r.destination.type.get!] ++ anchor ++ ["="] ++ List.intercalate ["|"] cases

def EditResult.frame (r : EditResult) (f : Source.Signature) : Source.Signature :=
  let names := r.outputs.map (·.name)
  let entry := f.entry.filter fun field =>
    if let .slot arg := field then !names.contains arg.name else true
  let ok := (f.ok.fields.filter fun n => !names.contains n) ++ [r.destination.name]
  {f with entry := entry ++ [.slot r.destination], ok := {f.ok with fields := ok},
          logical := f.logical.map fun l => {l with success := [r.destination.name],defaults? := none}}

end Vive.Surface.Frame
