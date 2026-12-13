-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Body
import Vive.Surface.Frame.Callable

/-! A resident editor can finish locally or leave its enclosing function.
    Only an editor with an enclosing exit needs a tagged worker result.
    Failure to enter the worker remains its ordinary refusal. -/
namespace Vive.Surface.Frame

structure Closure.Capture where
  name : String
  actual : String
  ty : String
  mode : CallMode
  deriving Inhabited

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
  taken : Std.HashSet String := {}
  yielded? : Option (Std.HashSet String) := none

def EditTarget.nested (stem : String) (outer : Option EditTarget) (frame : Source.Signature)
    (owner : LogicalExits) : EditTarget := Id.run do
  let place := stem ++ "_exit"
  if let some e := outer then return {e with place,leaves := #[],taken := {},yielded? := none}
  let types := Std.HashMap.ofList (frame.formals.map fun f => (f.name,f.type.getD "word"))
  let row := fun (roles : List String) => roles.map (types.getD · "word")
  return {place,owner,success := row owner.success,failure := row owner.failure}

def EditTarget.leaving (e : EditTarget) (arm : EditExit) :=
  if e.leaves.contains arm then e else {e with leaves := e.leaves.push arm}

def EditTarget.types (e : EditTarget) (ok : Bool) := if ok then e.success else e.failure

/-- A captured owner moved only in an enclosing exit is still live on
    local continuation. Returning to the saved editor state at an exit
    keeps transfers in its operands out of this set. -/
def EditTarget.take (e : EditTarget) (name : String) := {e with taken := e.taken.insert name}

/-- Yield paths share one physical exit, whose custody Core checks at
    every return. A nested arm can yield before its siblings leave. -/
def EditTarget.yielded (e : EditTarget) (after : Option EditTarget) :=
  {e with yielded? := after.map EditTarget.taken}

def EditTarget.localMoves (e : EditTarget) := e.yielded?.getD e.taken

/-- An arm ending in an enclosing exit contributes no transfers to a
    later local yield. Keep all the exit kinds that the arm discovered. -/
@[inline] def EditTarget.afterScope (outer inner : Option EditTarget) (leaving : String → Bool) : Option EditTarget :=
  if let some e := outer then
    if leaving e.place then inner.map fun i => {i with taken := e.taken} else inner
  else inner

/-- A refusal does not transfer exit operands. A capture consumed in
    the body follows the regular worker mask unless the enclosing
    refusal explicitly retains it. -/
def EditTarget.refusal (e : EditTarget) (f : Source.Signature) (captures : List Closure.Capture) : Source.Signature :=
  let kept := captures.filter fun c =>
    c.mode == .take && (!e.taken.contains c.name || e.owner.failure.contains c.name)
  if kept.isEmpty then f else {f with err := ⟨false, f.err.tokens f.entry ++ kept.map (·.name)⟩}

structure EditArm where
  exit : EditExit
  types : List String
  kept : List Closure.Capture

def EditArm.fields (arm : EditArm) := arm.types ++ arm.kept.map (·.ty)

structure EditResult where
  destination : Source.Formal
  outputs : List Source.Formal
  arms : List EditArm
  anchor? : Option String

def EditResult.kept (r : EditResult) (tag : String) :=
  (r.arms.find? (·.exit.tag == tag)).elim [] fun arm => arm.kept.map (·.name)

/-- The retained resident stays in the frame. Fresh local results live
    inside the worker and travel only in the yielding alternative. -/
def EditTarget.result? (e : EditTarget) (ty : String) (frame : Source.Signature)
    (types : Std.HashMap String String) (captures : List Closure.Capture) (continues : Bool) : Option EditResult := do
  guard (!e.leaves.isEmpty)
  let outputs := frame.formals.filter fun f => !f.live && frame.logical.any (·.success.contains f.name)
  let leaves := e.leaves.toList ++ if continues then [.resume] else []
  let moved := captures.filter (·.mode == .take)
  let resumed := moved.filter fun c => !e.localMoves.contains c.name
  let arms : List EditArm := leaves.map fun exit => match exit with
    | .leave ok true => ⟨exit,e.types ok,[]⟩
    | .leave ok false =>
      let roles := if ok then e.owner.success else e.owner.failure
      ⟨exit,[],moved.filter fun c => !e.localMoves.contains c.name || roles.contains c.name⟩
    | .resume => ⟨exit,outputs.map (fun f => f.type.getD "word"),resumed⟩
  let roots := (arms.flatMap EditArm.fields).flatMap fun field =>
    ((field.splitOn "@")[1]?).elim [] (·.splitOn "|")
  let roots := roots.eraseDups
  let anchor? := roots.head?.bind (types[·]?)
  let anchor? := anchor?.map fun source =>
    let base := unanchored source
    if base.startsWith "ref<" then (base.drop 4).dropRight 1 else base
  let ty := if roots.isEmpty then ty else ty ++ "@" ++ String.intercalate "|" roots
  return ⟨{name := e.place,type := some ty,live := false}, outputs, arms, anchor?⟩

def EditResult.declaration (r : EditResult) :=
  let cases := r.arms.map fun arm =>
    arm.exit.tag :: arm.fields.zipIdx.map fun (ty,i) => "v" ++ toString i ++ ":" ++ unanchored ty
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
