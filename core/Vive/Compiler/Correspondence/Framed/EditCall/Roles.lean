-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Frame.Contract
import Vive.Compiler.Correspondence.Framed.EditCall.Syntax
import Vive.Compiler.Correspondence.Framed.CallLocations
import Vive.Compiler.Correspondence.ResidentEdit.Worker

/-! An ordinary receiver occupies its named place. An exclusive
    child refers to the common owner and its declared pair of
    bounds. The remaining operands keep their authored order. -/
namespace Vive.Compiler.Correspondence.Framed.EditCall
open Core

def child? (s : Frame.Source) (w : Plan) : Option Nat := do
  let d ← (←s.slice?).original?
  (ExclusiveSlices.children d).findIdx? (·.name == w.owner)

inductive Owner (s : Frame.Source) (w : Plan) (script : Frame.Script) (q : CheckedProc) : Bool → List Nat → Prop where
  | whole (root : Capture.operand script w.owner = .ok (.reg dst)) (named : child? s w = none) :
      Owner s w script q false [dst]
  | child (named : child? s w = some j) (bounds : q.decl.childWindows[j]? = some window) :
      Owner s w script q true [0,window.first,window.count]

private def owner (s : Frame.Source) (w : Plan) (script : Frame.Script) (q : CheckedProc) :
    Result {a : Bool × List Nat // Owner s w script q a.1 a.2} :=
  match found : child? s w with
  | some j => match hit : q.decl.childWindows[j]? with
    | some _ => .ok ⟨(true,_),.child found hit⟩
    | none => .error s!"missing child bounds of '{w.owner}'"
  | none => match hit : Capture.operand script w.owner with
    | .ok (.reg i) => .ok ⟨(false,[i]),.whole hit found⟩
    | _ => .error s!"missing owner '{w.owner}'"

def target (s : Frame.Source) (w : Plan) : Result ProcInstance := do
  let (name,types) ← s.invocation w.symbol
  let some pr := s.slice? | throw "missing resident projection"
  return ⟨(pr.entry? name).getD name,types⟩

/-- Interpret a named cut with the file's own field visibility. Caller
    and handler can use different physical names for the same members. -/
def memberSlots (layouts : List Vive.Source.Module) (file : String) (labels roles : List String)
    (source? : Option Vive.Source.Declaration := none) : Result (List String) := do
  let roles := roles.filter (!Vive.Source.hasMarker · '@')
  if layouts.isEmpty then return roles
  unless roles.any ("%".isPrefixOf ·) do return roles
  let names := Std.HashMap.ofList (Frame.frameNamesAt layouts file)
  let scope : Frontend.Layouts.Scope := {layouts := ← Frontend.Layouts.frames layouts,names,roles := labels}
  let caller := source?.elim scope fun d =>
    scope.forEntry (d.procedure.elim [] fun p => (p.frame.bindFrames names).entry) (some file)
  Frontend.Layouts.bindArguments caller (some file) roles

def Plan.extraOperands (w : Plan) (s : Frame.Source) (file : String) (script : Frame.Script) : Result (List Arg) := do
  let roles := if s.layouts.isEmpty then [] else SourceSlots.protectedNames.filterMap fun (n,key) =>
    if script.operands.get.val.contains key then some n else none
  let slots ← memberSlots s.layouts file roles w.state (some s.declaration)
  slots.mapM (Capture.operand script)

structure Roles where
  key : Nat
  child : Bool
  receiver : List Nat
  pos : Arg
  state : List Arg
  handler : ProcInstance
  layouts : List Vive.Source.Module

def Roles.arguments (r : Roles) : List Arg := r.receiver.map (.reg ·) ++ r.pos :: r.state

structure Resolved (s : Frame.Source) (w : Plan) (script : Frame.Script) (q : CheckedProc) (r : Roles)
    (expected := target s w) : Prop where
  key : Capture.lookup script w.key = .ok r.key
  receiver : Owner s w script q r.child r.receiver
  pos : Capture.operand script w.index = .ok r.pos
  layouts : r.layouts = s.layouts
  state : w.extraOperands s q.decl.origin script = .ok r.state
  handler : expected = .ok r.handler

def roles (s : Frame.Source) (w : Plan) (script : Frame.Script) (q : CheckedProc) (expected := target s w) :
    Result {r // Resolved s w script q r expected} := do
  let recv ← owner s w script q
  match mark : Capture.lookup script w.key, index : Capture.operand script w.index,
        extra : w.extraOperands s q.decl.origin script, expected with
  | .ok pc,.ok i,.ok xs,.ok n => return ⟨⟨pc,recv.val.1,recv.val.2,i,xs,n,s.layouts⟩,mark,recv.property,index,rfl,extra,rfl⟩
  | .error e,_,_,_ | _,.error e,_,_ | _,_,.error e,_ | _,_,_,.error e => throw e

end Vive.Compiler.Correspondence.Framed.EditCall

