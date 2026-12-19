-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Frame.Contract
import Vive.Compiler.Correspondence.Framed.EditCall.Syntax
import Vive.Compiler.Correspondence.Framed.CallLocations
import Vive.Compiler.Correspondence.ResidentEdit.Worker
import Vive.Compiler.Correspondence.Framed.Grants.Borrowing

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
def memberSlots (layouts : Frame.Schemas) (file : String) (labels roles : List String)
    (source? : Option Vive.Source.Declaration := none) : Result (List String) := do
  let roles := roles.filter (!Vive.Source.hasMarker · '@')
  if layouts.modules.isEmpty then return roles
  unless roles.any ("%".isPrefixOf ·) do return roles
  let scope ← layouts.scope file
  let caller := source?.elim scope fun d =>
    scope.forEntry (d.procedure.elim [] fun p => (p.frame.bindFrames scope.names).entry) (some file)
  Frontend.Layouts.bindArguments {caller with roles := labels} (some file) roles

def Plan.extraOperands (w : Plan) (s : Frame.Source) (file : String) (script : Frame.Script) : Result (List Arg) := do
  let roles := if s.layouts.modules.isEmpty then [] else SourceSlots.protectedNames.filterMap fun (n,key) =>
    if script.operands.get.val.contains key then some n else none
  -- Only an explicit marker can span several formal positions. Blank
  -- the range to check the written token and its actual storage width.
  if w.extra.positions.any (fun p => !p.2.isEmpty) then
    let explicit ← forwarded (places w.written) (w.extra.positions.map fun _ => "") id
    for (key,cols) in w.extra.positions, n in explicit do
      unless cols.isEmpty do
        let members ← memberSlots s.layouts file roles [n] (some s.declaration)
        unless key == n && Vive.Source.hasMarker n '%' && members.length == cols.length do
          throw "different storage width in handler range"
  let slots ← memberSlots s.layouts file roles w.state (some s.declaration)
  slots.mapM (Capture.operand script)

structure Opening where
  key : Nat
  loans : List Grants.Route

/-- Implicit loans precede the callback. Stop at the first
    other statement, including any branch or unrelated call. -/
def Plan.opening (w : Plan) (s : Frame.Script) : Result Opening := do
  let first ← Capture.lookup s w.key
  let mut loans := []
  for i in [first:s.forms.size] do
    match s.forms[i]? with
    | some (.effect (.borrow dst src ⟨false,[]⟩) _) =>
      loans := ⟨⟨src,{},src⟩,dst,.reference⟩ :: loans
    | some (.effect (.lend dst src n ty) _) =>
      loans := ⟨⟨src,{},src⟩,dst,.elements n ty⟩ :: loans
    | some (.effect (.host (.shareBytes dst src)) _) =>
      loans := ⟨⟨src,{},src⟩,dst,.shared⟩ :: loans
    | _ => break
  return ⟨first + loans.length,loans⟩

/-- The same actual may supply several different descriptors. Recover
    each issued slot by its position and its lexical source. -/
def Opening.slots (x : Opening) (s : Frame.Script) (args : List Arg) : List Arg := Id.run do
  if x.loans.isEmpty then return args
  let some (.effect (.call _ _ ids _) _) := s.forms[x.key]? | return args
  let state := (ids.drop (ids.length - args.length)).toArray
  return args.mapIdx fun j a =>
    let loan := x.loans.find? fun r => a == .reg r.slot && state[j]? == some r.target
    (loan.map (fun r => .reg r.target)).getD a

structure Roles extends Opening where
  child : Bool
  receiver : List Nat
  pos : Arg
  state : List Arg
  handler : ProcInstance
  layouts : Frame.Schemas

def Roles.arguments (r : Roles) : List Arg := r.receiver.map (.reg ·) ++ r.pos :: r.state

structure Resolved (s : Frame.Source) (w : Plan) (script : Frame.Script) (q : CheckedProc) (r : Roles)
    (expected := target s w) : Prop where
  key : w.opening script = .ok r.toOpening
  receiver : Owner s w script q r.child r.receiver
  pos : Capture.operand script w.index = .ok r.pos
  layouts : r.layouts = s.layouts
  state : (w.extraOperands s q.decl.origin script).map (r.toOpening.slots script) = .ok r.state
  handler : expected = .ok r.handler

def roles (s : Frame.Source) (w : Plan) (script : Frame.Script) (q : CheckedProc) (expected := target s w) :
    Result {r // Resolved s w script q r expected} := do
  let recv ← owner s w script q
  match mark : w.opening script, index : Capture.operand script w.index,
        extra : w.extraOperands s q.decl.origin script, expected with
  | .ok at_,.ok i,.ok xs,.ok n =>
    return ⟨⟨at_,recv.val.1,recv.val.2,i,at_.slots script xs,n,s.layouts⟩,mark,recv.property,index,rfl,by rw [extra]; rfl,rfl⟩
  | .error e,_,_,_ | _,.error e,_,_ | _,_,.error e,_ | _,_,_,.error e => throw e

end Vive.Compiler.Correspondence.Framed.EditCall

