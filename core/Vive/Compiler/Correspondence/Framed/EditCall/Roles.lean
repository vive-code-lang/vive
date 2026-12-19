-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Frame.Contract
import Vive.Core.Result.Attach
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

structure Projection where
  root : String
  fields : List String
  src : Nat
  dst : Nat
  path : Core.PlacePath
  kind : Frame.Lifetime.Access
  first : Nat

def Projection.place (x : Projection) := ".".intercalate (x.root :: x.fields)

structure Opening where
  key : Nat
  loans : List Grants.Route
  projections : List Projection

/-- The call entry follows its field snapshots and implicit loans.
    Stop at any other lexical command, including a branch. -/
def Plan.opening (w : Plan) (s : Frame.Script) : Result Opening := do
  let first ← Capture.lookup s w.key
  let mut loans := []
  let mut projections := []
  for i in [first:s.forms.size] do
    match s.forms[i]? with
    | some (.effect (.borrow dst src ⟨false,[]⟩) _) =>
      loans := ⟨⟨src,{},src⟩,dst,.reference⟩ :: loans
    | some (.effect (.lend dst src n ty) _) =>
      loans := ⟨⟨src,{},src⟩,dst,.elements n ty⟩ :: loans
    | some (.effect (.host (.shareBytes dst src)) _) =>
      loans := ⟨⟨src,{},src⟩,dst,.shared⟩ :: loans
    | some (.effect op .next) =>
      let projection := match op with
        | .scalar dst (.project src path) => some (dst,src,path,Frame.Lifetime.Access.field)
        | .borrow dst src path => some (dst,src,path,Frame.Lifetime.Access.loan)
        | _ => none
      let some (dst,src,path,kind) := projection | break
      let _ :: slot :: root :: fields := s.frame.body[i]!.words | break
      unless FieldProjection.isActual slot do break
      let (root,fields) := s.operands.get.val.projection root fields
      projections := ⟨root,fields,src,dst,path,kind,i⟩ :: projections
    | _ => break
  return ⟨first + loans.length + projections.length,loans,projections⟩

/-- Repeated actuals can supply different descriptors and snapshots.
    Match each by its position and lexical source. -/
def Opening.slots (x : Opening) (s : Frame.Script) (names : List String) : Result (List Arg) := do
  if x.loans.isEmpty && x.projections.isEmpty then return ← names.mapM (Capture.operand s)
  let some (.effect (.call _ _ ids _) _) := s.forms[x.key]? | throw "missing storage invocation"
  let state := (ids.drop (ids.length - names.length)).toArray
  let loans := Std.HashMap.ofList (x.loans.map fun r => (r.target,r.slot))
  let fields := Std.HashMap.ofList (x.projections.map fun p => (p.dst,p.place))
  names.zipIdx.mapM fun (name,j) => do
    let some dst := state[j]? | throw "missing storage operand"
    let src := loans.getD dst dst
    if fields[src]? == some name && !s.operands.get.val.contains name then return .reg dst
    let arg ← Capture.operand s name
    return if arg == .reg src then .reg dst else arg

def Plan.operands (w : Plan) (s : Frame.Source) (file : String) (script : Frame.Script)
    (opening : Opening) : Result (List Arg) := do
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
  let extra ← memberSlots s.layouts file roles w.state (some s.declaration)
  opening.slots script (w.index :: extra)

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
  layouts : r.layouts = s.layouts
  operands : w.operands s q.decl.origin script r.toOpening = .ok (r.pos :: r.state)
  handler : expected = .ok r.handler

def roles (s : Frame.Source) (w : Plan) (script : Frame.Script) (q : CheckedProc) (expected := target s w) :
    Result {r // Resolved s w script q r expected} := do
  let recv ← owner s w script q
  let ⟨at_,mark⟩ ← Result.attach (w.opening script)
  match supplied : w.operands s q.decl.origin script at_ with
  | .ok (i :: xs) =>
    let ⟨n,hit⟩ ← Result.attach expected
    return ⟨⟨at_,recv.val.1,recv.val.2,i,xs,n,s.layouts⟩,mark,recv.property,rfl,supplied,hit⟩
  | .ok [] => throw "missing storage coordinate"
  | .error why => throw why

end Vive.Compiler.Correspondence.Framed.EditCall
