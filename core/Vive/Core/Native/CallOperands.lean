-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallAccess
import Vive.Core.Parallel.Site
import Vive.Core.Native.Operands

namespace Vive.Core.Native

/-- Only an address can replace the caller's whole slot. The other
    forms give the worker a value or a temporary descriptor. -/
inductive Passing where
  | address | value | scalarCopy
  | readOnly (value : Bool)
  | window (range : CallWindow) (value guard : Bool)
  deriving Inhabited

structure Argument where
  slot : Nat
  ty : Ty
  passing : Passing
  deriving Inhabited

def Argument.writes (a : Argument) : Bool := a.passing matches .address

def arguments (typeAt : Nat → Result Ty) (views : Thunk (Std.HashSet Nat)) (values : List Nat)
    (formals : List Slot) (args : List Nat) (windows : List CallWindow) : Result (List Argument) :=
  (args.zip formals).zipIdx.mapM fun ((i,formal),pos) => do
    let value := values.contains pos
    if let some w := windows.find? (·.position == pos) then
      return ⟨i,formal.ty,.window w value (w.needsBounds args windows)⟩
    let actual ← typeAt i
    let localView := !value && formal.live && formal.ty.isWindow && !formal.ty.isExclusiveView &&
      views.get.contains i
    if actual.reborrowsAs formal.ty || localView then return ⟨i,formal.ty,.readOnly value⟩
    -- Repeated read-only scalars need distinct objects at a restrict boundary.
    let mode := if value then .value
      else if formal.ty.isScalar && args.count i > 1 then .scalarCopy
      else Passing.address
    return ⟨i,formal.ty,mode⟩

def Argument.render (e : Emitter) (joined : Bool) (a : Argument) : String × Option String :=
  let parent := e.place a.slot
  let temporary := fun (value : Bool) (expr : String) =>
    if value then expr else "vv_arg_address(" ++ expr ++ ")"
  match a.passing with
  | .address => (if joined then "&(" ++ parent ++ ")" else "&" ++ parent,none)
  | .value => (parent,none)
  | .scalarCopy => (temporary false ("VV_LITERAL(" ++ e.layout.ctype a.ty ++ "){ " ++ parent ++ " }"),none)
  | .readOnly value => (temporary value ("VV_LITERAL(vv_bytes){ " ++ parent ++ ".data, " ++ parent ++ ".len }"),none)
  | .window w value guard =>
    let (outside,child) := e.byteWindow a.ty parent w.start w.count
    (temporary value child,if guard then some outside else none)

def renderArguments (e : Emitter) (plan : List Argument) : Array String × Array String :=
  plan.foldl (fun (actuals,guards) a =>
    let (value,guard) := a.render e false
    (actuals.push value,guard.elim guards guards.push)) (#[],#[])

def Emitter.joinActuals (e : Emitter) (arm : Parallel.Arm) : Result (List String) := do
  let callee ← lookupProc e.graph arm.name
  let plan ← arguments e.typeAt e.callViews (e.inputs[arm.name]?.getD []) callee.decl.args arm.slots []
  return plan.map (·.render e true |>.1)

def Emitter.callActuals (e : Emitter) (name : String) (formals : List Slot) (args : List Nat)
    (windows : List CallWindow) : Result (Array String × Array String) :=
  (arguments e.typeAt e.callViews (e.inputs[name]?.getD []) formals args windows).map (renderArguments e)

end Vive.Core.Native
