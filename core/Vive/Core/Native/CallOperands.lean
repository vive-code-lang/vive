-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Arguments
import Vive.Core.Parallel.Site
import Vive.Core.Native.Operands

namespace Vive.Core.Native

/-- A frame adapter must retain any specialized route selected for this call. -/
def Emitter.ordinaryCall (e : Emitter) (pc : Nat) : Bool :=
  !e.frames.tails.contains (e.proc.decl.name,pc) && !e.direct.contains pc &&
    !e.finiteCaller.any (fun c => (c.calls.lookup pc).isSome)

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
    let (outside,child) := e.byteWindow a.ty parent w.start w.count (stride := w.stride)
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
