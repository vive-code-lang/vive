-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.CallInputs

/-! Calls have one ordered physical frame and two publication plans.
    On refusal an unbound fresh result is disposed. A bound result is
    published before the enclosing refusal handler resumes. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Site)
open Surface.Frame (Callable)

inductive Destination where
  | place (resolved : String)
  | binding (key : String) (fresh : Bool)

def Destination.type? : Destination → Read (Option String)
  | .place n => typeOf n
  | .binding key fresh => do
    let ty ← if fresh then pure none else typeOf key
    return ty <|> (← read).source.defaults.named[key]?

def Destination.allocate (d : Destination) (ty : String) : Read String :=
  match d with
  | .place n => pure n
  | .binding key true => introduce key ty
  | .binding key false => ensure key ty

private def instanceFor (sig : Callable) (actual : Bindings) (dest : List Destination) : Read Callable := do
  if sig.typeParams.isEmpty then return sig
  let inputs ← sig.inputs.filterMapM fun f => do
    let place := (actual.lookup f.name).get!
    let ty := (← typeOf place) <|> if place.front.isDigit then some "word" else none
    return ty.map (f, ·)
  let results ← (sig.successResults.zip dest).filterMapM fun (f, d) => do
    return (← d.type?).map (f, ·)
  liftM ((← read).calls.inferStorage sig (inputs ++ results).toArray)

structure CallFrame where
  signature : Callable
  inputs : Bindings
  vacant : Bindings
  destinations : Option Bindings

def CallFrame.slot (cs : CallFrame) (f : Source.Formal) :=
  ((if f.live then cs.inputs else cs.vacant).lookup f.name).get!

def CallFrame.row (cs : CallFrame) := cs.signature.frame.formals.map cs.slot

/-- The key at each occupied position selects its evaluated input.
    A vacant position uses the result storage with the same formal name. -/
theorem CallFrame.actual (cs : CallFrame) {i : Nat} (formal : cs.signature.frame.formals[i]? = some f)
    (found : (if f.live then cs.inputs else cs.vacant).lookup f.name = some place) :
    cs.row[i]? = some place := by
  simp [CallFrame.row, formal, CallFrame.slot, found]

private def prepare (sig : Callable) (inputs : Bindings) (outs : Option (List Destination)) : Read CallFrame := do
  let callee ← instanceFor sig inputs (outs.getD [])
  let type := fun (f : Source.Formal) =>
    Surface.Frame.callPlaceType ((f.type <|> callee.frame.resultType f.name).getD "word")
      (fun n => (inputs.lookup n).getD n)
  let destinations ← outs.mapM fun places => do
    unless places.length = callee.successResults.length do throw "result binding arity"
    (callee.successResults.zip places).mapM fun (f, d) => do
      return (f.name, ← d.allocate (type f))
  let vacants := callee.frame.formals.filter (!·.live)
  let fresh ← vacants.mapM fun f => do
    let ty := type f
    let dst := if Surface.Frame.isBorrowedPlace ty then (destinations.bind (·.lookup f.name)) else none
    return (f.name, ← result dst ty)
  return ⟨callee, inputs, fresh, destinations⟩

inductive Transfer where
  | publish (src dst : String)
  | release (src : String)

def CallFrame.transfer (cs : CallFrame) (f : Source.Formal) : Transfer :=
  let src := cs.slot f
  match cs.destinations.bind (·.lookup f.name) with
  | some dst => .publish src dst
  | none => .release src

def CallFrame.refused (cs : CallFrame) : List Transfer :=
  let declared := cs.signature.failureResults.map (·.name)
  let slots := cs.signature.frame.formals.filter (fun f => !f.live && declared.contains f.name)
  slots.map cs.transfer

/-- Only fresh slots carried by the refusal exit move or dispose a
    value. A live input and a success-only result are outside this plan. -/
theorem CallFrame.refusal_iff (cs : CallFrame) :
    t ∈ cs.refused ↔ ∃ f ∈ cs.signature.frame.formals, f.live = false ∧
      f.name ∈ cs.signature.failureResults.map (·.name) ∧ cs.transfer f = t := by
  simp only [CallFrame.refused, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem, and_assoc]

private def publish (site : Site) (src dst : String) : Read Unit := do
  if src = dst then return
  let ty ← typeOf src
  if ty == some "word" || (ty == some "bool" && (← typeOf dst) == some "word") then
    discard <| put site (some dst) src
    effect site "clear" [src]
  else effect site "move" [src, dst]

def decline (site : Site) : Read Unit := do
  if let some parent := (← get).scope.handler then goto site parent else finish site false

private def CallFrame.invoke (cs : CallFrame) (t : Surface.Token) : Read Unit := do
  let site := t.toSite
  let call := fun route => effect site "call" (t.text :: cs.row) route
  if cs.refused.isEmpty then return ← call .propagate
  let ready ← label
  let refused ← label
  call (.branch ready refused)
  mark site refused
  for tr in cs.refused do
    match tr with
    | .release p => effect site "drop" [p]
    | .publish p dst => publish site p dst
  decline site
  mark site ready

private def CallFrame.accepted (cs : CallFrame) (site : Site) : Read (List String) := do
  let saved ← cs.signature.successResults.mapM fun f => do
    let src := cs.slot f
    if !f.live then return src
    let dst ← temporary ((← typeOf src).getD (f.type.getD "word"))
    effect site "move" [src, dst]
    return dst
  if let some destinations := cs.destinations then
    let dst := destinations.map Prod.snd
    for (src, target) in saved.zip dst do publish site src target
    return dst
  if let [src] := saved then
    if (← typeOf src) == some "word" then
      let result ← temporary
      publish site src result
      return [result]
  return saved

def Callee.bind (callee : Callee) (given : List Input) (dest : Option (List Destination)) : Read (List String) := do
  let supplied ← callee.inputs given
  let plan ← prepare callee.signature supplied dest
  plan.invoke callee.target
  plan.accepted callee.target.toSite

end Vive.Compiler.Correspondence.Framed
