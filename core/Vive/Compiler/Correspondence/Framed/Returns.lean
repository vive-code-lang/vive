-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Values
import Vive.Compiler.Correspondence.Framed.Tuples

/-! Interpret logical exits. The lexical markers name an operand's
    evaluation, its publication and the final return independently of
    any selected instruction address. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr Site)

private structure Held where
  destination : String
  place : String
  saved : String
  readAt : String

private def inspect (dst : String) (e : Expr) (later : Bool) : Read Held := do
  let ty := (← typeOf dst).getD "word"
  if let .name token := e then
    if (← name token.text) == dst then
      let tag ← checkpoint e.site
      let held ← hold e dst later
      return ⟨dst, dst, held.saved, tag⟩
  let slot := (← read).calls.resultPlace ty
  let storage ← if slot.direct then pure dst else temporary slot.ty
  let from_ ← if ty == "word" then Tuple.simple e else pure none
  let inspected ← from_.mapM fun p => do return (p, ← checkpoint e.site)
  let saved ← valueInto e storage
  if slot.direct && (← get).scope.rescue.target.isNone &&
      !(← read).source.body.logical.any (·.failure.contains dst) then
    register e.site ["drop",dst] false
  if let some (p, at_) := inspected then return ⟨dst, p, saved, at_⟩
  return ⟨dst, saved, saved, ← checkpoint e.site⟩

private def stage (destinations : List String) (exprs : List Expr) : Read (List Held) := stageOperands do
  let checked ← Tuple.prepare destinations exprs Held.saved fun dst e later ready => do
    if let some src := ready then return ⟨dst,src,src,← checkpoint e.site⟩
    inspect dst e later
  return checked.val

private def Held.publish (site : Site) (x : Held) : Read ReturnedPlace := do
  let write ← checkpoint site
  if x.destination != x.saved then
    if (← typeOf x.destination) == some "word" then effect site "set" [x.destination, x.saved]
    else effect site "move" [x.saved, x.destination]
  return ⟨x.place,x.saved,x.destination,x.readAt,write⟩

private def destination (dst : String) (e : Expr) : Read String := do
  let names := (← get).scope.names
  let source? := match e with
    | .name token => some token
    | _ => Surface.Frame.movedField? names.place e
  if let some token := source? then
    if (← name token.text) == dst then return dst
  valueInto e dst

private def single (scope : ExitScope) (dst : String) (e : Expr) : Read ReturnedPlace := do
  let source := scope.origin e dst
  let before ← source.mapM (fun _ => checkpoint e.site)
  let result ← destination dst e
  let after ← checkpoint e.site
  return ⟨source.getD result,dst,dst,before.getD after,after⟩

private def publish (site : Site) (scope : ExitScope) (es : List Expr) (out : List String) : Read (List ReturnedPlace) :=
  match es,out with
  | [e],[dst] => do pure [← single scope dst e]
  | _,_ => do (← stage out es).mapM (Held.publish site)

private def returned (site : Site) (ok : Bool) (es : List Expr) : Read (Returned ok es) := do
  let some exits := (← read).source.body.logical | throw "expected logical return"
  let out := exitNames exits ok
  let s ← get
  let scope : ExitScope := ⟨s.scope.names,s.types,(← read).source.environment.shapes⟩
  let values ← publish site scope es out
  if h : values.map ReturnedPlace.destination = out ∧ es.length = values.length ∧ scope.Agrees es values then
    let last ← label
    finish site ok (some last)
    return ⟨exits,values,h.1,h.2.1,scope,h.2.2,last⟩
  else throw "the interpreted exit differs from its written operands"

def logicalExit (site : Site) (ok : Bool) (exprs : List Expr) : Read Unit := do
  let some exits := (← read).source.body.logical | throw "expected logical return"
  let destinations := exitNames exits ok
  match exprs with
  | [] => finish site ok
  | [e] =>
    if let [dst] := destinations then
      discard <| destination dst e
    else
      let short := exits.canComplete ok 1
      if (← applied? e (some (destinations.map Destination.place)) short).isNone then
        unless short do throw "result arity on a logical exit"
        discard <| returned site ok (exits.complete ok [e])
        return
    finish site ok
  | _ => discard <| returned site ok exprs

private def recordExit (reading : ReturnSite) : Read Unit :=
  modify fun s => {s with program := {s.program with exits := s.program.exits.push reading}}

/-- The recorded plan corresponds to the operands in the original
    statement. Other explicit exits keep their parse classification. -/
def handleReturn (ctx : SyntaxContext) (words : Phrase) (site : Site) (stmt : Statement)
    (parsed : Statement.parse ctx words = .ok stmt) : Read Bool := do
  unless writtenExit words do return false
  let declared := (← read).source.body.logical
  match h : Statement.results? declared stmt with
  | none =>
    recordExit ⟨words,ctx,declared,none,by simp [parsed,Except.map,h]⟩
    return false
  | some (ok, es) =>
    let row ← returned site ok es
    recordExit ⟨words,ctx,declared,some ⟨(ok,es),row⟩,by simp [parsed,Except.map,h]⟩
    return true

end Vive.Compiler.Correspondence.Framed
