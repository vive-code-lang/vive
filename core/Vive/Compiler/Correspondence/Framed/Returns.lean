-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Values
import Vive.Compiler.Correspondence.Framed.Tuples

/-! Interpret logical exits. The lexical markers name an operand's
    evaluation, its publication and the final return independently of
    any selected instruction address. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr Site)

private def checkpoint (site : Site) : Read String := do
  let tag ← label
  mark site tag
  return tag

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
  let storage ← if Surface.Frame.isBorrowedPlace (ty.splitOn "@").head!
    then pure dst else temporary (Surface.Frame.callPlaceType ty id)
  let from_ ← if ty == "word" then Tuple.simple e else pure none
  let inspected ← from_.mapM fun p => do return (p, ← checkpoint e.site)
  let saved ← value e (some storage)
  if let some (p, at_) := inspected then return ⟨dst, p, saved, at_⟩
  return ⟨dst, saved, saved, ← checkpoint e.site⟩

private def stage (site : Site) (destinations : List String) (exprs : List Expr) : Read (List Held) := do
  if let some actual ← Tuple.propose destinations exprs then
    let start ← checkpoint site
    return (destinations.zip actual.val).map fun (dst, src) => ⟨dst,src,src,start⟩
  let mut saved := #[]
  let mut edits := exprs.countP mayWrite
  for (dst, e) in destinations.zip exprs do
    if mayWrite e then edits := edits - 1
    saved := saved.push (← inspect dst e (edits > 0))
  return saved.toList

private def Held.publish (site : Site) (x : Held) : Read ReturnedPlace := do
  let write ← checkpoint site
  if x.destination != x.saved then
    if (← typeOf x.destination) == some "word" then effect site "set" [x.destination, x.saved]
    else effect site "move" [x.saved, x.destination]
  return ⟨x.place,x.saved,x.destination,x.readAt,write⟩

private def returned (site : Site) (ok : Bool) (es : List Expr) : Read (Returned ok es) := do
  let some exits := (← read).source.body.logical | throw "expected logical return"
  let out := exitNames exits ok
  let s ← get
  let scope := ExitScope.mk s.scope.names s.types
  let values ← (← stage site out es).mapM (Held.publish site)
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
      if let .name token := e then
        if (← name token.text) == dst then return ← finish site ok
      discard <| value e (some dst)
    else if !(← applyCall? e (some (destinations.map Destination.place))) then
      throw "result arity on a logical exit"
    finish site ok
  | _ => discard <| returned site ok exprs

private def recordExit (reading : ReturnSite) : Read Unit :=
  modify fun s => {s with program := {s.program with exits := s.program.exits.push reading}}

/-- The recorded plan corresponds to the tuple in the original
    statement. Other explicit exits keep their parse classification. -/
def handleReturn (ctx : SyntaxContext) (words : Phrase) (site : Site) (stmt : Statement)
    (parsed : Statement.parse ctx words = .ok stmt) : Read Bool := do
  unless writtenExit words do return false
  match h : stmt.tuple? with
  | none =>
    recordExit ⟨words,ctx,none,by simp [parsed,Except.map,h]⟩
    return false
  | some (ok, es) =>
    let row ← returned site ok es
    recordExit ⟨words,ctx,some ⟨(ok,es),row⟩,by simp [parsed,Except.map,h]⟩
    return true

end Vive.Compiler.Correspondence.Framed
