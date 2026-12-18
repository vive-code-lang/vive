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

private def inspect (dst : String) (e : Expr) (later exit_ yielding : Bool) : Read Held := do
  let ty := (← typeOf dst).getD "word"
  if let .name token := e then
    if exit_ && (← name token.text) == dst then
      let tag ← checkpoint e.site
      let held ← hold e (dst,later)
      return ⟨dst, dst, held.saved, tag⟩
  let slot := (← read).calls.resultPlace ty
  let storage ← if slot.direct then pure dst else temporary slot.ty
  let from_ ← if ty == "word" then Tuple.simple e else pure none
  let inspected ← from_.mapM fun p => do return (p, ← checkpoint e.site)
  let saved ← valueInto e storage
  if !yielding && slot.direct && (← get).scope.rescue.target.isNone &&
      !(← read).source.body.logical.failure.contains dst then
    register e.site ["drop",dst] false
  if let some (p, at_) := inspected then return ⟨dst, p, saved, at_⟩
  return ⟨dst, saved, saved, ← checkpoint e.site⟩

def siblingResults? (dst : Option (List String)) (values : List Expr) (exit_ := false) : Read (Option (List String)) := do
  let grant site types (args : List Expr) (places : Option (List String)) := do
    let c ← siblingCallee site types false
    let given ← c.writtenInputs (args.map term)
    let dest := places.map (·.map Destination.place)
    c.publishLoans types given dest
  let names := (← get).scope.names
  let place := if exit_ then names.place else id
  Surface.Frame.Sibling.results? (← read).calls place typeOf valueType grant dst values

def afterYield (site : Site) (dst : String) : Read Unit := do
  if ((← typeOf dst).bind (← read).source.environment.shapes.scalarLoan?).isSome then
    let i := (← get).program.commands.size
    -- Replacing this private position leaves operand spans intact.
    -- Keep a separate position for the next operand's checkpoint.
    append site (.position (← newPosition))
    append site (.position (← newPosition))
    modify fun s => {s with blockValue? := s.blockValue?.map (Surface.Frame.BlockValue.afterYield i site dst)}

def yieldOperand (place : Option String) (e : Expr) (work : Read α) (name : α → String) : Read α := do
  let since := markOf (← get).scope.closing
  let prior := (← get).choiceLenders?
  let homes? := place.bind (Surface.Frame.BlockValue.lenders? (← get).blockValue?)
  let plan? ← match place,homes? with
    | some dst,some homes => yieldPlan? e dst homes
    | _,_ => pure none
  if let some p := plan? then
    let aliases := (p.aliases.lookup e.site).getD []
    modify fun s => {s with choiceLenders? := some p, types := s.types.insertMany aliases}
  let v ← work
  let dst := name v
  if plan?.isSome then modify fun s => {s with choiceLenders? := prior}
  let s ← get
  if homes?.isNone && markOf s.scope.closing > since && s.types[dst]?.any (← read).calls.selectsLender then
    let pending ← lendingSteps e s.types[dst]! since
    modify fun st => {st with blockValue? := st.blockValue?.map (Surface.Frame.BlockValue.lent dst since pending st.types)}
  if (s.blockValue?.bind (·.reads?)).isSome then afterYield e.site dst
  return v

private def stage (destinations : List String) (exprs : List Expr) (exit_ : Bool) (yielding := false) : Read (List Held) := stageOperands do
  if (exprs matches _ :: _ :: _) && Vive.allDistinct destinations then
    if let some slots ← siblingResults? (some destinations) exprs exit_ then
      let at_ ← checkpoint exprs.head!.site
      if yielding then for e in exprs, dst in slots do afterYield e.site dst
      return slots.map fun dst => ⟨dst,dst,dst,at_⟩
  let checked ← Tuple.prepare destinations exprs Held.saved fun dst e later ready => do
    if let some src := ready then return ⟨dst,src,src,← checkpoint e.site⟩
    let operand := inspect dst e later exit_ yielding
    if yielding then yieldOperand (some dst) e operand (fun _ => dst) else operand
  return checked.val

private def Held.publish (site : Site) (x : Held) : Read ReturnedPlace := do
  let write ← checkpoint site
  if x.destination != x.saved then
    if (← typeOf x.destination).getD "word" == "word" then effect site "set" [x.destination, x.saved]
    else effect site "move" [x.saved, x.destination]
  return ⟨x.place,x.saved,x.destination,x.readAt,write⟩

def publishTuple (names : List Surface.Token) (places : List String) (es : List Expr) (yielding := false) : Read Unit := do
  for n in names, x in ← stage places es false yielding do discard <| x.publish n.toSite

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
  | _,_ => do (← stage out es true).mapM (Held.publish site)

private def returned (site : Site) (ok : Bool) (es : List Expr) : Read (Returned ok es) := do
  let exits := (← read).source.body.logical
  let out := exitNames exits ok
  let s ← get
  let scope : ExitScope := ⟨s.scope.names,s.types,(← read).source.environment.shapes⟩
  let values ← publish site scope es out
  if h : values.map ReturnedPlace.destination = out ∧ es.length = values.length ∧ scope.Agrees es values then
    let last ← newPosition
    finish site ok (some last)
    return ⟨exits,values,h.1,h.2.1,scope,h.2.2,last⟩
  else throw "the interpreted exit differs from its written operands"

def logicalExit (site : Site) (ok : Bool) (exprs : List Expr) : Read Unit := do
  let exits := (← read).source.body.logical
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

/-- The caller publishes an enclosing result after the worker returns.
    A bare exit leaves the caller's already live results in place. -/
def leaveEdit (site : Site) (e : Surface.Frame.EditTarget) (ok : Bool) (places : List String) : Read Unit := do
  closeTo 0 (!ok)
  let arm := Surface.Frame.EditExit.leave ok (!places.isEmpty)
  modify fun s => {s with editor? := some (e.leaving arm)}
  effect site "return" ([e.place, arm.tag] ++ places)

def authoredExit (site : Site) (ok : Bool) (es : List Expr) : Read Unit := do
  let some e := (← get).editor? | return ← logicalExit site ok es
  let calls := (← read).calls
  let destinations ← if es.isEmpty then pure [] else (e.types ok).mapM fun ty => temporary (calls.resultPlace ty).ty
  if let [value] := es then
    if destinations.length != 1 then
      let short := e.owner.canComplete ok 1
      if (← applied? value (some (destinations.map Destination.place)) short).isSome then
        return ← leaveEdit site e ok destinations
  let s ← get
  let scope : ExitScope := ⟨s.scope.names,s.types,(← read).source.environment.shapes⟩
  discard <| publish site scope (e.owner.complete ok es) destinations
  leaveEdit site e ok destinations

def authoredContext : Read SyntaxContext := do
  let ctx ← syntaxContext
  let some e := (← get).editor? | return ctx
  let exits := {ctx.exits with success := [e.place], resultDefaults := []}
  return {ctx with exits, enclosingExit? := some e.owner}

private def recordExit (reading : ReturnSite) : Read Unit :=
  modify fun s => {s with program := {s.program with exits := s.program.exits.push reading}}

/-- The recorded plan corresponds to the operands in the original
    statement. Other explicit exits keep their parse classification. -/
def handleReturn (ctx : SyntaxContext) (words : Phrase) (site : Site) (stmt : Statement)
    (parsed : Statement.parse ctx words = .ok stmt) : Read Bool := do
  unless writtenExit words do return false
  match h : Statement.results? ctx.exits stmt with
  | none =>
    recordExit ⟨words,ctx,none,by simp [parsed,Except.map,h]⟩
    return false
  | some (ok, es) =>
    let row ← returned site ok es
    recordExit ⟨words,ctx,some ⟨(ok,es),row⟩,by simp [parsed,Except.map,h]⟩
    return true

end Vive.Compiler.Correspondence.Framed
